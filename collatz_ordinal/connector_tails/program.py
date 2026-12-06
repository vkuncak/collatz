"""A grammar wrapper over the frozen cycle-11 program kernel.

The second expanding list may be empty only after a nonempty maximal
even connector. In that case a separate exact input cutoff excludes
connector endpoint one: formal 10 repetitions there are not part of
stopped execution and do not satisfy the tail growth inequality.
"""
from dataclasses import dataclass

from collatz_ordinal.even_connector.program import (
    Burst, Node, ProgramCertificate, burst_nodes, check_program, expand,
    make_program_certificate, materialize, summaries,
)


@dataclass(frozen=True)
class TailStage:
    phase_lengths: tuple[int, ...]
    tail_pairs: int

    def __post_init__(self):
        if (type(self.phase_lengths) is not tuple
                or any(type(a) is not int or a < 2 for a in self.phase_lengths)):
            raise ValueError('phase lengths must be a tuple of integers at least two')
        if type(self.tail_pairs) is not int or self.tail_pairs < 1:
            raise ValueError('a tail stage requires a positive number of pairs')

    @property
    def steps(self):
        return sum(self.phase_lengths) + len(self.phase_lengths) + 2 * self.tail_pairs

    def as_dict(self):
        return {'phase_lengths': list(self.phase_lengths), 'tail_pairs': self.tail_pairs}


@dataclass(frozen=True)
class Family:
    first_burst: Burst
    connector_length: int
    second: TailStage | None
    program: ProgramCertificate

    @property
    def stages(self):
        first = TailStage(self.first_burst.phase_lengths, self.first_burst.tail_pairs)
        return (first,) if self.second is None else (first, self.second)

    def as_dict(self):
        return {'family': 'at_most_two_tails_with_even_connector',
                'first_burst': self.first_burst.as_dict(),
                'connector_length': self.connector_length,
                'second': self.second.as_dict() if self.second else None,
                'program': self.program.as_dict()}


def family_nodes(first_burst: Burst, connector_length: int = 0,
                 second: TailStage | None = None) -> tuple[tuple[Node, ...], int]:
    if not isinstance(first_burst, Burst):
        raise ValueError('the first burst must have a nonempty expanding list')
    if type(connector_length) is not int or connector_length < 0:
        raise ValueError('connector length must be a nonnegative integer')
    if second is not None and not isinstance(second, TailStage):
        raise ValueError('the second stage must be a TailStage or absent')
    if second is None:
        return burst_nodes((first_burst,), connector_length)
    if second.phase_lengths:
        return burst_nodes((first_burst, Burst(second.phase_lengths, second.tail_pairs)),
                           connector_length)
    if connector_length == 0:
        raise ValueError('an empty second expanding list requires a nonempty even connector')
    prefix_nodes, prefix_root = burst_nodes((first_burst,), connector_length)
    nodes = list(prefix_nodes)
    tail_leaf = next(i for i, node in enumerate(nodes)
                     if node.kind == 'phase' and node.parameter == 1)
    tail_root = tail_leaf
    if second.tail_pairs != 1:
        tail_root = len(nodes)
        nodes.append(Node('repeat', second.tail_pairs, (tail_leaf,)))
    root = len(nodes)
    nodes.append(Node('sequence', children=(prefix_root, tail_root)))
    return tuple(nodes), root


def required_lower_bounds(first_burst: Burst, connector_length: int = 0,
                          second: TailStage | None = None) -> dict:
    """Exact original-input thresholds; no threshold uses guard depth."""
    nodes, root = family_nodes(first_burst, connector_length, second)
    value = summaries(nodes)[root]
    delta = (1 << value.steps) - 3 ** value.odd_steps
    if delta <= 0:
        raise ValueError('the full original-target slope does not contract')
    bounds = {'nonterminal_input': 2, 'strict_descent': value.offset // delta + 1,
              'connector_cap': (1 << (connector_length - 1)) if connector_length else 2,
              'bare_tail_entry_above_one': 2}
    if second is not None and not second.phase_lengths:
        prefix_nodes, prefix_root = burst_nodes((first_burst,), connector_length)
        prefix = summaries(prefix_nodes)[prefix_root]
        bounds['bare_tail_entry_above_one'] = max(
            2, ((1 << prefix.steps) - prefix.offset) // (3 ** prefix.odd_steps) + 1)
    return bounds


def make_family(first_burst: Burst, connector_length: int = 0,
                second: TailStage | None = None) -> Family:
    nodes, root = family_nodes(first_burst, connector_length, second)
    cutoff = max(required_lower_bounds(first_burst, connector_length, second).values())
    endpoint_parity = 1 if connector_length and second is None else None
    program = make_program_certificate(nodes, root, cutoff, endpoint_parity)
    if not check_program(program).accepted:
        raise AssertionError('the exact original-target connector-tail program failed checking')
    return Family(first_burst, connector_length, second, program)


def direct_tail_family(preliminary_phases: tuple[int, ...], q: int) -> Family:
    """Named P_a ... P_5 T_1 0 T_q class, without generic tier metadata."""
    if (type(preliminary_phases) is not tuple
            or any(type(a) is not int or a < 2 for a in preliminary_phases)):
        raise ValueError('preliminary phases must be integers at least two')
    return make_family(Burst(preliminary_phases + (5,), 1), 1, TailStage((), q))


def check_family(family: Family) -> bool:
    if not isinstance(family, Family):
        return False
    try:
        expected = make_family(family.first_burst, family.connector_length, family.second)
    except (ValueError, TypeError, AttributeError):
        return False
    return expected == family and check_program(family.program).accepted


def contains(family: Family, n: int) -> bool:
    return (type(n) is int and n >= family.program.lower_bound
            and n % (1 << family.program.depth) == family.program.residue)


def replay_family(family: Family, n: int | None = None) -> dict:
    if not check_family(family):
        raise ValueError('invalid connector-tail family')
    n = family.program.least if n is None else n
    if not contains(family, n):
        raise ValueError('original cutoff or parity guard fails')
    current, records, connector, earliest = n, [], None, None
    for index, stage in enumerate(family.stages):
        start, phases = current, []
        for a in stage.phase_lengths:
            actual = ((current + 1) & -(current + 1)).bit_length() - 1
            if current % 2 == 0 or actual != a:
                raise AssertionError('the actual maximal odd-run guard fails')
            endpoint = (3 ** a * ((current + 1) >> a) - 1) // 2
            if endpoint % 2 == 0 or not endpoint > current > 1:
                raise AssertionError('the expanding one-even phase guard fails')
            phases.append({'before': current, 'odd_run': a, 'after': endpoint})
            current = endpoint
        entry = current
        if entry <= 1:
            raise AssertionError('a tail must start before stopped execution reaches one')
        valuation = ((entry - 1) & -(entry - 1)).bit_length() - 1
        if entry % 2 == 0 or valuation < 2 * stage.tail_pairs:
            raise AssertionError('the alternating-tail guard fails')
        current = 1 + 3 ** stage.tail_pairs * ((entry - 1) >> (2 * stage.tail_pairs))
        maximum = valuation // 2
        if not entry ** 3 < current ** 4:
            raise AssertionError('the strict tail growth inequality fails')
        if current < n and earliest is None:
            earliest = f'tail_{index + 1}'
        records.append({'start': start, 'phases': phases, 'tail_entry': entry,
                        'tail_pairs': stage.tail_pairs, 'maximal_tail_pairs': maximum,
                        'endpoint': current, 'below_original_target': current < n})
        if index == 0 and family.connector_length:
            b = family.connector_length
            actual = (current & -current).bit_length() - 1
            if actual != b or maximum != stage.tail_pairs or b > n.bit_length():
                raise AssertionError('the maximal connector or original-input cap guard fails')
            before = current
            current >>= b
            connector = {'before': before, 'length': b, 'endpoint': current,
                         'endpoint_is_odd': bool(current % 2), 'below_original_target': current < n}
            if current < n and earliest is None:
                earliest = 'connector'
        if index + 1 < len(family.stages):
            if maximum != stage.tail_pairs:
                raise AssertionError('the first tail is not maximal')
            required_residue = 3 if family.second.phase_lengths else 1
            if current % 4 != required_residue:
                raise AssertionError('the next expanding list or bare tail guard fails')
            if current <= 1:
                raise AssertionError('the second stage is beyond stopped execution')
    direct = (3 ** family.program.odd_steps * n + family.program.offset) // (1 << family.program.steps)
    if current != direct or not 1 <= current < n:
        raise AssertionError('the full program did not descend below the original input')
    if not family.program.steps < 39 * n.bit_length():
        raise AssertionError('the proved complete-word budget fails')
    if family.connector_length and family.second is None:
        if not family.program.steps < 31 * n.bit_length():
            raise AssertionError('the immediate-connector length bound fails')
    return {'original_target': n, 'stages': records, 'connector': connector,
            'endpoint': current, 'earliest_success_stage': earliest,
            'steps': family.program.steps, 'guard_depth': family.program.depth}
