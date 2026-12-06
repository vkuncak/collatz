"""Shared exact affine DAGs for any finite nonempty list of bursts.

No generic frozen-hierarchy tier is assigned to this carrier. A whole
class can have an earlier successful tail; operational minimum burst
count is established by the input-specific maximal-tail parser.
"""
from dataclasses import dataclass
from itertools import groupby

from collatz_ordinal.adaptive_dependencies.program import (
    Node, ProgramCertificate, check_program, make_program_certificate, summaries,
)
from collatz_ordinal.two_burst.program import Burst


@dataclass(frozen=True)
class Family:
    bursts: tuple[Burst, ...]
    program: ProgramCertificate

    def as_dict(self):
        return {'family': 'finite_guarded_bursts',
                'bursts': [burst.as_dict() for burst in self.bursts],
                'program': self.program.as_dict()}


def burst_nodes(bursts: tuple[Burst, ...]) -> tuple[tuple[Node, ...], int]:
    if (type(bursts) is not tuple or not bursts
            or any(not isinstance(burst, Burst) for burst in bursts)):
        raise ValueError('a nonempty tuple of valid bursts is required')
    nodes, leaves, powers, burst_roots = [], {}, {}, {}

    def leaf(a):
        if a not in leaves:
            leaves[a] = len(nodes)
            nodes.append(Node('phase', a))
        return leaves[a]

    def power(child, count):
        if count == 1:
            return child
        key = (child, count)
        if key not in powers:
            powers[key] = len(nodes)
            nodes.append(Node('repeat', count, (child,)))
        return powers[key]

    def burst_root(burst):
        if burst not in burst_roots:
            children = []
            for a, group in groupby(burst.phase_lengths):
                children.append(power(leaf(a), sum(1 for _ in group)))
            children.append(power(leaf(1), burst.tail_pairs))
            root = len(nodes)
            nodes.append(Node('sequence', children=tuple(children)))
            burst_roots[burst] = root
        return burst_roots[burst]

    children = []
    for burst, group in groupby(bursts):
        children.append(power(burst_root(burst), sum(1 for _ in group)))
    root = len(nodes)
    nodes.append(Node('sequence', children=tuple(children)))
    return tuple(nodes), root


def make_family(bursts: tuple[Burst, ...]) -> Family:
    nodes, root = burst_nodes(bursts)
    summary = summaries(nodes)[root]
    delta = (1 << summary.steps) - 3 ** summary.odd_steps
    if delta <= 0:
        raise ValueError('the whole original-target slope does not contract')
    cutoff = max(2, summary.offset // delta + 1)
    program = make_program_certificate(nodes, root, cutoff)
    if not check_program(program).accepted:
        raise AssertionError('exact original-target program did not check')
    return Family(bursts, program)


def expanding_delay_family(phase_lists: tuple[tuple[int, ...], ...], final_pairs: int) -> Family:
    """Named exact-cutoff class with expanding proper bursts.

    Every list ends in an odd run>=3. All proper tails have one pair;
    the final tail has at least four. Separate theorems identify minimum
    bursts, exact frozen tier and input-derived bounds for this subclass.
    """
    if (type(phase_lists) is not tuple or not phase_lists
            or any(type(phases) is not tuple or not phases
                   or any(type(a) is not int or a < 2 for a in phases) or phases[-1] < 3
                   for phases in phase_lists)):
        raise ValueError('each nonempty phase list must have runs>=2 and last run>=3')
    if type(final_pairs) is not int or final_pairs < 4:
        raise ValueError('the final tail requires at least four pairs')
    bursts = tuple(Burst(phases, final_pairs if index + 1 == len(phase_lists) else 1)
                   for index, phases in enumerate(phase_lists))
    return make_family(bursts)


def delayed_terminal_family(delays: int, preliminary_phases: tuple[int, ...],
                            h: int, q: int) -> Family:
    """Named exact-cutoff subclass Q**delays followed by a terminal group.

    Q=P3 T1 always expands. With h>=3,q>=4, the separate whole-class
    theorem gives minimum raw bursts delays+1 and frozen tier
    delays+len(preliminary_phases)+1. Generic Family has no tier field.
    """
    if type(delays) is not int or delays < 0:
        raise ValueError('delays must be a nonnegative integer')
    if (type(preliminary_phases) is not tuple
            or any(type(a) is not int or a < 2 for a in preliminary_phases)):
        raise ValueError('preliminary phases must be a tuple of integers at least two')
    if type(h) is not int or h < 3 or type(q) is not int or q < 4:
        raise ValueError('the terminal group requires h>=3 and q>=4')
    return expanding_delay_family(((3,),) * delays + (preliminary_phases + (h,),), q)


def check_family(family: Family) -> bool:
    if not isinstance(family, Family):
        return False
    try:
        expected = make_family(family.bursts)
    except (TypeError, ValueError, AttributeError):
        return False
    return family == expected and check_program(family.program).accepted


def contains(family: Family, n: int) -> bool:
    return (type(n) is int and n >= family.program.lower_bound
            and n % (1 << family.program.depth) == family.program.residue)


def first_failure_conditions(family: Family) -> tuple[dict, ...]:
    """Additional original-input conditions for every proper tail to fail."""
    if not check_family(family):
        raise ValueError('a checked family is required')
    conditions = []
    for count in range(1, len(family.bursts)):
        nodes, root = burst_nodes(family.bursts[:count])
        value = summaries(nodes)[root]
        delta = (1 << value.steps) - 3 ** value.odd_steps
        row = {'completed_bursts': count}
        if delta <= 0:
            row['kind'] = 'automatic_for_every_positive_input'
        else:
            row.update(kind='upper_bound_on_original_input',
                       maximum_original_input=value.offset // delta)
        conditions.append(row)
    return tuple(conditions)


def replay_family(family: Family, n: int | None = None) -> dict:
    if not check_family(family):
        raise ValueError('invalid finite-burst family')
    n = family.program.least if n is None else n
    if not contains(family, n):
        raise ValueError('input violates the exact original cutoff or cylinder guard')
    current, records, earliest = n, [], None
    for index, burst in enumerate(family.bursts):
        start, phases = current, []
        for a in burst.phase_lengths:
            actual = ((current + 1) & -(current + 1)).bit_length() - 1
            if current % 2 == 0 or actual != a:
                raise AssertionError('the actual maximal odd run is not the stated phase')
            after_odd = 3 ** a * ((current + 1) >> a) - 1
            endpoint = after_odd // 2
            if endpoint % 2 == 0 or not endpoint > current > 1:
                raise AssertionError('the actual one-even expanding phase guard fails')
            phases.append({'before': current, 'odd_run': a, 'after': endpoint})
            current = endpoint
        entry = current
        valuation = ((entry - 1) & -(entry - 1)).bit_length() - 1
        if valuation < 2 * burst.tail_pairs:
            raise AssertionError('the tail guard fails')
        current = 1 + 3 ** burst.tail_pairs * ((entry - 1) >> (2 * burst.tail_pairs))
        maximum = valuation // 2
        if index + 1 < len(family.bursts) and (maximum != burst.tail_pairs or current % 4 != 3):
            raise AssertionError('a nonfinal tail must be maximal and end at three modulo four')
        if not entry ** 3 < current ** 4:
            raise AssertionError('the tail growth inequality fails')
        if current < n and earliest is None:
            earliest = index + 1
        records.append({'start': start, 'phases': phases, 'tail_entry': entry,
                        'tail_pairs': burst.tail_pairs, 'maximal_tail_pairs': maximum,
                        'endpoint': current, 'below_original_target': current < n})
    direct = (3 ** family.program.odd_steps * n + family.program.offset) // (1 << family.program.steps)
    if current != direct or not 1 < current < n:
        raise AssertionError('the complete word did not close its original target')
    return {'original_target': n, 'bursts': records, 'endpoint': current,
            'earliest_tail_below_original': earliest,
            'all_proper_tails_fail_original': earliest == len(records)}
