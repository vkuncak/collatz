"""Exact affine programs for one or two guarded bursts.

Every burst has a nonempty list of one-even expanding phases, followed by
one or more 10 pairs. A following burst forces the preceding tail endpoint
odd with next odd run>=2, so that nonfinal tail is automatically maximal.
The full certificate proves final descent; a first-burst failure relative
to the original target is checked separately at the actual input.
"""
from dataclasses import dataclass
from itertools import groupby

from collatz_ordinal.adaptive_dependencies.program import (
    Node, ProgramCertificate, check_program, make_program_certificate, summaries,
)


@dataclass(frozen=True)
class Burst:
    phase_lengths: tuple[int, ...]
    tail_pairs: int

    def __post_init__(self):
        if (type(self.phase_lengths) is not tuple or not self.phase_lengths
                or any(type(a) is not int or a < 2 for a in self.phase_lengths)):
            raise ValueError('a burst requires a nonempty tuple of odd runs>=2')
        if type(self.tail_pairs) is not int or self.tail_pairs < 1:
            raise ValueError('a burst requires a positive number of terminal pairs')

    @property
    def phase_steps(self):
        return sum(self.phase_lengths) + len(self.phase_lengths)

    @property
    def steps(self):
        return self.phase_steps + 2 * self.tail_pairs

    def as_dict(self):
        return {'phase_lengths': list(self.phase_lengths), 'tail_pairs': self.tail_pairs}


@dataclass(frozen=True)
class Family:
    bursts: tuple[Burst, ...]
    program: ProgramCertificate

    def as_dict(self):
        return {'family': 'at_most_two_bursts',
                'bursts': [burst.as_dict() for burst in self.bursts],
                'program': self.program.as_dict()}


def burst_nodes(bursts: tuple[Burst, ...]) -> tuple[tuple[Node, ...], int]:
    if (type(bursts) is not tuple or not 1 <= len(bursts) <= 2
            or any(not isinstance(burst, Burst) for burst in bursts)):
        raise ValueError('one or two valid bursts are required')
    nodes, leaves, powers, children = [], {}, {}, []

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

    for burst in bursts:
        for a, group in groupby(burst.phase_lengths):
            children.append(power(leaf(a), sum(1 for _ in group)))
        children.append(power(leaf(1), burst.tail_pairs))
    root = len(nodes)
    nodes.append(Node('sequence', children=tuple(children)))
    return tuple(nodes), root


def make_family(bursts: tuple[Burst, ...]) -> Family:
    nodes, root = burst_nodes(bursts)
    summary = summaries(nodes)[root]
    delta = (1 << summary.steps) - 3 ** summary.odd_steps
    if delta <= 0:
        raise ValueError('the full original-target word does not have contracting slope')
    cutoff = max(2, summary.offset // delta + 1)
    program = make_program_certificate(nodes, root, cutoff)
    if not check_program(program).accepted:
        raise AssertionError('exact original-target cutoff failed program checking')
    return Family(bursts, program)


def contains(family: Family, n: int) -> bool:
    return (type(n) is int and n >= family.program.lower_bound
            and n % (1 << family.program.depth) == family.program.residue)


def check_family(family: Family) -> bool:
    if not isinstance(family, Family):
        return False
    try:
        expected = make_family(family.bursts)
    except (TypeError, ValueError, AttributeError):
        return False
    return expected == family and check_program(family.program).accepted


def delayed_terminal_family(preliminary_phases: tuple[int, ...], h: int, q: int) -> Family:
    """A named uniform subclass with a separate exact original-tier theorem.

    The first burst is P3 T1 and always increases the original input. The
    second burst is a cycle-seven terminal group. When this full word
    contracts, its exact-cutoff class has minimum frozen-hierarchy tier
    len(preliminary_phases)+2. The generic Family type makes no tier claim.
    """
    if (type(preliminary_phases) is not tuple
            or any(type(a) is not int or a < 2 for a in preliminary_phases)):
        raise ValueError('preliminary phases must be a tuple of integers at least two')
    if type(h) is not int or h < 3 or type(q) is not int or q < 4:
        raise ValueError('the delayed terminal subclass requires h>=3 and q>=4')
    return make_family((Burst((3,), 1), Burst(preliminary_phases + (h,), q)))


def first_failure_condition(family: Family) -> dict:
    """Exact additional condition for a genuine two-burst operational trace.

    A final-descent class can also contain inputs which already descend at
    the first tail; those inputs are valid at-most-two proofs but the parser
    stops earlier. This condition prevents claiming first failure uniformly
    when the first burst itself has a contracting multiplier.
    """
    if not check_family(family) or len(family.bursts) != 2:
        raise ValueError('a checked two-burst family is required')
    nodes, root = burst_nodes((family.bursts[0],))
    value = summaries(nodes)[root]
    delta = (1 << value.steps) - 3 ** value.odd_steps
    if delta <= 0:
        return {'kind': 'automatic_for_every_positive_input'}
    return {'kind': 'upper_bound_on_original_input',
            'maximum_original_input': value.offset // delta}


def replay_family(family: Family, n: int | None = None) -> dict:
    if not check_family(family):
        raise ValueError('invalid burst family')
    if n is None:
        n = family.program.least
    if not contains(family, n):
        raise ValueError('input violates the original cutoff or cylinder guard')
    current, records, earliest = n, [], None
    for index, burst in enumerate(family.bursts):
        start = current
        phases = []
        for a in burst.phase_lengths:
            if current % 2 == 0 or ((current + 1) & -(current + 1)).bit_length() - 1 != a:
                raise AssertionError('the stated maximal odd run is incorrect')
            after_odd = 3 ** a * ((current + 1) >> a) - 1
            endpoint = after_odd // 2
            if endpoint % 2 == 0 or not endpoint > current:
                raise AssertionError('a phase is not an actual expanding one-even phase')
            phases.append({'before': current, 'odd_run': a, 'after': endpoint})
            current = endpoint
        tail_entry = current
        valuation = ((tail_entry - 1) & -(tail_entry - 1)).bit_length() - 1
        if valuation < 2 * burst.tail_pairs:
            raise AssertionError('terminal-pair guard fails')
        coefficient = (tail_entry - 1) >> (2 * burst.tail_pairs)
        current = 1 + 3 ** burst.tail_pairs * coefficient
        maximal = valuation // 2 == burst.tail_pairs
        if index + 1 < len(family.bursts) and (not maximal or current % 4 != 3):
            raise AssertionError('a nonfinal burst does not have a maximal odd endpoint')
        if current < n and earliest is None:
            earliest = index + 1
        records.append({'start': start, 'phases': phases, 'tail_entry': tail_entry,
                        'tail_pairs': burst.tail_pairs, 'maximal_tail': maximal,
                        'endpoint': current, 'below_original_target': current < n})
    if not current < n:
        raise AssertionError('full burst program did not descend below the original input')
    direct = (3 ** family.program.odd_steps * n + family.program.offset) // (1 << family.program.steps)
    if current != direct:
        raise AssertionError('closed burst replay disagrees with the affine program')
    return {'original_target': n, 'bursts': records, 'endpoint': current,
            'earliest_tail_below_original': earliest,
            'genuine_two_burst_trace': len(records) == 2 and not records[0]['below_original_target']}
