"""Complete recognition of a specified finite burst bound.

For fixed R>=1, every successful word has
K < 18*((4/3)**R-1)*bit_length(original).
All budget calculations use exact integers. The default public selector
allows three bursts and preserves the complete Cycle-7 public fallback.
"""
from dataclasses import dataclass

from collatz_ordinal.adaptive_dependencies.program import materialize
from collatz_ordinal.terminal_ladders.parser import select_certificate as cycle_seven_select
from collatz_ordinal.transport.transport import Block, Selection, TransportCertificate
from .program import Burst, Family, contains, make_family


def v2(value: int) -> int:
    if type(value) is not int or value < 1:
        raise ValueError('valuation requires a positive integer')
    return (value & -value).bit_length() - 1


def budget_fraction(n: int, max_bursts: int) -> tuple[int, int]:
    if type(n) is not int or n < 1:
        raise ValueError('a positive integer input is required')
    if type(max_bursts) is not int or max_bursts < 1:
        raise ValueError('max_bursts must be a positive integer')
    denominator = 3 ** max_bursts
    return 18 * (4 ** max_bursts - denominator) * n.bit_length(), denominator


@dataclass(frozen=True)
class Recognition:
    status: str
    reason: str
    start: int
    max_bursts: int
    bursts: tuple[Burst, ...] = ()
    tail_records: tuple[dict, ...] = ()
    endpoint: int | None = None
    family: Family | None = None
    budget_numerator: int = 0
    budget_denominator: int = 1
    bit_budget: int = 0
    consumed_bits: int = 0
    phase_reads: int = 0
    dependency_trace: tuple[tuple[int, int], ...] = ()

    @property
    def accepted(self):
        return self.status == 'recognized'

    @property
    def minimum_bursts(self):
        return len(self.bursts) if self.accepted else None

    def as_dict(self, include_program=False):
        result = {'status': self.status, 'reason': self.reason, 'start': self.start,
                  'max_bursts': self.max_bursts, 'minimum_bursts': self.minimum_bursts,
                  'bursts': [burst.as_dict() for burst in self.bursts],
                  'tail_records': list(self.tail_records), 'endpoint': self.endpoint,
                  'budget_numerator': self.budget_numerator,
                  'budget_denominator': self.budget_denominator,
                  'bit_budget': self.bit_budget, 'consumed_bits': self.consumed_bits,
                  'phase_reads': self.phase_reads,
                  'dependency_trace': [list(edge) for edge in self.dependency_trace]}
        if include_program:
            result['family'] = self.family.as_dict() if self.family else None
        return result


def recognize(n: int, max_bursts: int = 3) -> Recognition:
    numerator, denominator = budget_fraction(n, max_bursts)
    if n == 1:
        return Recognition('terminal', 'input is one', n, max_bursts)
    budget, consumed, reads = numerator // denominator, 0, 0
    current, burst_start = n, n
    phases, bursts, records, edges = [], [], [], []

    def result(status, reason, endpoint=None, family=None):
        return Recognition(status, reason, n, max_bursts, tuple(bursts), tuple(records),
                           endpoint, family, numerator, denominator, budget,
                           consumed, reads, tuple(edges))

    def gap(reason):
        return result('coverage_gap', reason)

    def consume(amount):
        nonlocal consumed
        before = budget - consumed
        consumed += amount
        edges.append((before, budget - consumed))

    while consumed <= budget:
        if current % 2 == 0:
            return gap('an expanding phase requires an odd input')
        a = v2(current + 1)
        reads += 1
        if a < 2:
            return gap('a burst must start with a nonempty expanding-phase list')
        if consumed + a + 1 > budget:
            return gap('the proved original-input parity budget is exhausted')
        after_odd = 3 ** a * ((current + 1) >> a) - 1
        entry = after_odd // 2
        if entry % 2 == 0:
            return gap('a second consecutive even step ends the admitted burst language')
        if not entry > current > 1:
            raise AssertionError('a guarded phase of odd length at least two must expand')
        consume(a + 1)
        phases.append(a)
        current = entry
        q = v2(entry - 1) // 2
        if q == 0:
            continue
        if consumed + 2 * q > budget:
            return gap('the maximal terminal tail exceeds the proved parity budget')
        consume(2 * q)
        endpoint = 1 + 3 ** q * ((entry - 1) >> (2 * q))
        bursts.append(Burst(tuple(phases), q))
        records.append({'start': burst_start, 'tail_entry': entry, 'tail_pairs': q,
                        'endpoint': endpoint, 'below_original_target': endpoint < n,
                        'endpoint_is_odd': bool(endpoint % 2)})
        if endpoint < n:
            family = make_family(tuple(bursts))
            if not contains(family, n) or family.program.steps != consumed:
                raise AssertionError('the exact original-target program guard fails')
            actual_numerator, actual_denominator = budget_fraction(n, len(bursts))
            if not consumed * actual_denominator < actual_numerator:
                raise AssertionError('the proved strict successful-word length bound fails')
            return result('recognized', 'a maximal terminal tail closes the original target',
                          endpoint, family)
        if len(bursts) == max_bursts:
            return gap('the allowed maximal bursts did not cross the original target')
        if endpoint % 2 == 0:
            return gap('a failed maximal tail ends even, so another burst cannot start')
        if endpoint % 4 != 3:
            raise AssertionError('an odd maximal-tail endpoint must have next odd run at least two')
        current = burst_start = endpoint
        phases = []
    raise AssertionError('every continuing operation must consume the finite input-derived budget')


def select_certificate(n: int, max_bursts: int = 3) -> Selection:
    parsed = recognize(n, max_bursts)
    if not parsed.accepted:
        return cycle_seven_select(n)
    certificate = materialize(parsed.family.program)
    block = Block(certificate.word, certificate.steps, certificate.odd_steps, certificate.offset)
    transport = TransportCertificate(certificate, (block,))
    return Selection('certified', f'multi_burst_{len(parsed.bursts)}', transport, 0)


def adaptive_burst_cap(n: int) -> int:
    if type(n) is not int or n < 1:
        raise ValueError('a positive integer input is required')
    return max(3, n.bit_length())


def recognize_adaptive(n: int) -> Recognition:
    """A separate total input-derived cap, not an unbounded burst search.

    This cap accepts the proved uniform classes with arbitrarily many
    required bursts. It is not asserted to cover the union of every
    fixed-R language. Its worst-case budget is exponential in bit length.
    """
    return recognize(n, adaptive_burst_cap(n))


def select_adaptive(n: int) -> Selection:
    return select_certificate(n, adaptive_burst_cap(n))
