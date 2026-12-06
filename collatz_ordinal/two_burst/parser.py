"""Independently total recognition of at most two complete guarded bursts.

The bound is fourteen times the bit length of the ORIGINAL input. Each
actual closed phase and maximal alternating tail consumes this finite
budget. Completeness for the grammar is proved from a successful descent,
not assumed for arbitrary inputs. The public fallback preserves cycle7.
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


@dataclass(frozen=True)
class Recognition:
    status: str
    reason: str
    start: int
    bursts: tuple[Burst, ...] = ()
    tail_records: tuple[dict, ...] = ()
    endpoint: int | None = None
    family: Family | None = None
    bit_budget: int = 0
    consumed_bits: int = 0
    phase_reads: int = 0
    dependency_trace: tuple[tuple[int, int], ...] = ()

    @property
    def accepted(self):
        return self.status == 'recognized'

    def as_dict(self, include_program: bool = False):
        value = {'status': self.status, 'reason': self.reason, 'start': self.start,
                 'bursts': [burst.as_dict() for burst in self.bursts],
                 'tail_records': list(self.tail_records), 'endpoint': self.endpoint,
                 'bit_budget': self.bit_budget, 'consumed_bits': self.consumed_bits,
                 'phase_reads': self.phase_reads,
                 'dependency_trace': [list(edge) for edge in self.dependency_trace]}
        if include_program:
            value['family'] = self.family.as_dict() if self.family else None
        return value


def recognize(n: int) -> Recognition:
    if type(n) is not int or n < 1:
        raise ValueError('a positive integer is required')
    if n == 1:
        return Recognition('terminal', 'input is one', n)
    budget, consumed, reads = 14 * n.bit_length(), 0, 0
    current, burst_start = n, n
    phases, bursts, records, edges = [], [], [], []

    def gap(reason):
        return Recognition('coverage_gap', reason, n, tuple(bursts), tuple(records),
                           bit_budget=budget, consumed_bits=consumed,
                           phase_reads=reads, dependency_trace=tuple(edges))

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
            raise AssertionError('an a>=2 one-even phase must expand')
        consume(a + 1)
        phases.append(a)
        current = entry
        q = v2(entry - 1) // 2
        if q == 0:
            continue
        if consumed + 2 * q > budget:
            return gap('the maximal terminal tail exceeds the proved parity budget')
        consume(2 * q)
        coefficient = (entry - 1) >> (2 * q)
        endpoint = 1 + 3 ** q * coefficient
        burst = Burst(tuple(phases), q)
        bursts.append(burst)
        records.append({'start': burst_start, 'tail_entry': entry, 'tail_pairs': q,
                        'endpoint': endpoint, 'below_original_target': endpoint < n,
                        'endpoint_is_odd': bool(endpoint % 2)})
        if endpoint < n:
            family = make_family(tuple(bursts))
            if not contains(family, n) or family.program.steps != consumed:
                raise AssertionError('recognized trace violates the exact original-target class')
            claimed_bound = (6 if len(bursts) == 1 else 14) * n.bit_length()
            if not consumed < claimed_bound:
                raise AssertionError('proved successful-word length bound failed')
            return Recognition('recognized', 'a maximal terminal tail closes the original target', n,
                               tuple(bursts), tuple(records), endpoint, family,
                               budget, consumed, reads, tuple(edges))
        if len(bursts) == 2:
            return gap('two maximal bursts did not cross the original target')
        if endpoint % 2 == 0:
            return gap('the first maximal tail ends even, so a second burst cannot start')
        if endpoint % 4 != 3:
            raise AssertionError('an odd maximal-tail endpoint must have next odd run>=2')
        current = burst_start = endpoint
        phases = []
    raise AssertionError('every continuing operation must consume the finite input-derived budget')


def select_certificate(n: int) -> Selection:
    recognized = recognize(n)
    if not recognized.accepted:
        return cycle_seven_select(n)
    certificate = materialize(recognized.family.program)
    block = Block(certificate.word, certificate.steps, certificate.odd_steps, certificate.offset)
    transport = TransportCertificate(certificate, (block,))
    return Selection('certified', f'two_burst_{len(recognized.bursts)}', transport, 0)
