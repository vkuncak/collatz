"""Complete, independently total recognition with one bounded even connector.

The original-input39B budget counts actual shortcut steps. A final
maximal-even endpoint is guarded by an additional parity bit, recorded
in the returned class but not charged as an executed step.
"""
from dataclasses import dataclass

from collatz_ordinal.multi_burst.parser import select_adaptive as previous_select
from collatz_ordinal.transport.transport import Block, Selection, TransportCertificate
from .program import Burst, Family, contains, make_family, materialize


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
    connector: dict | None = None
    endpoint: int | None = None
    family: Family | None = None
    bit_budget: int = 0
    consumed_steps: int = 0
    phase_reads: int = 0
    dependency_trace: tuple[tuple[int, int], ...] = ()

    @property
    def accepted(self):
        return self.status == 'recognized'

    def as_dict(self, include_program=False):
        result = {'status': self.status, 'reason': self.reason, 'start': self.start,
                  'bursts': [burst.as_dict() for burst in self.bursts],
                  'tail_records': list(self.tail_records), 'connector': self.connector,
                  'endpoint': self.endpoint, 'bit_budget': self.bit_budget,
                  'consumed_steps': self.consumed_steps, 'phase_reads': self.phase_reads,
                  'dependency_trace': [list(edge) for edge in self.dependency_trace]}
        if include_program:
            result['family'] = self.family.as_dict() if self.family else None
        return result


def recognize(n: int) -> Recognition:
    if type(n) is not int or n < 1:
        raise ValueError('a positive integer input is required')
    if n == 1:
        return Recognition('terminal', 'input is one', n)
    bits, budget, consumed, reads = n.bit_length(), 39 * n.bit_length(), 0, 0
    current = burst_start = n
    phases, bursts, records, edges = [], [], [], []
    connector = None

    def result(status, reason, endpoint=None, family=None):
        return Recognition(status, reason, n, tuple(bursts), tuple(records), connector,
                           endpoint, family, budget, consumed, reads, tuple(edges))

    def gap(reason):
        return result('coverage_gap', reason)

    def consume(amount):
        nonlocal consumed
        before = budget - consumed
        consumed += amount
        edges.append((before, budget - consumed))

    def success(endpoint, stage):
        family = make_family(tuple(bursts), connector['length'] if connector else 0)
        if not contains(family, n) or family.program.steps != consumed or not endpoint < n:
            raise AssertionError('the exact original-target program guard fails')
        if not consumed < budget:
            raise AssertionError('the proved strict full-word bound fails')
        if stage == 'connector' and not consumed < 31 * bits:
            raise AssertionError('the proved immediate-connector bound fails')
        return result('recognized', f'{stage} closes the original target', endpoint, family)

    while consumed <= budget:
        if current % 2 == 0:
            return gap('an expanding phase requires an odd input')
        a = v2(current + 1)
        reads += 1
        if a < 2:
            return gap('the next burst requires an odd run of at least two')
        if consumed + a + 1 > budget:
            return gap('the proved original-input step budget is exhausted')
        entry = (3 ** a * ((current + 1) >> a) - 1) // 2
        if entry % 2 == 0:
            return gap('an extra even step occurs before the required alternating tail')
        if not entry > current > 1:
            raise AssertionError('a guarded expanding phase must increase')
        consume(a + 1)
        phases.append(a)
        current = entry
        q = v2(entry - 1) // 2
        if q == 0:
            continue
        if consumed + 2 * q > budget:
            return gap('the maximal tail exceeds the proved original-input step budget')
        consume(2 * q)
        endpoint = 1 + 3 ** q * ((entry - 1) >> (2 * q))
        bursts.append(Burst(tuple(phases), q))
        records.append({'start': burst_start, 'tail_entry': entry, 'tail_pairs': q,
                        'endpoint': endpoint, 'below_original_target': endpoint < n,
                        'endpoint_is_odd': bool(endpoint % 2)})
        if endpoint < n:
            return success(endpoint, f'tail_{len(bursts)}')
        if len(bursts) == 2:
            return gap('the second maximal tail still lies above the original target')
        if endpoint % 2 == 0:
            b = v2(endpoint)
            if b > bits:
                return gap('the maximal even connector exceeds the original bit-length guard')
            if consumed + b > budget:
                return gap('the even connector exceeds the proved original-input step budget')
            consume(b)
            after = endpoint >> b
            connector = {'before': endpoint, 'length': b, 'endpoint': after,
                         'endpoint_is_odd': bool(after % 2),
                         'below_original_target': after < n}
            if after < n:
                return success(after, 'connector')
            endpoint = after
        if endpoint % 4 != 3:
            return gap('the first tail or connector endpoint cannot begin the next expanding burst')
        current = burst_start = endpoint
        phases = []
    raise AssertionError('every continuing operation must consume a finite natural budget')


def select_certificate(n: int) -> Selection:
    parsed = recognize(n)
    if not parsed.accepted:
        return previous_select(n)
    certificate = materialize(parsed.family.program)
    block = Block(certificate.word, certificate.steps, certificate.odd_steps, certificate.offset)
    transport = TransportCertificate(certificate, (block,))
    return Selection('certified', 'bounded_even_connector', transport, 0)
