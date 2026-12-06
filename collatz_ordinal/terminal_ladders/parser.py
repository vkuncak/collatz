"""Recognize all descending terminal ladders within 5*bit_length(n) bits.

The bound follows from the existence of a descent of this precise grammar.
It guarantees completeness for that grammar, not for general Collatz orbits.
Unknown inputs return a gap without any unbounded trajectory or tier search.
"""
from dataclasses import dataclass

from collatz_ordinal.adaptive_dependencies.program import materialize
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import Block, Selection, TransportCertificate
from .program import TerminalFamily, contains, make_family


def v2(n: int) -> int:
    if type(n) is not int or n < 1:
        raise ValueError('a positive integer is required')
    return (n & -n).bit_length() - 1


@dataclass(frozen=True)
class Recognition:
    status: str
    reason: str
    start: int
    phase_lengths: tuple[int, ...] = ()
    final_odd_run: int | None = None
    tail_pairs: int | None = None
    tail_entry: int | None = None
    endpoint: int | None = None
    family: TerminalFamily | None = None
    bit_budget: int = 0
    consumed_bits: int = 0
    phase_reads: int = 0
    dependency_trace: tuple[tuple[int, int], ...] = ()

    @property
    def accepted(self) -> bool:
        return self.status == 'recognized'

    @property
    def successful_level(self) -> int | None:
        return self.family.successful_level if self.family else None

    def as_dict(self, include_program: bool = False):
        result = {
            'status': self.status, 'reason': self.reason, 'start': self.start,
            'phase_lengths': list(self.phase_lengths),
            'final_odd_run': self.final_odd_run, 'tail_pairs': self.tail_pairs,
            'tail_entry': self.tail_entry, 'endpoint': self.endpoint,
            'successful_level': self.successful_level,
            'bit_budget': self.bit_budget, 'consumed_bits': self.consumed_bits,
            'phase_reads': self.phase_reads,
            'dependency_trace': [list(pair) for pair in self.dependency_trace],
        }
        if include_program:
            result['family'] = self.family.as_dict() if self.family else None
        return result


def recognize(n: int) -> Recognition:
    if type(n) is not int or n < 1:
        raise ValueError('a positive integer is required')
    if n == 1:
        return Recognition('terminal', 'input is one', n)
    budget, current, consumed, reads = 5 * n.bit_length(), n, 0, 0
    phases, edges = [], []

    def gap(reason):
        return Recognition('coverage_gap', reason, n, tuple(phases),
                           bit_budget=budget, consumed_bits=consumed,
                           phase_reads=reads, dependency_trace=tuple(edges))

    while consumed <= budget:
        if current % 2 == 0:
            return gap('a preliminary or terminal phase must start odd')
        a = v2(current + 1)
        reads += 1
        if a < 2:
            return gap('the first one-odd-run delimiter has ended the phase list')
        if consumed + a + 1 > budget:
            return gap('the proved input-derived parity budget is exhausted')
        odd_endpoint = 3 ** a * ((current + 1) >> a) - 1
        entry = odd_endpoint // 2
        if entry % 2 == 0:
            return gap('the actual even run exceeds one step')
        if not entry > current > 1:
            raise AssertionError('a one-even phase with a>=2 must expand')
        pair_count = v2(entry - 1) // 2
        if a >= 3 and pair_count >= 4:
            coefficient = (entry - 1) >> (2 * pair_count)
            endpoint = 1 + 3 ** pair_count * coefficient
            if endpoint < n:
                family = make_family(tuple(phases), a, pair_count)
                if not contains(family, n):
                    raise AssertionError('the guarded input violates its exact affine cutoff class')
                return Recognition('recognized', 'the maximal guarded terminal tail closes the original target',
                                   n, tuple(phases), a, pair_count, entry, endpoint, family,
                                   budget, consumed + a + 1, reads, tuple(edges))
        if pair_count:
            return gap('the first alternating tail does not provide an admitted original-target descent')
        before = budget - consumed
        consumed += a + 1
        edges.append((before, budget - consumed))
        phases.append(a)
        current = entry
    raise AssertionError('every continuing parser edge must decrease its finite budget')


def select_certificate(n: int, fallback_level: int = 3) -> Selection:
    if type(fallback_level) is not int or fallback_level < 0:
        raise ValueError('fallback level must be a nonnegative integer')
    recognized = recognize(n)
    if recognized.accepted:
        certificate = materialize(recognized.family.program)
        block = Block(certificate.word, certificate.steps, certificate.odd_steps, certificate.offset)
        transport = TransportCertificate(certificate, (block,))
        return Selection('certified', f'terminal_ladder_tier_{recognized.successful_level}', transport, 0)
    return resolve(n, fallback_level).selection
