"""A total input-derived recognizer; no orbit-length or tier search is used.

For the admitted grammar, a proved inequality bounds all preceding phase
bits by 2*bit_length(original_input+5). Each closed phase consumes those
bits. Unknown inputs return an explicit gap. Public selection preserves
the previous level-three acceptance set by an independently total fallback.
"""
from dataclasses import dataclass

from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import Block, Selection, TransportCertificate
from .program import ProgramCertificate, family_program, materialize, check_program


def v2(value: int) -> int:
    if type(value) is not int or value < 1:
        raise ValueError('valuation requires a positive integer')
    return (value & -value).bit_length() - 1


@dataclass(frozen=True)
class Recognition:
    status: str
    reason: str
    start: int
    phase_lengths: tuple[int, ...] = ()
    final_odd_run: int | None = None
    successful_level: int | None = None
    program: ProgramCertificate | None = None
    bit_budget: int = 0
    consumed_prefix_bits: int = 0
    phase_reads: int = 0
    dependency_trace: tuple[tuple[int, int], ...] = ()

    @property
    def accepted(self):
        return self.status == 'recognized'

    def as_dict(self, include_program: bool = False):
        result = {
            'status': self.status, 'reason': self.reason, 'start': self.start,
            'phase_lengths': list(self.phase_lengths), 'final_odd_run': self.final_odd_run,
            'successful_level': self.successful_level, 'bit_budget': self.bit_budget,
            'consumed_prefix_bits': self.consumed_prefix_bits, 'phase_reads': self.phase_reads,
            'dependency_trace': [list(pair) for pair in self.dependency_trace],
        }
        if include_program:
            result['program'] = self.program.as_dict() if self.program else None
        return result


def recognize(n: int) -> Recognition:
    if type(n) is not int or n < 1:
        raise ValueError('a positive integer is required')
    if n == 1:
        return Recognition('terminal', 'input is one', n)
    bit_budget = 2 * (n + 5).bit_length()
    current, prefix_bits, odd_sum, reads = n, 0, 0, 0
    phases, edges = [], []

    def gap(reason):
        return Recognition('coverage_gap', reason, n, tuple(phases),
                           bit_budget=bit_budget, consumed_prefix_bits=prefix_bits,
                           phase_reads=reads, dependency_trace=tuple(edges))

    while prefix_bits <= bit_budget:
        if current % 2 == 0:
            return gap('grammar requires an odd phase input')
        h = v2(current + 1)
        reads += 1
        if h < 2:
            return gap('an odd run of one is outside the preceding-phase grammar')
        # Exactly h odd steps, then one even step, in closed form.
        odd_endpoint = 3 ** h * ((current + 1) >> h) - 1
        endpoint = odd_endpoint // 2
        if endpoint % 2 == 0:
            return gap('actual even run has more than one step')
        if endpoint <= current:
            raise AssertionError('an a>=2 one-even phase must expand')
        if h >= 59 and v2(endpoint - 1) >= 4 * h:
            if not 3 ** (odd_sum + 3 * h) < (1 << (odd_sum + len(phases) + 5 * h)):
                return gap('long alternating tail has insufficient contraction budget')
            program = family_program(tuple(phases), h)
            if not check_program(program).accepted or n % (1 << program.depth) != program.residue:
                raise AssertionError('recognized exact guards disagree with the compressed certificate')
            return Recognition('recognized', 'exact guarded phase-list family', n,
                               tuple(phases), h, len(phases) + 1, program,
                               bit_budget, prefix_bits, reads, tuple(edges))
        if prefix_bits + h + 1 > bit_budget:
            return gap('proved original-input precision budget exhausted')
        before = bit_budget - prefix_bits
        prefix_bits += h + 1
        edges.append((before, bit_budget - prefix_bits))
        phases.append(h)
        odd_sum += h
        current = endpoint
    raise AssertionError('every parser iteration must consume its finite structural budget')


def select_certificate(n: int, fallback_level: int = 3) -> Selection:
    if type(fallback_level) is not int or fallback_level < 0:
        raise ValueError('fallback level must be a nonnegative integer')
    recognized = recognize(n)
    if recognized.accepted:
        certificate = materialize(recognized.program)
        block = Block(certificate.word, certificate.steps, certificate.odd_steps,
                      certificate.offset)
        transport = TransportCertificate(certificate, (block,))
        return Selection('certified', f'adaptive_phase_list_tier_{recognized.successful_level}',
                         transport, 0)
    return resolve(n, fallback_level).selection
