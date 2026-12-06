"""Complete, independently total recognizer for the sharpened h>=3 grammar.

The original hierarchy and every cycle-five file remain unchanged. Public
selection preserves S3 and the preceding adaptive grammar because the new
grammar contains it. The minimum-tier field refers to the frozen hierarchy.
"""
from collatz_ordinal.adaptive_dependencies.parser import Recognition, v2
from collatz_ordinal.adaptive_dependencies.program import check_program, materialize
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import Block, Selection, TransportCertificate
from .program import family_program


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
        odd_endpoint = 3 ** h * ((current + 1) >> h) - 1
        endpoint = odd_endpoint // 2
        if endpoint % 2 == 0:
            return gap('actual even run has more than one step')
        if endpoint <= current:
            raise AssertionError('every parsed one-even phase must expand')
        if h >= 3 and v2(endpoint - 1) >= 4 * h:
            if not 3 ** (odd_sum + 3 * h) < (1 << (odd_sum + len(phases) + 5 * h)):
                return gap('alternating tail has insufficient contraction budget')
            program = family_program(tuple(phases), h)
            if not check_program(program).accepted or n % (1 << program.depth) != program.residue:
                raise AssertionError('recognized guards disagree with the compressed certificate')
            return Recognition('recognized', 'sharp guarded phase-list family', n,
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
    raise AssertionError('a parser continuation must consume its finite structural budget')


def select_certificate(n: int, fallback_level: int = 3) -> Selection:
    if type(fallback_level) is not int or fallback_level < 0:
        raise ValueError('fallback level must be a nonnegative integer')
    parsed = recognize(n)
    if parsed.accepted:
        certificate = materialize(parsed.program)
        block = Block(certificate.word, certificate.steps, certificate.odd_steps, certificate.offset)
        transport = TransportCertificate(certificate, (block,))
        return Selection('certified', f'sharp_phase_list_tier_{parsed.successful_level}', transport, 0)
    return resolve(n, fallback_level).selection
