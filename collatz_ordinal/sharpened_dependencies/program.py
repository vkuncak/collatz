"""The h>=3 family compiler, reusing the prior acyclic program checker."""
from itertools import groupby

from collatz_ordinal.adaptive_dependencies.program import (
    Node, ProgramCertificate, check_program, make_program_certificate,
    materialize, summaries, expand,
)


def family_program(phase_lengths: tuple[int, ...], h: int) -> ProgramCertificate:
    if type(phase_lengths) is not tuple or any(type(a) is not int or a < 2 for a in phase_lengths):
        raise ValueError('phase lengths must be a tuple of integers at least two')
    if type(h) is not int or h < 3:
        raise ValueError('the sharp separating terminal odd run requires h>=3')
    s, t = sum(phase_lengths), len(phase_lengths)
    if not 3 ** (s + 3 * h) < (1 << (s + t + 5 * h)):
        raise ValueError('exact contraction budget fails')
    nodes, phase_ids, power_ids = [], {}, {}

    def phase(a):
        if a not in phase_ids:
            phase_ids[a] = len(nodes)
            nodes.append(Node('phase', a))
        return phase_ids[a]

    def power(child, count):
        if count == 1:
            return child
        key = (child, count)
        if key not in power_ids:
            power_ids[key] = len(nodes)
            nodes.append(Node('repeat', count, (child,)))
        return power_ids[key]

    children = []
    for a, group in groupby(phase_lengths):
        count = sum(1 for _ in group)
        children.append(power(phase(a), count))
    children.append(phase(h))
    children.append(power(phase(1), 2 * h))
    root = len(nodes)
    nodes.append(Node('sequence', children=tuple(children)))
    certificate = make_program_certificate(tuple(nodes), root)
    if not check_program(certificate).accepted:
        raise AssertionError('sharpened family failed independent original-target checking')
    return certificate
