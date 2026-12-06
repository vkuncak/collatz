"""Exact guarded families with an arbitrary terminal number of 10 pairs.

Unlike cycles 5 and 6, neither q=2h nor a conservative multiplier budget is
required. A contracting word is admitted above its exact affine threshold.
The dependency-tier theorem is separate from the arithmetic program check.
"""
from dataclasses import dataclass
from itertools import groupby

from collatz_ordinal.adaptive_dependencies.program import (
    Node, ProgramCertificate, check_program, make_program_certificate, summaries,
)


@dataclass(frozen=True)
class TerminalFamily:
    phase_lengths: tuple[int, ...]
    final_odd_run: int
    tail_pairs: int
    program: ProgramCertificate

    @property
    def successful_level(self) -> int:
        return len(self.phase_lengths) + 1

    def as_dict(self):
        return {
            'family': 'terminal_ladder',
            'phase_lengths': list(self.phase_lengths),
            'final_odd_run': self.final_odd_run,
            'tail_pairs': self.tail_pairs,
            'successful_level': self.successful_level,
            'program': self.program.as_dict(),
        }


def ladder_nodes(phases: tuple[int, ...], h: int, q: int) -> tuple[tuple[Node, ...], int]:
    if type(phases) is not tuple or any(type(a) is not int or a < 2 for a in phases):
        raise ValueError('preliminary phase lengths must be a tuple of integers at least two')
    if type(h) is not int or h < 3:
        raise ValueError('terminal odd run must be at least three')
    if type(q) is not int or q < 4:
        raise ValueError('at least four guarded terminal pairs are required')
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

    for a, group in groupby(phases):
        children.append(power(leaf(a), sum(1 for _ in group)))
    children.extend((leaf(h), power(leaf(1), q)))
    root = len(nodes)
    nodes.append(Node('sequence', children=tuple(children)))
    return tuple(nodes), root


def make_family(phases: tuple[int, ...], h: int, q: int) -> TerminalFamily:
    """Return the maximal cutoff class for the supplied contracting word.

    A certificate requires n > b/(2^k-3^s). The cutoff below is the smallest
    positive integer at least two enforcing that strict inequality. Its
    least eligible residue representative is independently recomputed.
    """
    nodes, root = ladder_nodes(phases, h, q)
    value = summaries(nodes)[root]
    contraction = (1 << value.steps) - 3 ** value.odd_steps
    if contraction <= 0:
        raise ValueError('the supplied terminal ladder does not have contracting affine slope')
    cutoff = max(2, value.offset // contraction + 1)
    certificate = make_program_certificate(nodes, root, lower_bound=cutoff)
    checked = check_program(certificate)
    if not checked.accepted:
        raise AssertionError('the exact affine cutoff did not certify the terminal ladder')
    return TerminalFamily(phases, h, q, certificate)


def contains(family: TerminalFamily, n: int) -> bool:
    if type(n) is not int or n < family.program.lower_bound:
        return False
    return n % (1 << family.program.depth) == family.program.residue


def check_family(family: TerminalFamily) -> bool:
    """Validate arithmetic soundness and the named grammar behind its tier."""
    if not isinstance(family, TerminalFamily):
        return False
    try:
        expected = make_family(family.phase_lengths, family.final_odd_run, family.tail_pairs)
    except (ValueError, TypeError, AttributeError):
        return False
    return expected == family and check_program(family.program).accepted
