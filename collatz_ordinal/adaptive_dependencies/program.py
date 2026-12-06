"""A finite acyclic proof program with an exact, nonexpanding guard checker.

Leaf phase(a) denotes 1^a0. Sequence and repetition are checked from their
integer affine summaries; checking never expands the represented parity word.
The node array is topological: every edge points to a smaller array index.
This rejects cyclic dependencies without assuming termination of any orbit.
"""
from dataclasses import asdict, dataclass
from itertools import groupby

from collatz_ordinal.arithmetic.certificates import (
    Certificate, check_certificate, least_representative, make_certificate,
)


@dataclass(frozen=True)
class Node:
    kind: str
    parameter: int | None = None
    children: tuple[int, ...] = ()


@dataclass(frozen=True)
class Summary:
    steps: int
    odd_steps: int
    offset: int


def compose(first: Summary, second: Summary) -> Summary:
    return Summary(first.steps + second.steps, first.odd_steps + second.odd_steps,
                   3 ** second.odd_steps * first.offset
                   + (1 << first.steps) * second.offset)


def repeat(summary: Summary, repetitions: int) -> Summary:
    if type(repetitions) is not int or repetitions < 0:
        raise ValueError('repeat parameter must be a nonnegative integer')
    if repetitions == 0 or summary.steps == 0:
        return Summary(0, 0, 0)
    a, d = 3 ** summary.odd_steps, 1 << summary.steps
    numerator = a ** repetitions - d ** repetitions
    denominator = a - d
    if denominator == 0 or numerator % denominator:
        raise AssertionError('geometric affine sum failed')
    return Summary(summary.steps * repetitions, summary.odd_steps * repetitions,
                   summary.offset * (numerator // denominator))


def summaries(nodes: tuple[Node, ...]) -> tuple[Summary, ...]:
    if type(nodes) is not tuple or not nodes:
        raise ValueError('nodes must be a nonempty finite tuple')
    result = []
    for index, node in enumerate(nodes):
        if not isinstance(node, Node) or type(node.children) is not tuple:
            raise ValueError('malformed program node')
        if any(type(child) is not int or not 0 <= child < index for child in node.children):
            raise ValueError('every dependency must point to a strictly earlier node')
        if node.kind == 'phase':
            if type(node.parameter) is not int or node.parameter < 1 or node.children:
                raise ValueError('phase requires integer a>=1 and no dependencies')
            a = node.parameter
            result.append(Summary(a + 1, a, 3 ** a - (1 << a)))
        elif node.kind == 'repeat':
            if len(node.children) != 1:
                raise ValueError('repeat requires exactly one earlier dependency')
            result.append(repeat(result[node.children[0]], node.parameter))
        elif node.kind == 'sequence':
            if node.parameter is not None:
                raise ValueError('sequence has no numeric parameter')
            total = Summary(0, 0, 0)
            for child in node.children:
                total = compose(total, result[child])
            result.append(total)
        else:
            raise ValueError('unknown program node kind')
    return tuple(result)


@dataclass(frozen=True)
class ProgramCertificate:
    nodes: tuple[Node, ...]
    root: int
    depth: int
    residue: int
    lower_bound: int
    least: int
    steps: int
    odd_steps: int
    offset: int

    def as_dict(self):
        return asdict(self)


@dataclass(frozen=True)
class ProgramCheck:
    accepted: bool
    reason: str
    node_count: int | None = None
    represented_steps: int | None = None
    margin: int | None = None


def make_program_certificate(nodes: tuple[Node, ...], root: int,
                             lower_bound: int = 2) -> ProgramCertificate:
    values = summaries(nodes)
    if type(root) is not int or not 0 <= root < len(values):
        raise ValueError('invalid root index')
    if type(lower_bound) is not int or lower_bound < 1:
        raise ValueError('positive integer lower bound required')
    value = values[root]
    if value.steps < 1:
        raise ValueError('an empty program cannot certify strict descent')
    modulus = 1 << value.steps
    residue = (-value.offset * pow(3 ** value.odd_steps, -1, modulus)) % modulus
    return ProgramCertificate(nodes, root, value.steps, residue, lower_bound,
                              least_representative(residue, value.steps, lower_bound),
                              value.steps, value.odd_steps, value.offset)


def check_program(certificate: ProgramCertificate) -> ProgramCheck:
    if not isinstance(certificate, ProgramCertificate):
        return ProgramCheck(False, 'expected a program certificate')
    numeric = ('root', 'depth', 'residue', 'lower_bound', 'least', 'steps', 'odd_steps', 'offset')
    if any(type(getattr(certificate, field)) is not int for field in numeric):
        return ProgramCheck(False, 'certificate fields must be integers')
    try:
        values = summaries(certificate.nodes)
    except (ValueError, TypeError, AttributeError) as error:
        return ProgramCheck(False, str(error))
    if not 0 <= certificate.root < len(values):
        return ProgramCheck(False, 'root index is out of range')
    value = values[certificate.root]
    if (certificate.steps, certificate.odd_steps, certificate.offset) != (
            value.steps, value.odd_steps, value.offset):
        return ProgramCheck(False, 'claimed affine summary is incorrect')
    if not 1 <= value.steps <= certificate.depth or certificate.lower_bound < 1:
        return ProgramCheck(False, 'invalid depth or positive lower bound')
    if not 0 <= certificate.residue < (1 << certificate.depth):
        return ProgramCheck(False, 'residue is not normalized')
    a, d = 3 ** value.odd_steps, 1 << value.steps
    if (a * certificate.residue + value.offset) % d:
        return ProgramCheck(False, 'residue violates the exact program guard')
    least = least_representative(certificate.residue, certificate.depth, certificate.lower_bound)
    if certificate.least != least:
        return ProgramCheck(False, 'claimed least representative is incorrect')
    if d <= a:
        return ProgramCheck(False, 'program affine slope is not contracting')
    margin = (d - a) * least - value.offset
    if margin <= 0:
        return ProgramCheck(False, 'strict original-target inequality fails')
    return ProgramCheck(True, 'every guarded input has strict original-target descent',
                        len(certificate.nodes), value.steps, margin)


def expand(nodes: tuple[Node, ...], root: int) -> str:
    """Optional interoperability only; not called by the compressed checker."""
    summaries(nodes)
    if type(root) is not int or not 0 <= root < len(nodes):
        raise ValueError('invalid root index')
    words = []
    for node in nodes:
        if node.kind == 'phase':
            words.append('1' * node.parameter + '0')
        elif node.kind == 'repeat':
            words.append(words[node.children[0]] * node.parameter)
        else:
            words.append(''.join(words[child] for child in node.children))
    return words[root]


def materialize(certificate: ProgramCertificate) -> Certificate:
    checked = check_program(certificate)
    if not checked.accepted:
        raise ValueError(checked.reason)
    word = expand(certificate.nodes, certificate.root)
    result = make_certificate(certificate.depth, certificate.residue, word,
                              certificate.lower_bound)
    if not check_certificate(result).accepted:
        raise AssertionError('compressed program disagrees with the independent flat checker')
    return result


def family_program(phase_lengths: tuple[int, ...], h: int) -> ProgramCertificate:
    """Compile arbitrary one-even phases and a final odd/contracting ladder.

    Consecutive equal phases are powers of one shared node. The 2h tail
    calls are a single repetition node. Tier claims are external to this
    arithmetic checker and refer to the frozen hierarchy.
    """
    if type(phase_lengths) is not tuple or any(type(a) is not int or a < 2 for a in phase_lengths):
        raise ValueError('phase lengths must be a tuple of integers at least two')
    if type(h) is not int or h < 59:
        raise ValueError('final odd run must be at least 59')
    s, t = sum(phase_lengths), len(phase_lengths)
    if not 3 ** (s + 3 * h) < (1 << (s + t + 5 * h)):
        raise ValueError('exact contraction budget fails')
    nodes, phase_ids, power_ids = [], {}, {}

    def phase(a):
        if a not in phase_ids:
            phase_ids[a] = len(nodes)
            nodes.append(Node('phase', a))
        return phase_ids[a]

    def power(child, repetitions):
        if repetitions == 1:
            return child
        key = (child, repetitions)
        if key not in power_ids:
            power_ids[key] = len(nodes)
            nodes.append(Node('repeat', repetitions, (child,)))
        return power_ids[key]

    children = []
    for a, group in groupby(phase_lengths):
        count = sum(1 for _ in group)
        children.append(power(phase(a), count))
    children.append(phase(h))
    children.append(power(phase(1), 2 * h))
    root = len(nodes)
    nodes.append(Node('sequence', children=tuple(children)))
    result = make_program_certificate(tuple(nodes), root)
    if not check_program(result).accepted:
        raise AssertionError('uniform family did not pass compressed original-target checking')
    return result
