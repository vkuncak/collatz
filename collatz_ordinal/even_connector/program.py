"""Exact acyclic phase/tail programs with one optional maximal even run.

This checker extends the earlier program language in a new module only:
an even(b) leaf has summary (b,0,0). A terminal maximal even connector
requires an extra endpoint parity bit. The length budget counts actual
steps, while certificate depth separately records this additional guard.
"""
from dataclasses import asdict, dataclass
from itertools import groupby

from collatz_ordinal.adaptive_dependencies.program import Node, Summary, compose, repeat
from collatz_ordinal.arithmetic.certificates import (
    Certificate, check_certificate, least_representative, make_certificate,
)
from collatz_ordinal.two_burst.program import Burst


def summaries(nodes: tuple[Node, ...]) -> tuple[Summary, ...]:
    if type(nodes) is not tuple or not nodes:
        raise ValueError('a nonempty finite node tuple is required')
    result = []
    for index, node in enumerate(nodes):
        if not isinstance(node, Node) or type(node.children) is not tuple:
            raise ValueError('invalid node or dependency tuple')
        if any(type(child) is not int or not 0 <= child < index for child in node.children):
            raise ValueError('every dependency must point to a strictly earlier node')
        if node.kind in ('phase', 'even'):
            if type(node.parameter) is not int or node.parameter < 1 or node.children:
                raise ValueError('a leaf requires a positive integer and no children')
            a = node.parameter
            result.append(Summary(a + 1, a, 3 ** a - (1 << a))
                          if node.kind == 'phase' else Summary(a, 0, 0))
        elif node.kind == 'repeat':
            if len(node.children) != 1:
                raise ValueError('repeat requires exactly one earlier child')
            result.append(repeat(result[node.children[0]], node.parameter))
        elif node.kind == 'sequence':
            if node.parameter is not None:
                raise ValueError('sequence has no numeric parameter')
            value = Summary(0, 0, 0)
            for child in node.children:
                value = compose(value, result[child])
            result.append(value)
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
    endpoint_parity: int | None = None

    def as_dict(self):
        return asdict(self)


@dataclass(frozen=True)
class ProgramCheck:
    accepted: bool
    reason: str


def make_program_certificate(nodes: tuple[Node, ...], root: int,
                             lower_bound: int, endpoint_parity: int | None = None) -> ProgramCertificate:
    values = summaries(nodes)
    if type(root) is not int or not 0 <= root < len(values):
        raise ValueError('invalid root index')
    if type(lower_bound) is not int or lower_bound < 1:
        raise ValueError('a positive integer lower bound is required')
    if endpoint_parity is not None and (type(endpoint_parity) is not int or endpoint_parity not in (0, 1)):
        raise ValueError('endpoint parity is absent or zero or one')
    value = values[root]
    if value.steps < 1:
        raise ValueError('a strict descent word cannot be empty')
    depth = value.steps + (endpoint_parity is not None)
    modulus = 1 << depth
    target = 0 if endpoint_parity is None else endpoint_parity << value.steps
    residue = ((target - value.offset) * pow(3 ** value.odd_steps, -1, modulus)) % modulus
    return ProgramCertificate(nodes, root, depth, residue, lower_bound,
                              least_representative(residue, depth, lower_bound),
                              value.steps, value.odd_steps, value.offset, endpoint_parity)


def check_program(certificate: ProgramCertificate) -> ProgramCheck:
    if not isinstance(certificate, ProgramCertificate):
        return ProgramCheck(False, 'expected an even-connector program certificate')
    fields = ('root', 'depth', 'residue', 'lower_bound', 'least', 'steps', 'odd_steps', 'offset')
    if any(type(getattr(certificate, field)) is not int for field in fields):
        return ProgramCheck(False, 'numeric fields must be integers')
    if (certificate.endpoint_parity is not None
            and (type(certificate.endpoint_parity) is not int or certificate.endpoint_parity not in (0, 1))):
        return ProgramCheck(False, 'invalid endpoint parity')
    try:
        values = summaries(certificate.nodes)
    except (ValueError, TypeError, AttributeError) as error:
        return ProgramCheck(False, str(error))
    if not 0 <= certificate.root < len(values):
        return ProgramCheck(False, 'root index is invalid')
    value = values[certificate.root]
    if (certificate.steps, certificate.odd_steps, certificate.offset) != (
            value.steps, value.odd_steps, value.offset):
        return ProgramCheck(False, 'the affine summary is incorrect')
    if not 1 <= value.steps <= certificate.depth or certificate.lower_bound < 1:
        return ProgramCheck(False, 'invalid length, depth, or lower bound')
    if not 0 <= certificate.residue < 1 << certificate.depth:
        return ProgramCheck(False, 'residue is not normalized')
    numerator = 3 ** value.odd_steps * certificate.residue + value.offset
    denominator = 1 << value.steps
    if numerator % denominator:
        return ProgramCheck(False, 'the chronological parity guard fails')
    if certificate.endpoint_parity is not None:
        if certificate.depth <= value.steps or (numerator // denominator) % 2 != certificate.endpoint_parity:
            return ProgramCheck(False, 'the guarded endpoint parity is not preserved')
    if certificate.least != least_representative(certificate.residue, certificate.depth, certificate.lower_bound):
        return ProgramCheck(False, 'the least eligible representative is incorrect')
    delta = denominator - 3 ** value.odd_steps
    if delta <= 0 or delta * certificate.least <= value.offset:
        return ProgramCheck(False, 'strict descent below the original input fails')
    return ProgramCheck(True, 'exact guarded original-target descent')


def expand(nodes: tuple[Node, ...], root: int) -> str:
    summaries(nodes)
    if type(root) is not int or not 0 <= root < len(nodes):
        raise ValueError('invalid root index')
    words = []
    for node in nodes:
        if node.kind == 'phase':
            words.append('1' * node.parameter + '0')
        elif node.kind == 'even':
            words.append('0' * node.parameter)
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
    flat = make_certificate(certificate.depth, certificate.residue, word, certificate.lower_bound)
    if not check_certificate(flat).accepted:
        raise AssertionError('the independent flat checker rejects the compressed program')
    return flat


@dataclass(frozen=True)
class Family:
    bursts: tuple[Burst, ...]
    connector_length: int
    program: ProgramCertificate

    def as_dict(self):
        return {'family': 'at_most_two_bursts_with_even_connector',
                'bursts': [burst.as_dict() for burst in self.bursts],
                'connector_length': self.connector_length,
                'program': self.program.as_dict()}


def burst_nodes(bursts: tuple[Burst, ...], connector_length: int = 0) -> tuple[tuple[Node, ...], int]:
    if (type(bursts) is not tuple or not 1 <= len(bursts) <= 2
            or any(not isinstance(burst, Burst) for burst in bursts)):
        raise ValueError('one or two valid bursts are required')
    if type(connector_length) is not int or connector_length < 0:
        raise ValueError('connector length must be a nonnegative integer')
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

    for index, burst in enumerate(bursts):
        for a, group in groupby(burst.phase_lengths):
            children.append(power(leaf(a), sum(1 for _ in group)))
        children.append(power(leaf(1), burst.tail_pairs))
        if index == 0 and connector_length:
            children.append(len(nodes))
            nodes.append(Node('even', connector_length))
    root = len(nodes)
    nodes.append(Node('sequence', children=tuple(children)))
    return tuple(nodes), root


def make_family(bursts: tuple[Burst, ...], connector_length: int = 0) -> Family:
    nodes, root = burst_nodes(bursts, connector_length)
    summary = summaries(nodes)[root]
    delta = (1 << summary.steps) - 3 ** summary.odd_steps
    if delta <= 0:
        raise ValueError('the full original-target slope does not contract')
    cutoff = max(2, summary.offset // delta + 1,
                 (1 << (connector_length - 1)) if connector_length else 2)
    endpoint_parity = 1 if connector_length and len(bursts) == 1 else None
    program = make_program_certificate(nodes, root, cutoff, endpoint_parity)
    if not check_program(program).accepted:
        raise AssertionError('the exact connector program failed checking')
    return Family(bursts, connector_length, program)


def bridge_family(first_prefix: tuple[int, ...], second_prefix: tuple[int, ...],
                  h: int, q: int) -> Family:
    """Named P5 T1 0 bridge; exact-tier claims require the separate proof."""
    if any(type(phases) is not tuple or any(type(a) is not int or a < 2 for a in phases)
           for phases in (first_prefix, second_prefix)):
        raise ValueError('preliminary runs must be integers at least two')
    if type(h) is not int or h < 3 or type(q) is not int or q < 4:
        raise ValueError('require terminal h>=3 and q>=4')
    return make_family((Burst(first_prefix + (5,), 1), Burst(second_prefix + (h,), q)), 1)


def check_family(family: Family) -> bool:
    if not isinstance(family, Family):
        return False
    try:
        expected = make_family(family.bursts, family.connector_length)
    except (ValueError, TypeError, AttributeError):
        return False
    return expected == family and check_program(family.program).accepted


def contains(family: Family, n: int) -> bool:
    return (type(n) is int and n >= family.program.lower_bound
            and n % (1 << family.program.depth) == family.program.residue)


def replay_family(family: Family, n: int | None = None) -> dict:
    if not check_family(family):
        raise ValueError('invalid even-connector family')
    n = family.program.least if n is None else n
    if not contains(family, n):
        raise ValueError('original cutoff or residue guard fails')
    current, records, connector, earliest = n, [], None, None
    for index, burst in enumerate(family.bursts):
        start, phases = current, []
        for a in burst.phase_lengths:
            actual = ((current + 1) & -(current + 1)).bit_length() - 1
            if current % 2 == 0 or actual != a:
                raise AssertionError('the actual maximal odd-run guard fails')
            endpoint = (3 ** a * ((current + 1) >> a) - 1) // 2
            if endpoint % 2 == 0 or not endpoint > current > 1:
                raise AssertionError('the expanding one-even phase guard fails')
            phases.append({'before': current, 'odd_run': a, 'after': endpoint})
            current = endpoint
        entry = current
        valuation = ((entry - 1) & -(entry - 1)).bit_length() - 1
        if valuation < 2 * burst.tail_pairs:
            raise AssertionError('the alternating-tail guard fails')
        current = 1 + 3 ** burst.tail_pairs * ((entry - 1) >> (2 * burst.tail_pairs))
        maximum = valuation // 2
        if not entry ** 3 < current ** 4:
            raise AssertionError('the tail growth inequality fails')
        if current < n and earliest is None:
            earliest = f'tail_{index + 1}'
        records.append({'start': start, 'phases': phases, 'tail_entry': entry,
                        'tail_pairs': burst.tail_pairs, 'maximal_tail_pairs': maximum,
                        'endpoint': current, 'below_original_target': current < n})
        if index == 0 and family.connector_length:
            b = family.connector_length
            actual = (current & -current).bit_length() - 1
            if actual != b or maximum != burst.tail_pairs or b > n.bit_length():
                raise AssertionError('the maximal connector or original-input cap guard fails')
            before = current
            current >>= b
            connector = {'before': before, 'length': b, 'endpoint': current,
                         'endpoint_is_odd': bool(current % 2), 'below_original_target': current < n}
            if current < n and earliest is None:
                earliest = 'connector'
        if index + 1 < len(family.bursts) and (maximum != burst.tail_pairs or current % 4 != 3):
            raise AssertionError('the next burst requires a maximal tail and odd run at least two')
    direct = (3 ** family.program.odd_steps * n + family.program.offset) // (1 << family.program.steps)
    if current != direct or not 1 <= current < n:
        raise AssertionError('the full program did not descend below its original input')
    if not family.program.steps < 39 * n.bit_length():
        raise AssertionError('the proved complete-word budget fails')
    if family.connector_length and len(family.bursts) == 1:
        if not family.program.steps < 31 * n.bit_length():
            raise AssertionError('the terminal connector length bound fails')
    return {'original_target': n, 'bursts': records, 'connector': connector,
            'endpoint': current, 'earliest_success_stage': earliest,
            'steps': family.program.steps, 'guard_depth': family.program.depth}
