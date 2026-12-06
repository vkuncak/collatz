"""A recursive source proof with an input-derived, unbounded natural parameter.

At y=1+4^t*b with b positive odd, the source word10 maps (t,b) to
(t-1,3b). The base state is even and uses0. This is not a supplied fuel cap:
t is computed exactly from v2(y-1), and every recursive call lowers it.
"""
from dataclasses import dataclass
from collatz_ordinal.arithmetic.certificates import make_certificate, check_certificate, affine_word
from .guards import DyadicGuard, compile_chain


EVEN_SOURCE = make_certificate(1, 0, '0')
ODD_ONE_SOURCE = make_certificate(2, 1, '10')


def ladder_parameter(y: int) -> int:
    if type(y) is not int or y < 2:
        raise ValueError('a positive nonterminal ladder input is required')
    difference = y - 1
    valuation = (difference & -difference).bit_length() - 1
    if valuation % 2:
        raise ValueError('this ladder requires an even valuation of y-1')
    return valuation // 2


def ladder_certificate(parameter: int) -> dict:
    if type(parameter) is not int or parameter < 0:
        raise ValueError('parameter must be a nonnegative integer')
    certificate = EVEN_SOURCE
    levels = [{'parameter': 0, 'word': '0', 'least': 2,
               'child_parameter': None, 'kind': 'even base'}]
    for t in range(1, parameter + 1):
        result = compile_chain('', (ODD_ONE_SOURCE, certificate))
        certificate = result['certificate']
        modulus = 1 << (2 * t + 1)
        expected_residue = (1 + (1 << (2 * t))) % modulus
        if (certificate.depth != 2 * t + 1 or certificate.residue != expected_residue
                or certificate.least != 1 + (1 << (2 * t))):
            raise AssertionError('recursive guard pullback does not equal the valuation class')
        levels.append({'parameter': t, 'word': certificate.word,
                       'least': certificate.least, 'child_parameter': t - 1,
                       'kind': 'source10 then smaller ladder'})
    if certificate.word != '10' * parameter + '0':
        raise AssertionError('recursive source grammar produced the wrong word')
    return {'certificate': certificate, 'levels': levels}


def replay_ladder(y: int) -> dict:
    initial = y
    t = ladder_parameter(y)
    initial_parameter = t
    odd_unit = (y - 1) // (1 << (2 * t))
    if odd_unit <= 0 or odd_unit % 2 != 1:
        raise AssertionError('invalid positive odd unit')
    trace = []
    while t:
        if y < 5 or y % 4 != 1:
            raise AssertionError('source10 lower-bound or residue guard failed')
        new_y = (3 * y + 1) // 4
        new_t = ladder_parameter(new_y)
        if new_t != t - 1 or not new_y < y:
            raise AssertionError('recursive parameter or source descent failed')
        trace.append({'source': '10', 'before': y, 'after': new_y,
                      'rank_before': t, 'rank_after': new_t})
        y, t = new_y, new_t
    if y % 2:
        raise AssertionError('rank-zero ladder input is not even')
    endpoint = y // 2
    trace.append({'source': '0', 'before': y, 'after': endpoint,
                  'rank_before': 0, 'rank_after': None})
    if endpoint != (1 + 3 ** initial_parameter * odd_unit) // 2:
        raise AssertionError('closed recursive endpoint failed')
    return {'start': initial, 'parameter': initial_parameter,
            'odd_unit': odd_unit, 'endpoint': endpoint, 'trace': trace}


def lift_prefix_into_ladder(prefix: str, parameter: int,
                            required_input: int | None = None) -> dict:
    ladder = ladder_certificate(parameter)
    compiled = compile_chain(prefix, (ladder['certificate'],), required_input=required_input)
    return {**compiled, 'ladder_levels': ladder['levels']}


@dataclass(frozen=True)
class MonotoneLadderFamily:
    """A successful seed generates all longer exact-valuation ladders.

    The seed remains an explicit lower bound. A later class never silently
    claims excluded smaller starts. Certificate length can grow with the
    input-derived parameter; this alone is not a claim that all its steps
    are necessary before the original target is first crossed.
    """
    prefix: str
    seed: int
    base_parameter: int

    @classmethod
    def from_seed(cls, prefix: str, seed: int):
        if type(seed) is not int or seed < 2:
            raise ValueError('seed must exceed one')
        affine = affine_word(prefix)
        if seed % (1 << affine.steps) != affine.residue:
            raise ValueError('seed does not have the stated prefix')
        entry = (3 ** affine.odd_steps * seed + affine.offset) // (1 << affine.steps)
        parameter = ladder_parameter(entry)
        child = ladder_certificate(parameter)['certificate']
        compile_chain(prefix, (child,), entry=DyadicGuard(0, 0, seed), required_input=seed)
        return cls(prefix, seed, parameter)

    def certificate(self, parameter: int):
        if type(parameter) is not int or parameter < self.base_parameter:
            raise ValueError('parameter is below the proved monotone-tail range')
        child = ladder_certificate(parameter)['certificate']
        return compile_chain(self.prefix, (child,), entry=DyadicGuard(0, 0, self.seed))

    def select(self, n: int):
        if type(n) is not int or n < 2:
            raise ValueError('a positive nonterminal integer is required')
        if n < self.seed:
            return None
        affine = affine_word(self.prefix)
        if n % (1 << affine.steps) != affine.residue:
            return None
        entry = (3 ** affine.odd_steps * n + affine.offset) // (1 << affine.steps)
        try:
            parameter = ladder_parameter(entry)
        except ValueError:
            return None
        if parameter < self.base_parameter:
            return None
        result = self.certificate(parameter)
        if not result['guard'].contains(n):
            raise AssertionError('monotone-tail theorem failed to retain the original input')
        return result['certificate']


def compile_actual_odd_ladder(h: int) -> dict:
    """Independently compile the uniform word 1^h 0 (10)^(2h)."""
    if type(h) is not int or h < 2:
        raise ValueError('h must be an integer at least two')
    return compile_chain('1' * h + '0', (ODD_ONE_SOURCE,) * (2 * h))


def compile_nested_ladder(t: int, h: int) -> dict:
    """Compile the classes separating every level of the frozen hierarchy.

    The affine checker certifies the displayed class. The minimum-tier
    statement additionally depends on the frozen base grammar and is proved
    in REPORT.md, rather than inferred from this finite certificate.
    """
    if type(t) is not int or t < 0 or type(h) is not int or h < max(59, t):
        raise ValueError('require integer t>=0 and h>=max(59,t)')
    prefix = '110' * t + '1' * h + '0'
    return compile_chain(prefix, (ODD_ONE_SOURCE,) * (2 * h))
