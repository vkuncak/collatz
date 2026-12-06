"""Count the named A=P5 T1 0 connector family, without sampling orbits."""
from fractions import Fraction
from functools import lru_cache
from math import comb

from collatz_ordinal.terminal_ladders.density import DensityInterval


def _pair(s: int, m: int) -> None:
    if type(s) is not int or type(m) is not int or m < 1 or s < 2 * m + 1:
        raise ValueError('require integer m>=1 and s>=2m+1')


@lru_cache(maxsize=32768, typed=True)
def minimum_contracting_tail(s: int, m: int) -> int:
    """Least q>=4 with3^(s+6+q)<2^(s+m+9+2q); q<=2s."""
    _pair(s, m)
    low, high = 3, 2 * s
    while high - low > 1:
        q = (low + high) // 2
        if 3 ** (s + 6 + q) < 1 << (s + m + 9 + 2 * q):
            high = q
        else:
            low = q
    return high


def composition_count(s: int, m: int) -> int:
    if type(s) is not int or type(m) is not int or s < 0 or m < 1:
        raise ValueError('require integer s>=0 and m>=1')
    return 0 if s < 2 * m + 1 else m * comb(s - m - 2, m - 1)


def _range(maximum_total_odd: int, minimum_phases: int) -> None:
    if type(maximum_total_odd) is not int or maximum_total_odd < 3:
        raise ValueError('maximum_total_odd must be an integer at least three')
    if type(minimum_phases) is not int or minimum_phases < 1:
        raise ValueError('minimum_phases must be a positive integer')


def finite_density(maximum_total_odd: int, minimum_phases: int = 3) -> Fraction:
    _range(maximum_total_odd, minimum_phases)
    precision, numerator = 6 * maximum_total_odd + 9, 0
    for s in range(3, maximum_total_odd + 1):
        for m in range(minimum_phases, (s - 1) // 2 + 1):
            count = composition_count(s, m)
            q = minimum_contracting_tail(s, m)
            depth = s + m + 9 + 2 * q
            if depth > precision:
                raise AssertionError('proved common denominator bound failed')
            numerator += count << (precision - depth)
    return Fraction(numerator, 1 << precision)


def prefix_moment(minimum_phases: int = 3) -> Fraction:
    if type(minimum_phases) is not int or minimum_phases < 1:
        raise ValueError('minimum_phases must be a positive integer')
    r = minimum_phases - 1
    return Fraction(r + 3, 384) * Fraction(2, 3) ** r


def tail_bound(maximum_total_odd: int, minimum_phases: int = 3) -> Fraction:
    _range(maximum_total_odd, minimum_phases)
    q_lower = max(4, (maximum_total_odd + 13) // 5 + 1)
    return (prefix_moment(minimum_phases) * Fraction(3, 4) ** (maximum_total_odd + 1)
            / (1 << (2 * q_lower)))


def density_bounds(maximum_total_odd: int = 256,
                   minimum_phases: int = 3) -> DensityInterval:
    lower = finite_density(maximum_total_odd, minimum_phases)
    return DensityInterval('named_even_connector_family_density', lower,
                           lower + tail_bound(maximum_total_odd, minimum_phases),
                           {'maximum_regular_phase_odd': maximum_total_odd,
                            'minimum_regular_phases': minimum_phases,
                            'fixed_connector_word': '111110100',
                            'scope': 'named subset; min_phases>=3 is wholly new above cycle10 adaptive'})


def one_double_zero_prefix_cover(depth: int) -> Fraction:
    """Upper density of all depth-bit words with at most one overlapping00."""
    if type(depth) is not int or depth < 0:
        raise ValueError('a nonnegative integer depth is required')
    pairs = depth // 2
    return (1 + Fraction(pairs, 3)) * Fraction(3, 4) ** pairs
