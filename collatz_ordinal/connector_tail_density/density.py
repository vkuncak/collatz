"""Exact counts for arbitrary preliminary phases before (P5 T1 0) Tq."""
from fractions import Fraction
from functools import lru_cache
from math import comb

from collatz_ordinal.terminal_ladders.density import DensityInterval


def _integer(value: int, minimum: int, name: str) -> None:
    if type(value) is not int or value < minimum:
        raise ValueError(f'{name} must be an integer at least {minimum}')


@lru_cache(maxsize=8192, typed=True)
def minimum_contracting_tail(k: int) -> int:
    """Least q>=1 with 3^(2k+6+q)<2^(3k+9+2q); q<=k+2."""
    _integer(k, 0, 'preliminary phase count')
    low, high = 0, k + 2
    while high - low > 1:
        q = (low + high) // 2
        if 3 ** (2 * k + 6 + q) < 1 << (3 * k + 9 + 2 * q):
            high = q
        else:
            low = q
    return high


def cylinder_depth(k: int) -> int:
    return 3 * k + 9 + 2 * minimum_contracting_tail(k)


def _range(maximum_k: int, minimum_k: int) -> None:
    _integer(maximum_k, 0, 'maximum preliminary count')
    _integer(minimum_k, 0, 'minimum preliminary count')
    if minimum_k > maximum_k:
        raise ValueError('the minimum count must not exceed the maximum')


def finite_density(maximum_k: int, minimum_k: int = 3) -> Fraction:
    _range(maximum_k, minimum_k)
    precision = 5 * maximum_k + 13
    numerator = sum(1 << (precision - cylinder_depth(k))
                    for k in range(minimum_k, maximum_k + 1))
    return Fraction(numerator, 1 << precision)


def tail_bound(maximum_k: int) -> Fraction:
    """Use monotone q0 and sum all remaining 2^(-3k) weights."""
    _integer(maximum_k, 0, 'maximum preliminary count')
    return Fraction(8, 7 * (1 << cylinder_depth(maximum_k + 1)))


def density_bounds(maximum_k: int = 256, minimum_k: int = 3) -> DensityInterval:
    lower = finite_density(maximum_k, minimum_k)
    return DensityInterval(
        'named_direct_connector_tail_density', lower, lower + tail_bound(maximum_k),
        {'maximum_preliminary_phases': maximum_k,
         'minimum_preliminary_phases': minimum_k,
         'fixed_bridge_word': '111110100',
         'scope': 'named subset; k>=3 is wholly new above the cycle-11 public selector'})


def uniform_subunion_density(minimum_k: int = 3) -> Fraction:
    """The q=k+2 subunion; already included in the broader named union."""
    _integer(minimum_k, 0, 'minimum preliminary count')
    return Fraction(32, 31 * (1 << (5 * minimum_k + 13)))


def long_group_prefix_cover(maximum_k: int) -> Fraction:
    """Every k>maximum_k word begins with P2^(maximum_k+1)."""
    _integer(maximum_k, 0, 'maximum preliminary count')
    return Fraction(1, 1 << (3 * (maximum_k + 1)))


def composition_count(s: int, m: int) -> int:
    """Lists of m runs at least two, with total run length s."""
    _integer(s, 0, 'total preliminary odd steps')
    _integer(m, 0, 'preliminary phase count')
    if m == 0:
        return int(s == 0)
    return 0 if s < 2 * m else comb(s - m - 1, m - 1)


@lru_cache(maxsize=32768, typed=True)
def phase_minimum_contracting_tail(s: int, m: int) -> int:
    """General preliminary lists; independent finite bound q<=2s+2."""
    if composition_count(s, m) == 0:
        raise ValueError('no preliminary phase list has these parameters')
    low, high = 0, 2 * s + 2
    while high - low > 1:
        q = (low + high) // 2
        if 3 ** (s + 6 + q) < 1 << (s + m + 9 + 2 * q):
            high = q
        else:
            low = q
    return high


def _phase_range(maximum_s: int, minimum_phases: int) -> None:
    _integer(maximum_s, 0, 'maximum total preliminary odd steps')
    _integer(minimum_phases, 0, 'minimum preliminary phase count')


def phase_finite_density(maximum_s: int, minimum_phases: int = 3) -> Fraction:
    _phase_range(maximum_s, minimum_phases)
    precision, numerator = 6 * maximum_s + 13, 0
    for s in range(maximum_s + 1):
        for m in range(minimum_phases, s // 2 + 1):
            count = composition_count(s, m)
            if count == 0:
                continue
            q = phase_minimum_contracting_tail(s, m)
            depth = s + m + 9 + 2 * q
            numerator += count << (precision - depth)
    return Fraction(numerator, 1 << precision)


def phase_prefix_moment(minimum_phases: int = 3) -> Fraction:
    _integer(minimum_phases, 0, 'minimum preliminary phase count')
    return Fraction(3, 512) * Fraction(2, 3) ** minimum_phases


def phase_tail_bound(maximum_s: int, minimum_phases: int = 3) -> Fraction:
    _phase_range(maximum_s, minimum_phases)
    q_lower = max(1, (maximum_s + 7) // 5 + 1)
    return (phase_prefix_moment(minimum_phases) * Fraction(3, 4) ** (maximum_s + 1)
            / (1 << (2 * q_lower)))


def phase_density_bounds(maximum_s: int = 256, minimum_phases: int = 3) -> DensityInterval:
    lower = phase_finite_density(maximum_s, minimum_phases)
    return DensityInterval(
        'named_arbitrary_phase_direct_connector_tail_density',
        lower, lower + phase_tail_bound(maximum_s, minimum_phases),
        {'maximum_preliminary_odd_steps': maximum_s,
         'minimum_preliminary_phases': minimum_phases,
         'fixed_bridge_word': '111110100',
         'scope': 'named subset; m>=3 is wholly new above the cycle-11 public selector'})
