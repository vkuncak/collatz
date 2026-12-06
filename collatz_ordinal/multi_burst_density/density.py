"""Count guarded parameter cylinders, not sampled integer trajectories.

Each of R bursts has a nonempty phase list with runs>=2 and last run>=3.
Every nonfinal tail has one pair; the final tail has at least four pairs.
The exact affine cutoff is imposed. The named subclass has minimum burst
count R and frozen tier M, its total phase count. See DENSITY.md for the
count, cutoff-exception argument, and exact infinite-tail bounds.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb

from collatz_ordinal.terminal_ladders.density import DensityInterval


def _parameters(s: int, m: int, r: int) -> None:
    if (any(type(value) is not int for value in (s, m, r))
            or r < 1 or m < r or s < 2 * m + r):
        raise ValueError('require integers r>=1, m>=r, s>=2m+r')


@lru_cache(maxsize=65536, typed=True)
def minimum_contracting_tail(s: int, m: int, r: int) -> int:
    """Least q>=4 with3^(s+r-1+q)<2^(s+m+2r-2+2q)."""
    _parameters(s, m, r)
    low, high = 3, 2 * s
    while high - low > 1:
        middle = (low + high) // 2
        if 3 ** (s + r - 1 + middle) < (1 << (s + m + 2 * r - 2 + 2 * middle)):
            high = middle
        else:
            low = middle
    return high


def composition_count(s: int, m: int, r: int) -> int:
    if (any(type(value) is not int for value in (s, m, r))
            or r < 1 or m < 1 or s < 0):
        raise ValueError('require nonnegative integer s and positive m,r')
    if m < r or s < 2 * m + r:
        return 0
    return comb(m - 1, r - 1) * comb(s - m - r - 1, m - 1)


def _range(maximum_total_odd: int, minimum_bursts: int,
           maximum_bursts: int | None, minimum_phases: int) -> None:
    if type(maximum_total_odd) is not int or maximum_total_odd < 3:
        raise ValueError('maximum_total_odd must be an integer at least three')
    if type(minimum_bursts) is not int or minimum_bursts < 1:
        raise ValueError('minimum_bursts must be a positive integer')
    if (maximum_bursts is not None
            and (type(maximum_bursts) is not int or maximum_bursts < minimum_bursts)):
        raise ValueError('maximum_bursts must be absent or at least minimum_bursts')
    if type(minimum_phases) is not int or minimum_phases < 1:
        raise ValueError('minimum_phases must be a positive integer')


def finite_density(maximum_total_odd: int, minimum_bursts: int = 1,
                   maximum_bursts: int | None = 1,
                   minimum_phases: int = 1) -> Fraction:
    """Exact finite sum; an absent maximum_bursts includes every finite R."""
    _range(maximum_total_odd, minimum_bursts, maximum_bursts, minimum_phases)
    precision, numerator = 6 * maximum_total_odd, 0
    for s in range(3, maximum_total_odd + 1):
        last_r = s // 3
        if maximum_bursts is not None:
            last_r = min(last_r, maximum_bursts)
        for r in range(minimum_bursts, last_r + 1):
            for m in range(max(r, minimum_phases), (s - r) // 2 + 1):
                count = composition_count(s, m, r)
                q = minimum_contracting_tail(s, m, r)
                depth = s + m + 2 * r - 2 + 2 * q
                if depth > precision:
                    raise AssertionError('the proved common denominator bound failed')
                numerator += count << (precision - depth)
    return Fraction(numerator, 1 << precision)


def tail_bound(maximum_total_odd: int, minimum_bursts: int = 1,
               maximum_bursts: int | None = 1,
               minimum_phases: int = 1) -> Fraction:
    """Rigorous bound for all omitted s>S, including arbitrarily many R."""
    _range(maximum_total_odd, minimum_bursts, maximum_bursts, minimum_phases)
    # At z=4/3 the weighted phase-list generating function is4/3.
    # Including R-1 one-pair separators gives moment4/3^R.
    moment = Fraction(6, 3 ** minimum_bursts)
    if maximum_bursts is not None:
        moment -= Fraction(6, 3 ** (maximum_bursts + 1))
    q_lower = max(4, (maximum_total_odd + minimum_bursts + 6) // 5 + 1)
    return moment * Fraction(3, 4) ** (maximum_total_odd + 1) / (1 << (2 * q_lower))


def density_bounds(maximum_total_odd: int = 128, minimum_bursts: int = 1,
                   maximum_bursts: int | None = 1,
                   minimum_phases: int = 1) -> DensityInterval:
    lower = finite_density(maximum_total_odd, minimum_bursts, maximum_bursts, minimum_phases)
    error = tail_bound(maximum_total_odd, minimum_bursts, maximum_bursts, minimum_phases)
    return DensityInterval('expanding_prefix_burst_subclass_density', lower, lower + error,
                           {'maximum_total_odd': maximum_total_odd,
                            'minimum_bursts': minimum_bursts,
                            'maximum_bursts': maximum_bursts,
                            'minimum_phases': minimum_phases,
                            'scope': 'named subclass; not the entire public selector'})
