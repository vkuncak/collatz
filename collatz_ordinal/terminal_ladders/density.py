"""Natural density of all exact-cutoff terminal-ladder families.

For each fixed phase-list/final-run group, all admissible tail cylinders
are nested in the first contracting one. Its cutoff removes finitely many
points. The infinite union of these finite exceptions has density zero,
as proved by a uniform no-00 prefix estimate in DENSITY.md.

This module counts parameter compositions, not integer orbits. All returned
bounds are exact rational numbers; displayed decimals are rounded outwards.
"""
from dataclasses import dataclass
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from functools import lru_cache
from math import comb


@lru_cache(maxsize=8192, typed=True)
def minimum_contracting_tail(total_phase_odd: int, phase_count: int) -> int:
    """Least q>=4 with 3^(s+q)<2^(s+m+2q), using q<=2s.

    There are m>=1 expanding phases, the first m-1 with runs>=2 and
    the terminal one with run>=3; hence s>=2m+1. The comparison is
    monotone in q, and q=2s always contracts. No orbit is consulted.
    """
    s, m = total_phase_odd, phase_count
    if type(s) is not int or type(m) is not int or m < 1 or s < 2 * m + 1:
        raise ValueError('require integer m>=1 and s>=2m+1')
    low, high = 3, 2 * s
    while high - low > 1:
        middle = (low + high) // 2
        if 3 ** (s + middle) < (1 << (s + m + 2 * middle)):
            high = middle
        else:
            low = middle
    return high


def composition_count(total_phase_odd: int, phase_count: int) -> int:
    s, m = total_phase_odd, phase_count
    if type(s) is not int or type(m) is not int or m < 1 or s < 0:
        raise ValueError('nonnegative integer s and positive integer m are required')
    if s < 2 * m + 1:
        return 0
    return comb(s - m - 2, m - 1)


def finite_density(maximum_total_odd: int,
                   minimum_prefix_count: int = 0) -> Fraction:
    if type(maximum_total_odd) is not int or maximum_total_odd < 3:
        raise ValueError('maximum total odd count must be an integer at least three')
    if type(minimum_prefix_count) is not int or minimum_prefix_count < 0:
        raise ValueError('minimum prefix count must be nonnegative')
    # q0<=2s and m<=(s-1)/2 give cylinder depth<6s. A common dyadic
    # denominator avoids rounding throughout the complete finite sum.
    precision = 6 * maximum_total_odd
    numerator = 0
    for s in range(3, maximum_total_odd + 1):
        for m in range(minimum_prefix_count + 1, (s - 1) // 2 + 1):
            count = composition_count(s, m)
            q = minimum_contracting_tail(s, m)
            depth = s + m + 2 * q
            numerator += count << (precision - depth)
    return Fraction(numerator, 1 << precision)


def tail_bound(maximum_total_odd: int,
               minimum_prefix_count: int = 0) -> Fraction:
    """Uniform infinite-tail bound from a generating-function moment.

    For every omitted s>S, q0>s/5, so q0>=max(4,floor((S+1)/5)+1).
    Evaluating the phase-list weight generating function at4/3 bounds
    the remaining prefix weights by (2/3)^r*(3/4)^S.
    """
    if type(maximum_total_odd) is not int or maximum_total_odd < 3:
        raise ValueError('maximum total odd count must be an integer at least three')
    if type(minimum_prefix_count) is not int or minimum_prefix_count < 0:
        raise ValueError('minimum prefix count must be nonnegative')
    q_lower = max(4, (maximum_total_odd + 1) // 5 + 1)
    return (Fraction(2, 3) ** minimum_prefix_count
            * Fraction(3, 4) ** maximum_total_odd / (1 << (2 * q_lower)))


@dataclass(frozen=True)
class DensityInterval:
    label: str
    lower: Fraction
    upper: Fraction
    parameters: dict

    @property
    def width(self):
        return self.upper - self.lower

    def as_dict(self, digits: int = 60):
        if type(digits) is not int or digits < 2:
            raise ValueError('at least two significant digits are required')

        def rational(value):
            return {'numerator': value.numerator, 'denominator': value.denominator}

        with localcontext() as context:
            context.prec = digits
            context.rounding = ROUND_FLOOR
            lo = str(Decimal(self.lower.numerator) / Decimal(self.lower.denominator))
            context.rounding = ROUND_CEILING
            hi = str(Decimal(self.upper.numerator) / Decimal(self.upper.denominator))
        return {'label': self.label, 'parameters': self.parameters,
                'lower': rational(self.lower), 'upper': rational(self.upper),
                'width': rational(self.width),
                'outward_rounded_decimal_lower': lo,
                'outward_rounded_decimal_upper': hi}


def density_bounds(maximum_total_odd: int = 128,
                   minimum_prefix_count: int = 0) -> DensityInterval:
    lower = finite_density(maximum_total_odd, minimum_prefix_count)
    tail = tail_bound(maximum_total_odd, minimum_prefix_count)
    return DensityInterval('terminal_ladder_natural_density', lower, lower + tail,
                           {'maximum_total_odd': maximum_total_odd,
                            'minimum_prefix_count': minimum_prefix_count,
                            'omitted_tail_q_lower_bound': max(4, (maximum_total_odd + 1) // 5 + 1)})


def gain_over_cycle_six(maximum_total_odd: int = 128,
                       previous_maximum_h: int = 58) -> DensityInterval:
    """Density gain of the S3-preserving public wrappers, not raw-set gain.

    Every cycle-six class is admitted here with q=2h. New acceptance beyond
    S3 is exactly the accepted part with at least three preliminary phases.
    Both increment sets have density, so their difference has the difference
    of their densities; no density of S3 itself is assumed.
    """
    from collatz_ordinal.sharpened_dependencies.density import density_bounds as prior_bounds
    current = density_bounds(maximum_total_odd, 3)
    previous = prior_bounds(previous_maximum_h, 3)
    return DensityInterval('gain_over_cycle_six_public_selector',
                           current.lower - previous.upper,
                           current.upper - previous.lower,
                           {'maximum_total_odd': maximum_total_odd,
                            'previous_maximum_h': previous_maximum_h,
                            'minimum_prefix_count': 3})
