"""Exact finite sums and rigorous tails for the sharpened grammar density.

No integer inputs or Collatz trajectories are searched. Ordered compositions
count parameter lists directly; each retained cylinder contributes its
exact reciprocal power-of-two density. Natural-density existence is proved
separately by the no-00 finite-prefix bound in REPORT.md.
"""
from dataclasses import dataclass
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from math import comb


def admitted_count(total_odd: int, phases: int, h: int) -> int:
    if any(type(v) is not int for v in (total_odd, phases, h)):
        raise ValueError('integer parameters are required')
    if h < 3 or phases < 0 or total_odd < 0:
        raise ValueError('h>=3 and nonnegative composition parameters are required')
    if phases == 0:
        return int(total_odd == 0)
    if total_odd < 2 * phases:
        return 0
    if 3 ** (total_odd + 3 * h) >= (1 << (total_odd + phases + 5 * h)):
        return 0
    return comb(total_odd - phases - 1, phases - 1)


def fixed_h_density(h: int, minimum_prefix_count: int = 0) -> Fraction:
    if type(h) is not int or h < 3 or type(minimum_prefix_count) is not int or minimum_prefix_count < 0:
        raise ValueError('h>=3 and a nonnegative minimum prefix count are required')
    # Every admitted length L satisfies L<6h, so all represented word
    # lengths are at most 11h. This is a single exact dyadic denominator.
    precision = 11 * h
    numerator = (1 << (precision - (5 * h + 1))) if minimum_prefix_count == 0 else 0
    for t in range(max(1, minimum_prefix_count), 2 * h):
        for total in range(2 * t, 6 * h - t):
            count = admitted_count(total, t, h)
            if count:
                depth = total + t + 5 * h + 1
                numerator += count << (precision - depth)
    return Fraction(numerator, 1 << precision)


def finite_band_density(minimum_h: int, maximum_h: int,
                        minimum_prefix_count: int = 0) -> Fraction:
    if (type(minimum_h) is not int or type(maximum_h) is not int
            or minimum_h < 3 or maximum_h < minimum_h):
        raise ValueError('require integers 3<=minimum_h<=maximum_h')
    if type(minimum_prefix_count) is not int or minimum_prefix_count < 0:
        raise ValueError('minimum prefix count must be nonnegative')
    return sum((fixed_h_density(h, minimum_prefix_count)
                for h in range(minimum_h, maximum_h + 1)), Fraction())


@dataclass(frozen=True)
class DensityBounds:
    maximum_h: int
    minimum_prefix_count: int
    lower: Fraction
    upper: Fraction
    tail_bound: Fraction

    def as_dict(self, digits: int = 50):
        if type(digits) is not int or digits < 2:
            raise ValueError('at least two significant decimal digits are required')

        def rational(value):
            return {'numerator': value.numerator, 'denominator': value.denominator}

        with localcontext() as context:
            context.prec = digits
            context.rounding = ROUND_FLOOR
            lower_decimal = str(Decimal(self.lower.numerator) / Decimal(self.lower.denominator))
            context.rounding = ROUND_CEILING
            upper_decimal = str(Decimal(self.upper.numerator) / Decimal(self.upper.denominator))
        return {'maximum_h': self.maximum_h, 'minimum_prefix_count': self.minimum_prefix_count,
                'lower': rational(self.lower), 'upper': rational(self.upper),
                'tail_bound': rational(self.tail_bound),
                'outward_rounded_decimal_lower': lower_decimal,
                'outward_rounded_decimal_upper': upper_decimal}


def density_bounds(maximum_h: int = 32, minimum_prefix_count: int = 0) -> DensityBounds:
    if type(maximum_h) is not int or maximum_h < 3:
        raise ValueError('maximum h must be an integer at least three')
    if type(minimum_prefix_count) is not int or minimum_prefix_count < 0:
        raise ValueError('minimum prefix count must be nonnegative')
    lower = finite_band_density(3, maximum_h, minimum_prefix_count)
    # Sum all omitted h>H, and all phase lists with t>=minimum_prefix_count,
    # without imposing the contraction budget. The prefix weight is
    # Σ_{t>=r}(1/4)^t=(4/3)*4^{-r}.
    tail = Fraction(128, 93 * (1 << (5 * maximum_h + 6 + 2 * minimum_prefix_count)))
    return DensityBounds(maximum_h, minimum_prefix_count, lower, lower + tail, tail)
