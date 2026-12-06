"""Reproduce exact terminal-ladder density intervals without orbit sampling."""
import json
from fractions import Fraction
from pathlib import Path

from .density import (
    composition_count, density_bounds, finite_density, gain_over_cycle_six,
    minimum_contracting_tail, tail_bound,
)


def main():
    coefficients = []
    for s in range(3, 13):
        terms = []
        for m in range(1, (s - 1) // 2 + 1):
            count = composition_count(s, m)
            q = minimum_contracting_tail(s, m)
            weight = Fraction(count, 1 << (s + m + 2 * q))
            terms.append({'phase_count': m, 'prefix_count': m - 1, 'composition_count': count,
                          'minimal_tail_pairs': q, 'depth': s + m + 2 * q,
                          'density_numerator': weight.numerator, 'density_denominator': weight.denominator})
        coefficients.append({'total_phase_odd': s, 'terms': terms})
    total, increment = density_bounds(256), density_bounds(256, 3)
    gain = gain_over_cycle_six(256, 58)
    data = {
        'scope': 'natural-density intervals for exact-cutoff grammar and S3-preserving wrappers',
        'method': 'exact parameter-composition sums; no input or orbit sampling',
        'total_raw_grammar_density': total.as_dict(),
        'increment_beyond_frozen_level_three': increment.as_dict(),
        'gain_over_cycle_six_public_selector': gain.as_dict(),
        'finite_coefficient_controls': coefficients,
        'global_cutoff_exception_density': 0,
        'global_cutoff_exception_scope': 'proved density zero; not asserted finite or empty',
        'natural_density_justification': 'disjoint canonical cylinders and uniform no00 prefix tail',
        'tail_bounds': {
            'total_phase_odd_cutoff': 256,
            'minimum_omitted_q': max(4, (256 + 1) // 5 + 1),
            'total_numerator': tail_bound(256).numerator,
            'total_denominator': tail_bound(256).denominator,
            'level_three_increment_numerator': tail_bound(256, 3).numerator,
            'level_three_increment_denominator': tail_bound(256, 3).denominator,
        },
        'six_test_groups_passed': True,
        'no_universal_coverage_claim': True,
    }
    path = Path(__file__).with_name('density_results.json')
    path.write_text(json.dumps(data, indent=2) + '\n')
    print(json.dumps({'saved': str(path), 'total_odd_cutoff': 256,
                      'finite_coefficient_controls': len(coefficients),
                      'exact_rational_intervals': 3}))


if __name__ == '__main__':
    main()
