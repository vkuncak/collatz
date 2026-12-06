"""Reproduce exact rational density enclosures; no orbit sampling."""
import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import affine_word, make_certificate, check_certificate
from .density import composition_count, density_bounds, minimum_contracting_tail


def main():
    settings = (
        ('two_burst_named_new_subset', 2, 2, 4),
        ('three_burst_named_new_subset', 3, 3, 4),
        ('adaptive_named_gain_above_fixed_three', 4, None, 4),
    )
    intervals = {}
    for label, first, last, phases in settings:
        interval = density_bounds(256, first, last, phases)
        intervals[label] = interval.as_dict(70)
        print(label + ': [' + intervals[label]['outward_rounded_decimal_lower']
              + ', ' + intervals[label]['outward_rounded_decimal_upper'] + ']')
    coefficients = []
    for r in (2, 3, 4):
        for m in range(max(4, r), max(4, r) + 2):
            for s in range(2 * m + r, 2 * m + r + 3):
                q = minimum_contracting_tail(s, m, r)
                coefficients.append({'bursts': r, 'phase_count': m, 'phase_odd_steps': s,
                                     'groups': composition_count(s, m, r), 'canonical_final_pairs': q,
                                     'canonical_depth': s + m + 2 * r - 2 + 2 * q})
    cylinders = []
    for lists in (((2, 3), (3,), (3,)), ((3,), (2, 3), (3,)), ((3,), (3,), (2, 3))):
        word = ''.join(''.join('1' * a + '0' for a in phases)
                       + '10' * (4 if index == 2 else 1)
                       for index, phases in enumerate(lists))
        affine = affine_word(word)
        delta = (1 << affine.steps) - 3 ** affine.odd_steps
        certificate = make_certificate(affine.steps, affine.residue, word,
                                       max(2, affine.offset // delta + 1))
        if not check_certificate(certificate).accepted:
            raise AssertionError('independent flat control failed')
        cylinders.append({'phase_lists': [list(phases) for phases in lists],
                          'certificate': certificate.as_dict(),
                          'least_endpoint': (3 ** affine.odd_steps * certificate.least + affine.offset)
                                            // (1 << affine.steps)})
    result = {
        'scope': 'Natural densities of proved named subclasses; lower bounds for public gains, not densities of entire selectors.',
        'maximum_total_phase_odd': 256,
        'method': 'Exact composition sums with rigorously bounded infinite tails; no input or trajectory sampling.',
        'intervals': intervals, 'coefficient_controls': coefficients,
        'three_minimal_coefficient_cylinders': cylinders,
        'reproduction': 'python -m collatz_ordinal.multi_burst_density.experiments',
    }
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
