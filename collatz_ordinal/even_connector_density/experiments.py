import json
from pathlib import Path

from .density import composition_count, density_bounds, minimum_contracting_tail, one_double_zero_prefix_cover


def main():
    intervals = {}
    for label, minimum in (('all_named_connector_classes', 1), ('strict_gain_above_cycle10_adaptive', 3)):
        value = density_bounds(256, minimum).as_dict(70)
        intervals[label] = value
        print(label + ': [' + value['outward_rounded_decimal_lower'] + ', '
              + value['outward_rounded_decimal_upper'] + ']')
    controls = []
    for m in range(1, 5):
        for s in range(2 * m + 1, 2 * m + 4):
            q = minimum_contracting_tail(s, m)
            controls.append({'regular_phase_count': m, 'regular_phase_odd': s,
                             'groups': composition_count(s, m), 'canonical_final_pairs': q,
                             'canonical_depth': s + m + 9 + 2 * q})
    cover = one_double_zero_prefix_cover(256)
    result = {'scope': 'Exact densities of named connector subsets; lower bound for full public gain, not its asserted density.',
              'method': 'Exact parameter counts and proved infinite tails; no orbit sampling.',
              'intervals': intervals, 'coefficient_controls': controls,
              'depth256_uniform_prefix_cover': {'numerator': cover.numerator, 'denominator': cover.denominator},
              'reproduction': 'python -m collatz_ordinal.even_connector_density.experiments'}
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
