"""Reproduce exact density enclosures and the first canonical classes."""
import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import affine_word, make_certificate, check_certificate
from .density import (density_bounds, minimum_contracting_tail, uniform_subunion_density,
                      phase_density_bounds)


def main():
    rows = []
    for k in range(3, 16):
        q = minimum_contracting_tail(k)
        word = '110' * k + '111110100' + '10' * q
        value = affine_word(word)
        cutoff = max(2, value.offset // ((1 << value.steps) - 3 ** value.odd_steps) + 1)
        certificate = make_certificate(value.steps, value.residue, word, cutoff)
        assert check_certificate(certificate).accepted
        rows.append({'preliminary_phases': k, 'canonical_tail_pairs': q,
                     'depth': value.steps, 'residue': value.residue,
                     'lower_bound': cutoff, 'least': certificate.least})
    result = {
        'scope': 'Exact named-subset counting; no orbit sample or full-selector density claim.',
        'p2_only_new_subset_bounds': [density_bounds(end, 3).as_dict(80) for end in (16, 64, 256)],
        'p2_only_all_named_bounds': density_bounds(256, 0).as_dict(80),
        'general_new_subset_bounds': [phase_density_bounds(end, 3).as_dict(80) for end in (16, 64, 256)],
        'general_all_named_bounds': phase_density_bounds(256, 0).as_dict(80),
        'uniform_subunion_density': {
            'numerator': uniform_subunion_density().numerator,
            'denominator': uniform_subunion_density().denominator},
        'canonical_classes': rows,
        'caveat': 'The uniform subunion is contained in the broader named set and is not added.',
    }
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')
    final = result['general_new_subset_bounds'][-1]
    print('General strict new named density lower:', final['outward_rounded_decimal_lower'])
    print('General strict new named density upper:', final['outward_rounded_decimal_upper'])
    print('P2-only subdensity lower:', result['p2_only_new_subset_bounds'][-1]['outward_rounded_decimal_lower'])
    print('First new canonical residue:', rows[0]['residue'], 'modulo 2^' + str(rows[0]['depth']))


if __name__ == '__main__':
    main()
