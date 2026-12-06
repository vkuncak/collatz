"""Exact sharpened witnesses and rigorously bounded natural densities."""
import json
from decimal import Decimal, localcontext
from pathlib import Path

from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.sharpened_families.families import (
    bank_exclusion_audit, least_representative_above_tier, phase_ladder_family,
    reset_obstruction,
)
from .density import density_bounds, finite_band_density, fixed_h_density
from .parser import recognize, select_certificate


def main():
    records = []
    for phases, h in (((), 3), ((2,), 3), ((2, 2), 3), ((2,) * 3, 3), ((2,) * 4, 3),
                      ((3,), 4), ((2, 2), 5), ((2, 5), 9), ((3, 2, 4), 11)):
        family = phase_ladder_family(phases, h)
        certificate = family.transport.certificate
        n = certificate.least
        parsed = recognize(n)
        assert parsed.accepted
        before = resolve(n, len(phases))
        after = resolve(n, len(phases) + 1)
        assert before.selection.status == 'coverage_gap' and after.selection.status == 'certified'
        records.append({**parsed.as_dict(), 'word': certificate.word, 'depth': certificate.depth,
                        'residue': certificate.residue,
                        'full_word_endpoint': (3 ** certificate.odd_steps * n + certificate.offset)
                                              // (1 << certificate.steps),
                        'original_tier_before_status': before.selection.status,
                        'original_tier_after_status': after.selection.status,
                        'program_node_count': len(parsed.program.nodes)})

    gain = finite_band_density(3, 58, 3)
    with localcontext() as context:
        context.prec = 70
        gain_decimal = str(Decimal(gain.numerator) / Decimal(gain.denominator))
    minimum = least_representative_above_tier(3)
    selection = select_certificate(minimum['least_input'])
    assert selection.status == 'certified'
    minimum['public_selector_status'] = selection.status
    minimum['full_word_endpoint'] = (3 ** selection.certificate.odd_steps * minimum['least_input']
                                     + selection.certificate.offset) // (1 << selection.certificate.steps)
    h3, h3new = fixed_h_density(3), fixed_h_density(3, 3)
    data = {
        'scope': 'partial adaptive grammar with exact frozen-hierarchy tiers and natural-density proofs',
        'finite_bank_audit': bank_exclusion_audit(),
        'families': records,
        'least_new_input_beyond_level_three': minimum,
        'total_raw_grammar_natural_density': density_bounds(32).as_dict(),
        'increment_beyond_level_three_natural_density': density_bounds(32, 3).as_dict(),
        'exact_gain_over_cycle_five_public_selector': {
            'parameter_band': '3<=h<=58 and t>=3, with the exact amplitude budget',
            'numerator': gain.numerator, 'denominator': gain.denominator,
            'rounded_decimal_70_significant_digits': gain_decimal,
        },
        'h_three_density_controls': {
            'total': {'numerator': h3.numerator, 'denominator': h3.denominator},
            'beyond_level_three': {'numerator': h3new.numerator, 'denominator': h3new.denominator},
            'admitted_phase_lists': [[], [2], [2, 2], [2, 2, 2], [2, 2, 2, 2]],
        },
        'reset_family_still_outside_raw_grammar': [
            {**reset_obstruction(j), 'parser_status': recognize(reset_obstruction(j)['start']).status}
            for j in (1, 2, 3, 10, 30)
        ],
        'no_universal_coverage_claim': True,
    }
    path = Path(__file__).with_name('results.json')
    path.write_text(json.dumps(data, indent=2) + '\n')
    print(json.dumps({'saved': str(path), 'family_tier_checks': len(records),
                      'least_new_input': minimum['least_input'],
                      'density_h_cutoff': 32, 'exact_gain_h_band': [3, 58]}))


if __name__ == '__main__':
    main()
