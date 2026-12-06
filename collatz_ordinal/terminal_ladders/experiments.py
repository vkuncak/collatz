"""Exact examples for the generalized terminal grammar; no orbit search."""
import json
from pathlib import Path

from collatz_ordinal.adaptive_dependencies.program import materialize
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.sharpened_dependencies.parser import recognize as previous_recognize
from collatz_ordinal.sharpened_dependencies.parser import select_certificate as previous_select
from .parser import recognize, select_certificate
from .program import make_family


def main():
    parameters = [
        ((), 3, 4), ((), 4, 4), ((), 5, 6), ((2,), 3, 4),
        ((2,), 5, 6), ((2, 2, 2), 4, 5), ((2, 2, 2), 3, 4),
        ((2, 2, 2, 2), 3, 4), ((3,), 3, 4), ((2, 3, 2), 5, 8),
        ((2,) * 10, 3, 8), ((3,) * 5, 8, 19),
    ]
    records = []
    for phases, h, q in parameters:
        family = make_family(phases, h, q)
        n = family.program.least
        recognized = recognize(n)
        success = resolve(n, family.successful_level)
        failure = resolve(n, family.successful_level - 1)
        assert recognized.accepted and success.level == family.successful_level
        assert failure.selection.status == 'coverage_gap'
        flat = materialize(recognized.family.program)
        endpoint = (3 ** flat.odd_steps * n + flat.offset) // (1 << flat.steps)
        assert endpoint == recognized.endpoint < n
        records.append({
            'input_family': family.as_dict(),
            'recognition': recognized.as_dict(include_program=True),
            'input_bit_length': n.bit_length(),
            'full_recognized_word': flat.word,
            'word_length_bound': 6 * n.bit_length(),
            'previous_raw_status': previous_recognize(n).status,
            'previous_public_status': previous_select(n).status,
            'previous_frozen_tier_status': failure.selection.status,
            'minimum_frozen_tier': success.level,
            'hierarchy_used_steps': success.certificate.steps,
            'hierarchy_endpoint': success.witness.endpoint if success.witness else None,
        })
    resets = []
    for j in (1, 2, 3, 4, 10, 21, 43, 100, 1000):
        n = ((1 << (6 * j + 2)) - 13) // 9
        h = 6 * j - 1
        u = (3 ** h - 1) // 2
        valuation = ((u - 1) & -(u - 1)).bit_length() - 1
        q = valuation // 2
        z = 1 + 3 ** q * ((u - 1) >> (2 * q))
        assert q <= 2 * j and z > n and not recognize(n).accepted
        record = {'j': j, 'start_bits': n.bit_length(), 'terminal_odd_run': h,
                  'available_pairs': q, 'tail_entry_bits': u.bit_length(),
                  'endpoint_bits': z.bit_length(), 'endpoint_above_original': True,
                  'raw_grammar_status': 'coverage_gap'}
        if j <= 43:
            record.update({'start': n, 'tail_entry': u, 'endpoint': z})
        resets.append(record)
    preservation = []
    for n in (1, 2, 27, 159, 327, 1819, 116507, 23379963, 703):
        old, new = previous_select(n), select_certificate(n)
        if old.status in ('certified', 'terminal'):
            assert new.status == old.status
        preservation.append({'input': n, 'old_public': old.status, 'new_public': new.status})
    output = {
        'scope': 'Exact finite witnesses for a parameter-uniform terminal-ladder theorem; no universal coverage claim.',
        'bound_control': {'three_to_twelve': 3 ** 12, 'two_to_nineteen': 1 << 19,
                          'pre_tail_bound': 'ell < 5*bit_length(n)',
                          'full_word_bound': 'k < 6*bit_length(n)',
                          'successful_tier_bound': 't+1 < 2*bit_length(n)'},
        'family_examples': records,
        'fresh_reset_obstruction': resets,
        'public_selector_preservation': preservation,
        'minimum_input_proofs': '../terminal_ladder_arithmetic/RESULTS.md',
        'natural_density_proof': 'DENSITY.md',
    }
    target = Path(__file__).with_name('results.json')
    target.write_text(json.dumps(output, indent=2) + '\n')
    print(f'{len(records)} exact family and minimum-tier replays, {len(resets)} reset controls, and {len(preservation)} public-selector controls passed.')


if __name__ == '__main__':
    main()
