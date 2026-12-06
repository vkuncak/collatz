"""Reproduce bounded Cycle-9 observations; the report supplies the proofs."""
import json
from fractions import Fraction
from pathlib import Path

from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.terminal_ladders.parser import select_certificate as previous_select
from .parser import recognize, select_certificate
from .program import (
    Burst, delayed_terminal_family, first_failure_condition, make_family,
    replay_family,
)


def fraction_record(value):
    return {'numerator': value.numerator, 'denominator': value.denominator,
            'decimal_approximation': float(value)}


def main():
    fixed = delayed_terminal_family((2, 2), 3, 4)
    lifted = []
    for lift in (0, 1, 2, 7):
        n = fixed.program.least + lift * (1 << fixed.program.depth)
        parsed = recognize(n)
        lifted.append({'lift': lift, 'input': n,
                       'previous_public_status': previous_select(n).status,
                       'new_public_status': select_certificate(n).status,
                       'frozen_tier_statuses': [resolve(n, r).selection.status for r in range(5)],
                       'recognition': parsed.as_dict()})

    uniform = []
    for t, h in ((0, 3), (1, 3), (2, 5), (3, 3), (3, 8), (12, 12)):
        family = make_family((Burst((2,) * t + (h,), 1), Burst((2,), 2 * h)))
        replay = replay_family(family)
        n = family.program.least
        entry = replay['bursts'][1]['tail_entry']
        after_h = 1 + 3 ** h * ((entry - 1) >> (2 * h))
        uniform.append({'t': t, 'h': h, 'minimum_frozen_tier_by_theorem': t + 1,
                        'input': n, 'program_steps': family.program.steps,
                        'program_nodes': len(family.program.nodes),
                        'program_endpoint': replay['endpoint'],
                        'first_tail_endpoint': replay['bursts'][0]['endpoint'],
                        'after_h_final_pairs': after_h,
                        'after_h_final_pairs_above_original': after_h > n,
                        'recognition': recognize(n).as_dict()})

    resets = []
    for j in (2, 4, 6, 10, 30):
        n = ((1 << (6 * j + 2)) - 13) // 9
        resets.append({'j': j, 'recognition': recognize(n).as_dict()})

    retained = []
    for n in (1, 159, 327, 1819, 116507, 303, 305147, 23379963):
        before, after = previous_select(n), select_certificate(n)
        assert before.status == after.status
        retained.append({'input': n, 'previous_status': before.status,
                         'new_status': after.status, 'new_source': after.source})

    scan = {'first': 2, 'last': 5000, 'raw_accepted': 0,
            'genuine_two_burst_accepted': 0, 'new_vs_previous_public': 0}
    for n in range(scan['first'], scan['last'] + 1):
        parsed = recognize(n)
        if parsed.accepted:
            scan['raw_accepted'] += 1
            scan['genuine_two_burst_accepted'] += len(parsed.bursts) == 2
            scan['new_vs_previous_public'] += previous_select(n).status != 'certified'

    negative = make_family((Burst((2,), 1), Burst((2,), 2)))
    fixed_density = Fraction(1, 1 << fixed.program.depth)
    uniform_density = Fraction(1, 31 * 255 * (1 << 17))
    result = {
        'scope': 'Exact guarded partial selector; no universal Collatz coverage claim.',
        'successful_word_bounds': {'one_burst': 'K < 6*bit_length(n)',
                                  'two_bursts': 'K < 14*bit_length(n)'},
        'new_entire_cylinder': {'program': fixed.program.as_dict(),
                                'first_failure_condition': first_failure_condition(fixed),
                                'minimum_frozen_tier': 4,
                                'least_endpoint': replay_family(fixed)['endpoint'],
                                'density': fraction_record(fixed_density),
                                'sample_lifts': lifted},
        'uniform_V_family_samples': uniform,
        'proven_disjoint_gain_subunion': {
            'fixed_cylinder_density': fraction_record(fixed_density),
            'V_t_ge_3_h_ge_t_density': fraction_record(uniform_density),
            'total_density_lower_bound': fraction_record(fixed_density + uniform_density),
            'scope': 'Lower bound for new public coverage; not its entire density.'},
        'first_failure_negative_control': {
            'class': negative.as_dict(),
            'additional_first_failure_condition': first_failure_condition(negative),
            'least_replay': replay_family(negative),
            'least_recognition': recognize(negative.program.least).as_dict()},
        'infinite_raw_complement_samples': resets,
        'other_raw_gaps': [recognize(n).as_dict() for n in (703, 927)],
        'preserved_prior_successes': retained,
        'fixed_finite_scan_negative_control': scan,
    }
    destination = Path(__file__).with_name('results.json')
    destination.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'output': str(destination), 'fixed_cylinder_lifts': len(lifted),
                      'uniform_family_samples': len(uniform), 'reset_samples': len(resets),
                      'preserved_prior_samples': len(retained), 'finite_scan': scan}, indent=2))


if __name__ == '__main__':
    main()
