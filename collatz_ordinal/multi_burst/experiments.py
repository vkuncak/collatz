"""Reproduce finite checks for the fixed and adaptive burst selectors."""
import json
from fractions import Fraction
from pathlib import Path

from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.two_burst.parser import select_certificate as previous_select
from .parser import recognize, recognize_adaptive, select_adaptive, select_certificate
from .program import (
    Burst, delayed_terminal_family, expanding_delay_family, first_failure_conditions,
    make_family, replay_family,
)


def main():
    fixed = delayed_terminal_family(2, (2,), 3, 4)
    lifts = []
    for lift in (0, 1, 2, 7):
        n = fixed.program.least + lift * (1 << fixed.program.depth)
        lifts.append({'lift': lift, 'input': n,
                      'previous_C9_public_status': previous_select(n).status,
                      'new_fixed3_public_status': select_certificate(n).status,
                      'adaptive_public_status': select_adaptive(n).status,
                      'frozen_tier_statuses': [resolve(n, r).selection.status for r in range(5)],
                      'fixed3_recognition': recognize(n, 3).as_dict()})

    strictness = []
    for old_cap in (1, 2, 3, 4, 8, 12):
        t = max(0, 3 - old_cap)
        family = delayed_terminal_family(old_cap, (2,) * t, 3, old_cap + t + 2)
        n = family.program.least
        previous = recognize(n, old_cap)
        following = recognize(n, old_cap + 1)
        adaptive = recognize_adaptive(n)
        assert not previous.accepted and following.minimum_bursts == old_cap + 1
        assert adaptive.minimum_bursts == old_cap + 1
        strictness.append({'old_cap': old_cap, 'minimum_bursts': old_cap + 1,
                           'minimum_frozen_tier_by_theorem': old_cap + t + 1,
                           'program': family.program.as_dict(),
                           'old_cap_public_status': select_certificate(n, old_cap).status,
                           'next_cap_public_status': select_certificate(n, old_cap + 1).status,
                           'adaptive_cap': adaptive.max_bursts,
                           'adaptive_minimum_bursts': adaptive.minimum_bursts,
                           'adaptive_consumed_bits': adaptive.consumed_bits,
                           'all_proper_tails_fail': replay_family(family)['all_proper_tails_fail_original']})

    general = []
    for lists, q in ((((3,),), 4), (((3,), (2, 3), (2, 2, 3)), 6),
                     (((2, 5), (3, 4), (2, 2, 3)), 12),
                     (((4,), (2, 3), (3,), (3, 4)), 15)):
        family = expanding_delay_family(lists, q)
        n, R, M = family.program.least, len(lists), sum(map(len, lists))
        general.append({'phase_lists': [list(x) for x in lists], 'final_pairs': q,
                        'input': n, 'minimum_bursts': R, 'minimum_frozen_tier': M,
                        'bit_length': n.bit_length(), 'tier_bound_left_M_plus_R': M + R,
                        'tier_bound_right_2B_minus_3': 2 * n.bit_length() - 3,
                        'first_failure_conditions': list(first_failure_conditions(family)),
                        'recognition': recognize_adaptive(n).as_dict()})

    uniform = []
    for t, count in ((0, 1), (1, 3), (0, 4), (2, 5), (1, 10), (0, 20)):
        h = max(3, t + 2 * (count - 1))
        if count == 1:
            bursts = (Burst((2,) * t + (h,), 2 * h),)
        else:
            bursts = ((Burst((2,) * t + (3,), 1),)
                      + (Burst((3,), 1),) * (count - 2)
                      + (Burst((h,), 2 * h),))
        family = make_family(bursts)
        n = family.program.least
        adaptive = recognize_adaptive(n)
        uniform.append({'t': t, 'R': count, 'h': h, 'input': n,
                        'program_steps': family.program.steps, 'program_nodes': len(family.program.nodes),
                        'input_bit_length': n.bit_length(), 'adaptive_cap': adaptive.max_bursts,
                        'recognized_minimum_bursts': adaptive.minimum_bursts,
                        'recognized_steps': adaptive.consumed_bits,
                        'endpoint': adaptive.endpoint})

    complement = []
    for j in (2, 4, 6, 10, 30):
        n = ((1 << (6 * j + 2)) - 13) // 9
        complement.append({'j': j, 'input': n,
                           'fixed_cap_statuses': {str(R): recognize(n, R).status for R in (1, 2, 3, 10, 100)},
                           'adaptive_raw': recognize_adaptive(n).as_dict()})

    preservation = []
    for n in (1, 159, 327, 1819, 116507, 303, 305147, 23379963, 9709639, 878598139):
        preservation.append({'input': n, 'previous_C9_public': previous_select(n).status,
                             'new_fixed3_public': select_certificate(n).status,
                             'adaptive_public': select_adaptive(n).status})

    density = Fraction(1, 1 << fixed.program.depth)
    result = {
        'scope': 'Partial fixed-R and adaptive selectors; no universal Collatz coverage claim.',
        'generic_successful_word_bound': 'K < 18*(4**R-3**R)*bit_length(n)/3**R',
        'adaptive_cap': 'max(3,bit_length(n))',
        'adaptive_scope': 'Contains every expanding-delay named class; full fixed-R union inclusion unproved.',
        'new_default3_entire_cylinder': {'program': fixed.program.as_dict(),
                                       'least_endpoint': replay_family(fixed)['endpoint'],
                                       'minimum_bursts': 3, 'minimum_frozen_tier': 4,
                                       'density_lower_bound': {'numerator': density.numerator,
                                                               'denominator': density.denominator},
                                       'sample_lifts': lifts},
        'all_fixed_caps_strictness_samples': strictness,
        'general_named_subclass_samples': general,
        'uniform_unbounded_burst_samples': uniform,
        'persistent_raw_complement_samples': complement,
        'preserved_C9_public_samples': preservation,
    }
    destination = Path(__file__).with_name('results.json')
    destination.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'output': str(destination), 'fixed_cylinder_lifts': len(lifts),
                      'strict_cap_samples': len(strictness), 'general_named_samples': len(general),
                      'uniform_family_samples': len(uniform), 'reset_samples': len(complement),
                      'preserved_prior_samples': len(preservation)}, indent=2))


if __name__ == '__main__':
    main()
