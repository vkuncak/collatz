"""Exact reproducible connector certificates and finite negative controls."""
import json
from pathlib import Path

from collatz_ordinal.multi_burst.parser import select_adaptive as previous_select
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import check_transport
from .parser import recognize, select_certificate
from .program import Burst, bridge_family, make_family, materialize, replay_family


def main():
    classes, lifts = [], []
    for t in range(3):
        family = bridge_family((2,) * t, (2,) * (2 - t), 3, 4)
        classes.append(family.as_dict())
        for lift in (0, 1, 3):
            n = family.program.least + lift * (1 << family.program.depth)
            parsed = recognize(n)
            prior, current = previous_select(n), select_certificate(n)
            replay = replay_family(family, n)
            statuses = [resolve(n, level).selection.status for level in range(5)]
            if (prior.status != 'coverage_gap' or current.status != 'certified'
                    or statuses != ['coverage_gap'] * 4 + ['certified']
                    or not check_transport(current.transport).accepted):
                raise AssertionError('the strict fixed-class audit failed')
            lifts.append({'first_preliminary_count': t, 'lift': lift, 'input': n,
                          'uniform_certificate': materialize(family.program).as_dict(),
                          'uniform_endpoint': replay['endpoint'],
                          'parser': parsed.as_dict(), 'tier_statuses': statuses,
                          'previous_public': prior.status, 'new_public': current.status})
    uniform = []
    for t, s, h in ((0, 0, 3), (1, 1, 5), (2, 0, 5), (0, 2, 5), (3, 2, 8), (12, 0, 15)):
        family = bridge_family((2,) * t, (2,) * s, h, 2 * h)
        n = family.program.least
        replay = replay_family(family)
        tail_entry = replay['bursts'][-1]['tail_entry']
        partial = 1 + 3 ** h * ((tail_entry - 1) >> (2 * h))
        tier = t + s + 2
        states = [resolve(n, tier - 1).selection.status, resolve(n, tier).selection.status]
        if partial <= n or states != ['coverage_gap', 'certified']:
            raise AssertionError('the uniform family or exact tier audit failed')
        uniform.append({'t': t, 's': s, 'h': h, 'input': n,
                        'full_endpoint': replay['endpoint'], 'after_h_final_pairs': partial,
                        'minimum_frozen_tier': tier, 'neighboring_tier_statuses': states,
                        'parser': recognize(n).as_dict()})
    immediate, cap_controls = [], []
    for a in (3, 4, 5, 6):
        b = 3 ** a - 3
        n = (1 << a) * ((1 << (3 ** a)) + 1) // (3 ** (a + 1)) - 1
        parsed = recognize(n)
        row = {'a': a, 'input': n, 'bit_length': n.bit_length(),
               'actual_connector_length': b, 'first_tail_endpoint': 1 << b,
               'actual_full_connector_endpoint': 1, 'parser': parsed.as_dict(),
               'previous_public': previous_select(n).status,
               'new_public': select_certificate(n).status}
        (immediate if a < 5 else cap_controls).append(row)
    guard_family = make_family((Burst((3,), 1),), 1)
    endpoint_guard = {'program': guard_family.as_dict(),
                      'accepted_input': 7, 'accepted_endpoint': replay_family(guard_family)['endpoint'],
                      'same_seven_bit_word_other_lift': 135,
                      'coarse_lift_endpoint_after_seven_steps': 86,
                      'actual_parse_at_other_lift': recognize(135).as_dict()}
    resets = []
    for j in (2, 4, 6, 8, 10, 14, 22, 30):
        n = ((1 << (6 * j + 2)) - 13) // 9
        parsed = recognize(n)
        if parsed.connector is None or parsed.connector['length'] != (j & -j).bit_length() - 1:
            raise AssertionError('the previously blocked reset connector was not admitted')
        row = {'j': j, 'input': n, 'parser': parsed.as_dict(),
               'uniform_next_run_one_obstruction': j % 8 == 6}
        if j <= 10:
            row.update(previous_public=previous_select(n).status,
                       new_public=select_certificate(n).status)
        resets.append(row)
    preserved = []
    for n in (1, 159, 327, 1819, 116507, 303, 305147, 23379963,
              9709639, 878598139, 10444635, 46435143):
        old, new = previous_select(n), select_certificate(n)
        if old.status != new.status:
            raise AssertionError('previous public acceptance was not retained')
        preserved.append({'input': n, 'previous_status': old.status, 'new_status': new.status})
    result = {'scope': 'Proved guarded classes and exact finite implementation audits; no universal coverage claim.',
              'fixed_classes': classes, 'fixed_class_lift_audits': lifts,
              'uniform_family_audits': uniform, 'terminal_endpoint_guard_control': endpoint_guard,
              'immediate_connector_examples': immediate, 'connector_cap_negative_controls': cap_controls,
              'reset_audits': resets, 'preservation_audits': preserved,
              'strict_fixed_class_density_lower_bound': {'numerator': 3, 'denominator': 1 << 27},
              'reproduction': 'python -m collatz_ordinal.even_connector.experiments'}
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')
    print('New fixed cylinders:', [item['program']['least'] for item in classes])
    print('Exact fixed-class lift audits:', len(lifts))
    print('Uniform-family audits:', len(uniform))
    print('Endpoint precision control: seven steps require eight residue bits.')
    print('Cap controls:', [(item['actual_connector_length'], item['bit_length']) for item in cap_controls])
    print('Reset connectors admitted:', len(resets))
    print('Earlier public results preserved:', len(preserved))


if __name__ == '__main__':
    main()
