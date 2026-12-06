"""Exact named classes, preserved results, and explicit residual languages."""
import json
from pathlib import Path

from collatz_ordinal.arithmetic.certificates import check_certificate
from collatz_ordinal.even_connector.parser import recognize as previous_raw
from collatz_ordinal.even_connector.parser import select_certificate as previous_select
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.transport.transport import check_transport
from .parser import recognize, select_certificate, v2
from .program import (
    Burst, TailStage, check_family, check_program, contains, direct_tail_family,
    family_nodes, make_family, make_program_certificate, materialize,
    replay_family, required_lower_bounds,
)


def main():
    fixed = direct_tail_family((2, 2, 2), 3)
    fixed_lifts = []
    for lift in (0, 1, 3):
        n = fixed.program.least + lift * (1 << fixed.program.depth)
        parsed, new = recognize(n), select_certificate(n)
        prior = previous_select(n)
        statuses = [resolve(n, tier).selection.status for tier in range(5)]
        if (not parsed.accepted or prior.status != 'coverage_gap'
                or statuses != ['coverage_gap'] * 4 + ['certified']
                or not check_transport(new.transport).accepted):
            raise AssertionError('the strict fixed-class audit failed')
        fixed_lifts.append({'lift': lift, 'input': n,
                            'uniform_endpoint': replay_family(fixed, n)['endpoint'],
                            'previous_public': prior.status, 'new_public': new.status,
                            'tier_statuses': statuses, 'parser': parsed.as_dict()})
    arbitrary = []
    for preliminary, q in (((3, 2, 2), 4), ((2, 3, 2), 4), ((2, 2, 3), 4)):
        family = direct_tail_family(preliminary, q)
        n, tier = family.program.least, len(preliminary) + 1
        statuses = [resolve(n, tier - 1).selection.status,
                    resolve(n, tier).selection.status]
        if statuses != ['coverage_gap', 'certified'] or not recognize(n).accepted:
            raise AssertionError('the arbitrary-phase named tier audit failed')
        arbitrary.append({'preliminary_phases': preliminary, 'q': q,
                          'uniform_certificate': materialize(family.program).as_dict(),
                          'minimum_frozen_tier': tier, 'neighboring_tier_statuses': statuses,
                          'previous_public': previous_select(n).status,
                          'parser': recognize(n).as_dict()})
    uniform = []
    for t in (3, 4, 6, 9, 12):
        family = direct_tail_family((2,) * t, t + 2)
        n = family.program.least
        replay = replay_family(family)
        r = t // 3
        entry = replay['stages'][1]['tail_entry']
        partial = 1 + 3 ** r * ((entry - 1) >> (2 * r))
        statuses = [resolve(n, t).selection.status, resolve(n, t + 1).selection.status]
        if partial <= n or statuses != ['coverage_gap', 'certified']:
            raise AssertionError('the uniform work or exact-tier audit failed')
        uniform.append({'t': t, 'q': t + 2, 'input': n,
                        'uniform_endpoint': replay['endpoint'],
                        'partial_tail_pairs': r, 'partial_tail_endpoint': partial,
                        'minimum_frozen_tier': t + 1,
                        'neighboring_tier_statuses': statuses,
                        'parser': recognize(n).as_dict()})
    stopped_n, first, b, second = 13256071, Burst((3,), 1), 24, TailStage((), 1000)
    stopped_family = make_family(first, b, second)
    nodes, root = family_nodes(first, b, second)
    coarse = make_program_certificate(nodes, root, 1 << (b - 1))
    if (contains(stopped_family, stopped_n) or not check_program(coarse).accepted
            or not check_certificate(materialize(coarse)).accepted
            or recognize(stopped_n).endpoint != 1):
        raise AssertionError('the stopped-entry guard negative control failed')
    stopped = {'input': stopped_n, 'input_bit_length': stopped_n.bit_length(),
               'formal_long_word_steps': stopped_family.program.steps,
               'original_step_budget': 39 * stopped_n.bit_length(),
               'lower_bounds': required_lower_bounds(first, b, second),
               'excluded_from_long_stopped_family': not contains(stopped_family, stopped_n),
               'coarse_unrestricted_affine_certificate_accepted': check_program(coarse).accepted,
               'eligible_long_class_least_bit_length': stopped_family.program.least.bit_length(),
               'actual_parser': recognize(stopped_n).as_dict(include_program=True)}
    resets = []
    for j in (2, 4, 6, 8, 10, 14, 22, 30):
        n = ((1 << (6 * j + 2)) - 13) // 9
        parsed = recognize(n)
        row = {'j': j, 'input': n, 'previous_raw_reason': previous_raw(n).reason,
               'parser': parsed.as_dict(),
               'previous_public': previous_select(n).status,
               'new_public': select_certificate(n).status}
        if len(parsed.tail_records) == 2:
            endpoint = parsed.tail_records[1]['endpoint']
            if endpoint % 2 == 0:
                next_b = v2(endpoint)
                row['diagnostic_next_connector'] = {
                    'length': next_b, 'endpoint': endpoint >> next_b,
                    'below_original_target': endpoint >> next_b < n,
                    'scope': 'An exact arithmetic diagnostic outside the admitted grammar.'}
        resets.append(row)
    residual = []
    for j in (6, 38, 70, 102):
        n = ((1 << (6 * j + 2)) - 13) // 9
        parsed = recognize(n)
        entry, endpoint = parsed.connector['endpoint'], parsed.tail_records[1]['endpoint']
        if (parsed.accepted or parsed.stages[1] != TailStage((), 1)
                or entry % 16 != 13 or endpoint % 4 != 2
                or endpoint != (3 ** (6 * j + 1) + 13) // 64 or endpoint // 2 <= n):
            raise AssertionError('the uniform raw residual audit failed')
        residual.append({'j': j, 'input': n, 'bare_tail_entry': entry,
                         'second_tail_endpoint': endpoint,
                         'required_next_connector_length': 1,
                         'endpoint_after_next_connector': endpoint // 2,
                         'raw_status': parsed.status, 'raw_reason': parsed.reason})
    preserved = []
    for n in (1, 159, 327, 1819, 116507, 303, 305147, 23379963,
              9709639, 878598139, 10444635, 46435143,
              77304607, 112449563, 128776443):
        prior, new = previous_select(n), select_certificate(n)
        if prior.status != new.status:
            raise AssertionError('the entire previous public fallback was not retained')
        preserved.append({'input': n, 'previous_status': prior.status, 'new_status': new.status})
    result = {
        'scope': 'Proved guarded classes and explicitly identified raw residuals, with finite implementation audits; no universal coverage claim.',
        'strict_class': fixed.as_dict(),
        'strict_class_flat_certificate': materialize(fixed.program).as_dict(),
        'strict_class_lift_audits': fixed_lifts,
        'strict_gain_density_lower_bound': {'numerator': 1, 'denominator': 1 << 24},
        'arbitrary_preliminary_phase_audits': arbitrary,
        'uniform_tier_and_work_audits': uniform,
        'stopped_one_negative_control': stopped,
        'finite_reset_audits': resets,
        'uniform_raw_residual_family': {
            'condition': 'j congruent to 6 modulo 32',
            'proof_scope': 'The second tail and its next maximal one-step connector both remain above original n_j. No public-gap or divergence claim.',
            'finite_audits': residual},
        'preservation_audits': preserved,
        'reproduction': 'python3 -m collatz_ordinal.connector_tails.experiments',
    }
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')
    print('Strict class: n = 7,571,451 mod 2^24, cutoff 17.')
    print('Exact strict-class lift audits:', len(fixed_lifts))
    print('Arbitrary-phase named classes:', len(arbitrary))
    print('Uniform tier/work audits:', len(uniform))
    print('Stopped-one guard: long cutoff 13,256,072; earlier connector proof uses 30 steps.')
    print('Finite reset audits:', len(resets))
    print('Uniform raw residual audits:', len(residual))
    print('Earlier public results preserved:', len(preserved))


if __name__ == '__main__':
    main()
