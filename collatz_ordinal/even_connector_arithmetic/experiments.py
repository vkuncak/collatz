"""Reproduce exact independent connector-family and residual checks."""
from decimal import Decimal, localcontext
import json
from pathlib import Path

from collatz_ordinal.even_connector.parser import recognize, select_certificate
from collatz_ordinal.even_connector.program import bridge_family as compressed_bridge, materialize
from collatz_ordinal.multi_burst.parser import select_adaptive as previous_select
from collatz_ordinal.repeated_transfer.closure import resolve
from .arithmetic import (
    BurstSpec, bridge_bank_exclusion_audit, bridge_family, even_reset_connector,
    flat_family, fresh_catalog_audit, ladder_family, long_connector_exception,
    replay_bridge, replay_family, replay_ladder, three_cylinder_density,
    uniform_strict_gain_density,
)


def rational(value):
    with localcontext() as context:
        context.prec = 50
        return {'numerator': value.numerator, 'denominator': value.denominator,
                'rounded_decimal_50_digits': str(Decimal(value.numerator) / Decimal(value.denominator))}


def main():
    fixed = []
    for first, second in (((), (2, 2)), ((2,), (2,)), ((2, 2), ())):
        family = bridge_family(first, second, 3, 4)
        compressed = compressed_bridge(first, second, 3, 4)
        if materialize(compressed.program) != family.certificate:
            raise AssertionError('compressed and independent flat constructors differ')
        for lift in (0, 1, 3):
            n = family.certificate.least + lift * (1 << family.certificate.depth)
            replay = replay_bridge(family, n)
            parsed = recognize(n)
            fixed.append({'first_prefix': list(first), 'second_prefix': list(second),
                          'lift': lift, 'input': n, 'certificate': family.certificate.as_dict(),
                          'full_endpoint': replay['endpoint'],
                          'first_tail_endpoint': replay['bursts'][0]['endpoint'],
                          'connector_endpoint': replay['connector']['endpoint'],
                          'minimum_frozen_tier': family.minimum_tier,
                          'tier3_status': resolve(n, 3).selection.status,
                          'tier4_status': resolve(n, 4).selection.status,
                          'previous_public_status': previous_select(n).status,
                          'new_public_status': select_certificate(n).status,
                          'maximal_parser_steps': parsed.consumed_steps,
                          'maximal_parser_endpoint': parsed.endpoint,
                          'bank_exclusion': bridge_bank_exclusion_audit(family)})
    uniform = []
    parameters = ((0, 0, 3), (1, 0, 4), (0, 2, 5), (2, 0, 5),
                  (3, 2, 8), (4, 4, 11), (12, 0, 15))
    for t, s, h in parameters:
        family = ladder_family(t, s, h)
        for lift in (0, 1):
            n = family.certificate.least + lift * (1 << family.certificate.depth)
            replay = replay_ladder(family, n)
            uniform.append({'t': t, 's': s, 'h': h, 'lift': lift, 'input': n,
                            'certificate_depth': family.certificate.depth,
                            'full_endpoint': replay['endpoint'],
                            'after_h_final_pairs': replay['after_h_final_pairs'],
                            'after_h_final_pairs_above_original': True,
                            'minimum_frozen_tier': family.minimum_tier,
                            'lower_tier_status': resolve(n, family.minimum_tier - 1).selection.status,
                            'minimum_tier_status': resolve(n, family.minimum_tier).selection.status,
                            'previous_public_status': previous_select(n).status,
                            'new_raw_status': recognize(n).status})
    resets = []
    for j in (2, 4, 6, 8, 10, 14, 22, 30):
        row = even_reset_connector(j)
        parsed = recognize(row['original_start'])
        row.update(finite_new_raw_status=parsed.status, finite_new_raw_reason=parsed.reason)
        if j <= 14:
            row.update(previous_public_status=previous_select(row['original_start']).status,
                       new_public_status=select_certificate(row['original_start']).status)
        else:
            row['public_status'] = 'not_evaluated_in_this_bounded_audit'
        resets.append(row)
    caps = []
    for a in (5, 6, 7):
        row = long_connector_exception(a)
        row.update(new_raw_status=recognize(row['original_start']).status,
                   previous_public_status=previous_select(row['original_start']).status,
                   new_public_status=select_certificate(row['original_start']).status)
        caps.append(row)
    immediate = flat_family((BurstSpec((3,), 1),), 1)
    result = {
        'scope': 'Named-family proofs, exact finite implementation checks, and precisely scoped raw obstructions; no universal Collatz coverage.',
        'fixed_class_lift_audits': len(fixed), 'fixed_class_records': fixed,
        'uniform_parameters': parameters, 'uniform_lift_audits': len(uniform),
        'uniform_records': uniform, 'fresh_catalog_audit': fresh_catalog_audit(),
        'three_cylinder_strict_gain_density': rational(three_cylinder_density()),
        'uniform_strict_gain_density': rational(uniform_strict_gain_density()),
        'density_scope': 'The two displayed subfamilies are disjoint, but both lie inside the broader exact-cutoff density counted by even_connector_density.',
        'immediate_connector_control': {'certificate': immediate.certificate.as_dict(),
                                        'replay': replay_family(immediate),
                                        'excluded_missing_endpoint_bit_lift': 135},
        'reset_audits': len(resets), 'reset_records': resets,
        'connector_cap_exceptions': caps,
        'reproduction': 'python -m collatz_ordinal.even_connector_arithmetic.experiments',
    }
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'fixed_class_lift_audits': len(fixed), 'uniform_lift_audits': len(uniform),
                      'reset_audits': len(resets), 'long_connector_cap_exceptions': len(caps),
                      'three_cylinder_density': result['three_cylinder_strict_gain_density'],
                      'uniform_density': result['uniform_strict_gain_density']}, indent=2))


if __name__ == '__main__':
    main()
