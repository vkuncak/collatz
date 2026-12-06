"""Reproducible finite audits; the accompanying report carries the proofs."""
from fractions import Fraction
import json
from pathlib import Path

from collatz_ordinal.connector_tails.parser import recognize as new_recognize
from collatz_ordinal.connector_tails.parser import select_certificate as new_select
from collatz_ordinal.connector_tails.program import direct_tail_family as compressed_direct
from collatz_ordinal.even_connector.parser import recognize as old_recognize
from collatz_ordinal.even_connector.parser import select_certificate as old_select
from collatz_ordinal.even_connector.program import Burst, make_family, materialize
from collatz_ordinal.repeated_transfer.closure import clear_cache, resolve
from .arithmetic import (
    direct_tail_bank_exclusion, direct_tail_class, direct_tail_family,
    fresh_catalog_audit, replay_direct_tail, replay_uniform_tail,
    replay_variable_bridge, uniform_tail_density, uniform_tail_family,
    uniform_variable_bridge_density, variable_bridge_bank_exclusion,
    variable_bridge_family,
)


def fraction_record(value: Fraction) -> dict:
    return {'numerator': value.numerator, 'denominator': value.denominator,
            'decimal_approximation': float(value)}


def minimum_q(phases: tuple[int, ...]) -> int:
    S, m = sum(phases), len(phases)
    for q in range(1, 2 * S + 13):
        if 3 ** (S + 6 + q) < 1 << (S + m + 9 + 2 * q):
            return q
    raise AssertionError('the independently sufficient finite q bound failed')


def direct_audit(family, lift: int, uniform: bool = False) -> dict:
    c = family.certificate
    n = c.least + (lift << c.depth)
    row = replay_uniform_tail(family, n) if uniform else replay_direct_tail(family, n)
    if c != materialize(compressed_direct(family.phase_lengths, family.q).program):
        raise AssertionError('independent flat and compressed direct certificates disagree')
    direct_tail_bank_exclusion(family)
    clear_cache()
    lower = resolve(n, family.minimum_tier - 1).selection.status
    upper = resolve(n, family.minimum_tier).selection.status
    previous, new = old_select(n).status, new_select(n).status
    expected_previous = 'coverage_gap' if family.strict_cycle11_gain else 'certified'
    parsed = new_recognize(n)
    if (lower, upper, previous, new) != (
            'coverage_gap', 'certified', expected_previous, 'certified') or not parsed.accepted:
        raise AssertionError('the scoped direct-tail tier/public comparison failed')
    row.update(lift=lift, minimum_tier_minus_one_status=lower,
               minimum_tier_status=upper, cycle11_public_status=previous,
               cycle12_public_status=new, cycle12_consumed_steps=parsed.consumed_steps,
               independent_flat_compressed_agreement=True)
    return row


def variable_audit(family, lift: int) -> dict:
    c = family.certificate
    n = c.least + (lift << c.depth)
    row = replay_variable_bridge(family, n)
    old_family = make_family((Burst((2,) * family.t + (family.bridge_odd_run,), 1),
                              Burst((2,) * family.u + (family.h,), 2 * family.h)), family.b)
    if c != materialize(old_family.program):
        raise AssertionError('independent flat and frozen compressed certificates disagree')
    variable_bridge_bank_exclusion(family)
    clear_cache()
    lower = resolve(n, family.minimum_tier - 1).selection.status
    upper = resolve(n, family.minimum_tier).selection.status
    parsed = old_recognize(n)
    if (lower, upper) != ('coverage_gap', 'certified') or not parsed.accepted:
        raise AssertionError('the existing-domain variable-bridge theorem failed')
    row.update(lift=lift, minimum_tier_minus_one_status=lower,
               minimum_tier_status=upper, cycle11_raw_status=parsed.status,
               independent_flat_compressed_agreement=True)
    return row


def run() -> dict:
    compact = direct_tail_family(3, 3)
    direct = []
    for phases in ((), (2,), (2, 2), (2, 2, 2), (2, 3, 2), (3, 2, 4), (5, 3, 2, 2)):
        family = direct_tail_class(phases, minimum_q(phases))
        direct.extend(direct_audit(family, lift) for lift in (0, 1, 3))
    uniform = []
    for t in (3, 4, 5, 8, 12, 20):
        family = uniform_tail_family(t)
        uniform.extend(direct_audit(family, lift, True) for lift in (0, 1))
    variable = []
    for b in (1, 2, 3, 5, 8):
        for t, u in ((0, 0), (2, 0), (0, 2)):
            family = variable_bridge_family(t, u, b, t + u + b + 2)
            variable.extend(variable_audit(family, lift) for lift in (0, 1))
    return {
        'scope': 'finite audits of separately proved partial families; no universal coverage claim',
        'catalog': fresh_catalog_audit(),
        'compact_new_class': compact.as_dict(),
        'compact_new_class_replay': replay_direct_tail(compact),
        'direct_class_lift_audits': direct,
        'uniform_direct_tail_lift_audits': uniform,
        'variable_bridge_lift_audits': variable,
        'counts': {'direct_class_lifts': len(direct), 'uniform_direct_tail_lifts': len(uniform),
                   'variable_bridge_lifts': len(variable)},
        'densities': {
            'uniform_W_t_strict_cycle11_gain': fraction_record(uniform_tail_density()),
            'variable_bridge_tier_at_least_four_existing_cycle11_domain':
                fraction_record(uniform_variable_bridge_density()),
            'all_variable_bridge_uniform_classes_existing_cycle11_domain':
                fraction_record(uniform_variable_bridge_density(0)),
            'warning': 'existing-domain variable-bridge densities are not additional Cycle-12 gain',
        },
    }


if __name__ == '__main__':
    result = run()
    path = Path(__file__).with_name('results.json')
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'written': str(path), 'counts': result['counts']}, indent=2))
