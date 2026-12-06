"""Reproduce exact, bounded Cycle-9 arithmetic audits.

These finite records test implementations of separately proved uniform
statements.  They are not a positive-input coverage or termination proof.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
import json
from pathlib import Path

from collatz_ordinal.adaptive_dependencies.program import materialize
from collatz_ordinal.arithmetic.certificates import affine_word, check_certificate, make_certificate
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.terminal_ladders.parser import recognize as cycle7_recognize
from collatz_ordinal.terminal_ladders.parser import select_certificate as cycle7_select
from collatz_ordinal.two_burst.parser import recognize, select_certificate
from collatz_ordinal.two_burst.program import Burst, make_family

from .arithmetic import (
    delayed_terminal_family, guaranteed_public_gain_density, replay_family,
    replay_uniform_family, reset_first_tail, strict_gain_subfamily_density,
    uniform_bank_and_pump_audit, uniform_family,
)


def fraction_record(value: Fraction) -> dict:
    with localcontext() as context:
        context.prec = 50
        decimal = str(Decimal(value.numerator) / Decimal(value.denominator))
    return {"numerator": value.numerator, "denominator": value.denominator,
            "rounded_decimal_50_significant_digits": decimal}


def uniform_record(t: int, h: int, lift: int) -> dict:
    family = uniform_family(t, h)
    certificate = family.certificate
    n = certificate.least + lift * (1 << certificate.depth)
    compressed = make_family(tuple(Burst(b.phase_lengths, b.tail_pairs) for b in family.flat.bursts))
    if materialize(compressed.program) != certificate:
        raise AssertionError("independent flat and compressed fields disagree")
    replay = replay_uniform_family(family, n)
    parsed = recognize(n)
    if not parsed.accepted:
        raise AssertionError("the proved uniform class was not recognized")
    tiers = [resolve(n, level).selection.status for level in range(t + 2)]
    if tiers != ["coverage_gap"] * (t + 1) + ["certified"]:
        raise AssertionError("the exact minimum-tier theorem failed")
    return {"t": t, "h": h, "lift": lift, "input": n,
            "residue": certificate.residue, "full_certificate_depth": certificate.depth,
            "full_certificate_endpoint": replay["endpoint"],
            "first_tail_endpoint": replay["bursts"][0]["endpoint"],
            "endpoint_after_h_final_pairs": replay["after_h_final_pairs"],
            "after_h_final_pairs_above_original": replay["after_h_final_pairs_above_target"],
            "minimum_frozen_tier": t + 1, "tier_statuses": tiers,
            "cycle7_raw_status": cycle7_recognize(n).status,
            "cycle7_public_status": cycle7_select(n).status,
            "maximal_parser_depth": parsed.consumed_bits,
            "maximal_final_tail_pairs": parsed.bursts[-1].tail_pairs,
            "maximal_parser_endpoint": parsed.endpoint,
            "proved_parser_budget": parsed.bit_budget,
            "compressed_flat_agreement": True}


def run() -> dict:
    parameters = ((0, 3), (1, 3), (2, 3), (3, 3), (4, 4), (3, 5), (0, 8), (3, 8), (12, 12))
    uniform = [uniform_record(t, h, lift) for t, h in parameters for lift in (0, 1)]
    fixed = delayed_terminal_family((2, 2), 3, 4)
    fixed_rows = []
    for lift in (0, 1, 3):
        n = fixed.certificate.least + lift * (1 << fixed.certificate.depth)
        replay = replay_family(fixed.flat, n)
        parsed = recognize(n)
        tiers = [resolve(n, level).selection.status for level in range(5)]
        if tiers != ["coverage_gap"] * 4 + ["certified"] or not parsed.accepted:
            raise AssertionError("the fixed strict-gain cylinder failed")
        fixed_rows.append({"input": n, "lift": lift,
                           "first_tail_endpoint": replay["bursts"][0]["endpoint"],
                           "full_endpoint": replay["endpoint"], "tier_statuses": tiers,
                           "cycle7_public_status": cycle7_select(n).status,
                           "parser_depth": parsed.consumed_bits, "parser_endpoint": parsed.endpoint})
    resets = []
    for j in (1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 30, 43, 171):
        row = reset_first_tail(j)
        n = row["original_start"]
        parsed = recognize(n)
        row["finite_raw_probe"] = parsed.as_dict()
        # Public fallback is sampled separately, never inferred from the
        # raw-language obstruction. Large-index rows remain raw audits.
        if j <= 11:
            row["cycle7_public_status"] = cycle7_select(n).status
            row["cycle9_public_status"] = select_certificate(n).status
        else:
            row["public_status"] = "not_evaluated_in_this_bounded_audit"
        resets.append(row)
    negative_word = "11101001"
    negative_affine = affine_word(negative_word)
    negative = make_certificate(len(negative_word), negative_affine.residue, negative_word)
    result = {
        "scope": "uniform family proofs with exact finite implementation audits; no global Collatz coverage",
        "uniform_parameters": [list(item) for item in parameters],
        "uniform_lift_audits": len(uniform), "uniform_records": uniform,
        "fixed_strict_gain_family": fixed.as_dict(), "fixed_class_lift_records": fixed_rows,
        "bank_and_pump_audit": uniform_bank_and_pump_audit(),
        "strict_gain_V_subfamily_density": fraction_record(strict_gain_subfamily_density()),
        "strict_gain_fixed_cylinder_density": fraction_record(Fraction(1, 1 << 24)),
        "disjoint_proven_public_gain_lower_bound": fraction_record(guaranteed_public_gain_density()),
        "density_scope": "a disjoint subunion of new public acceptance, not total Cycle-9 density",
        "reset_indices": [row["j"] for row in resets],
        "reset_rows": resets,
        "uniform_even_endpoint_obstruction_rows": sum(not row["second_burst_can_start"] for row in resets),
        "finite_reset_raw_successes": sum(row["finite_raw_probe"]["status"] == "recognized" for row in resets),
        "original_target_negative_control": {
            "input": 7, "word": negative_word, "endpoint": 8,
            "multiplier": 3 ** negative_affine.odd_steps, "denominator": 1 << negative_affine.steps,
            "offset": negative_affine.offset, "certificate_accepted": check_certificate(negative).accepted,
            "scope": "general affine-word control; this word is outside the burst grammar"},
        "public_gap_control": {"input": 703,
                               "cycle7": cycle7_select(703).status,
                               "cycle9": select_certificate(703).status},
        "reproduction": "python -m collatz_ordinal.two_burst_arithmetic.experiments",
    }
    return result


if __name__ == "__main__":
    result = run()
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(destination), "uniform_lift_audits": result["uniform_lift_audits"],
                      "fixed_class_lift_audits": len(result["fixed_class_lift_records"]),
                      "reset_audits": len(result["reset_rows"]),
                      "finite_reset_raw_successes": result["finite_reset_raw_successes"],
                      "new_public_density_lower_bound": result["disjoint_proven_public_gain_lower_bound"]}, indent=2))
