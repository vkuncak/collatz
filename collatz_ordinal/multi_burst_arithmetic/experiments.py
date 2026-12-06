"""Reproduce finite exact audits of the Cycle10 uniform theorems."""

from fractions import Fraction
import json
from pathlib import Path

from collatz_ordinal.adaptive_dependencies.program import materialize
from collatz_ordinal.multi_burst.parser import (
    recognize, recognize_adaptive, select_adaptive, select_certificate,
)
from collatz_ordinal.multi_burst.program import expanding_delay_family
from collatz_ordinal.repeated_transfer.closure import resolve
from collatz_ordinal.two_burst.parser import select_certificate as cycle9_select
from collatz_ordinal.two_burst_arithmetic.arithmetic import reset_first_tail
from collatz_ordinal.two_burst_arithmetic.experiments import fraction_record

from .arithmetic import (
    adaptive_gain_over_three_density, default_three_gain_density,
    delayed_terminal_family, frozen_catalog_audit, ladder_family,
    ladder_strict_gain_density, phase_delimited_family,
    replay_guarded_family, replay_ladder,
)


def guarded_record(family, lift=0):
    certificate = family.certificate
    n = certificate.least + lift * (1 << certificate.depth)
    compressed = expanding_delay_family(family.phase_lists, family.final_pairs)
    if materialize(compressed.program) != certificate:
        raise AssertionError("flat and compressed exact-subclass fields differ")
    replay = replay_guarded_family(family, n)
    parsed = recognize(n, family.minimum_bursts)
    adaptive = recognize_adaptive(n)
    tier = family.minimum_tier
    if (not parsed.accepted or not adaptive.accepted
            or parsed.minimum_bursts != family.minimum_bursts
            or resolve(n, tier - 1).selection.status != "coverage_gap"
            or resolve(n, tier).selection.status != "certified"):
        raise AssertionError("the named subclass theorem failed its implementation audit")
    return {"phase_lists": [list(values) for values in family.phase_lists],
            "final_pairs": family.final_pairs, "lift": lift, "input": n,
            "minimum_bursts": family.minimum_bursts, "minimum_frozen_tier": tier,
            "full_word_depth": certificate.depth, "full_word_endpoint": replay["endpoint"],
            "proper_tail_endpoints": [row["endpoint"] for row in replay["bursts"][:-1]],
            "maximal_parser_depth": parsed.consumed_bits,
            "maximal_parser_endpoint": parsed.endpoint,
            "maximal_final_pairs": parsed.bursts[-1].tail_pairs,
            "adaptive_cap": adaptive.max_bursts, "adaptive_status": adaptive.status,
            "phase_and_burst_count": tier + family.minimum_bursts,
            "phase_and_burst_bound": 2 * n.bit_length() - 3,
            "previous_cap_raw_status": (recognize(n, family.minimum_bursts - 1).status
                                         if family.minimum_bursts > 1 else "no_positive_previous_cap"),
            "cycle9_public_status": cycle9_select(n).status,
            "default_three_public_status": select_certificate(n).status,
            "adaptive_public_status": select_adaptive(n).status,
            "compressed_flat_agreement": True}


def run():
    cases = (
        (((3,),), 4), (((3,), (2, 3)), 4), (((3,), (3,), (2, 3)), 4),
        (((5,), (2, 3)), 8), (((2, 5), (2, 3), (2, 4)), 10),
        (((2, 3), (4, 3), (5,)), 12), (((2, 2, 5), (2, 5), (3,)), 14),
    )
    mixed = [guarded_record(phase_delimited_family(lists, q), lift)
             for lists, q in cases for lift in (0, 1)]
    parameters = ((0, 1, 3), (3, 1, 3), (0, 2, 3), (2, 2, 4),
                  (1, 3, 5), (0, 4, 6), (2, 5, 10), (0, 12, 22), (0, 20, 38))
    ladders = []
    for t, R, h in parameters:
        family = ladder_family(t, R, h)
        for lift in (0, 1):
            record = guarded_record(family.guarded, lift)
            replay = replay_ladder(family, record["input"])
            record.update(t=t, R=R, h=h,
                          after_h_final_pairs=replay["after_h_final_pairs"],
                          after_h_final_pairs_above_original=replay["after_h_final_pairs_above_original"])
            ladders.append(record)
    fixed = delayed_terminal_family(2, (2,), 3, 4)
    fixed_rows = [guarded_record(fixed, lift) for lift in (0, 1, 3)]
    resets = []
    for j in (1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 30, 43, 171):
        lemma = reset_first_tail(j)
        n = lemma["original_start"]
        fixed_parse = recognize(n, 3)
        adaptive = recognize_adaptive(n)
        row = {"j": j, "input": n, "uniform_raw_obstruction": not lemma["second_burst_can_start"],
               "default_three_raw_status": fixed_parse.status,
               "default_three_raw_reason": fixed_parse.reason,
               "adaptive_raw_status": adaptive.status, "adaptive_raw_reason": adaptive.reason,
               "adaptive_cap": adaptive.max_bursts}
        if j <= 11:
            row.update(default_three_public_status=select_certificate(n).status,
                       adaptive_public_status=select_adaptive(n).status)
        else:
            row["public_status"] = "not_evaluated_in_this_bounded_audit"
        resets.append(row)
    return {
        "scope": "uniform exact-tier/burst-count subclass; no global Collatz coverage or generic tier assignment",
        "named_subclass_lift_audits": len(mixed), "named_subclass_records": mixed,
        "uniform_ladder_lift_audits": len(ladders), "uniform_ladder_records": ladders,
        "fixed_default_three_gain_family": fixed.as_dict(), "fixed_class_lift_records": fixed_rows,
        "catalog_audit": frozen_catalog_audit(),
        "W_fixed_R_strict_gain_densities": {str(R): fraction_record(ladder_strict_gain_density(R))
                                           for R in range(2, 7)},
        "fixed27_bit_gain_density": fraction_record(Fraction(1, 1 << 27)),
        "disjoint_default_three_gain_lower_bound": fraction_record(default_three_gain_density()),
        "W_adaptive_gain_over_fixed_three_lower_bound": fraction_record(adaptive_gain_over_three_density()),
        "density_scope": "exact specified subunion densities; lower bounds on full public gains",
        "reset_audits": len(resets), "reset_records": resets,
        "finite_default_three_reset_raw_successes": sum(row["default_three_raw_status"] == "recognized" for row in resets),
        "finite_adaptive_reset_raw_successes": sum(row["adaptive_raw_status"] == "recognized" for row in resets),
        "reproduction": "python -m collatz_ordinal.multi_burst_arithmetic.experiments",
    }


if __name__ == "__main__":
    result = run()
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(destination),
                      "named_subclass_lift_audits": result["named_subclass_lift_audits"],
                      "uniform_ladder_lift_audits": result["uniform_ladder_lift_audits"],
                      "fixed_class_lift_audits": len(result["fixed_class_lift_records"]),
                      "reset_audits": result["reset_audits"],
                      "finite_adaptive_reset_raw_successes": result["finite_adaptive_reset_raw_successes"],
                      "default_three_gain_lower_bound": result["disjoint_default_three_gain_lower_bound"],
                      "adaptive_gain_lower_bound": result["W_adaptive_gain_over_fixed_three_lower_bound"]}, indent=2))
