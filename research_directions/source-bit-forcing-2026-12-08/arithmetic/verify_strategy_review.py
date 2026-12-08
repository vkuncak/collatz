#!/usr/bin/env python3
"""Independent full-word inverse controls for the strategy exclusion."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
import importlib.util
import json


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
STRATEGY = HERE.parent / "strategy"
COUNTS = Counter()
DETAILS = {}
spec = importlib.util.spec_from_file_location("source_lift_controls", HERE / "verify_source_lifts.py")
arith = importlib.util.module_from_spec(spec)
spec.loader.exec_module(arith)


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def main():
    receipt = json.loads((STRATEGY / "validation.json").read_text())
    check(receipt["status"] == "passed", "strategy_receipt_status")
    for relative, digest in receipt["sha256"].items():
        check(sha256((ROOT / relative).read_bytes()).hexdigest() == digest,
              "reviewed_receipt_source_binding")

    prefix = arith.P
    totals = [sum(prefix[:i]) for i in range(len(prefix))]
    bp = sum(3 ** (len(prefix) - 1 - i) * (1 << totals[i]) for i in range(len(prefix)))
    cp = 13 * 3 ** len(prefix) + 128 * bp
    dp = 5 * cp - (1 << 58)
    check({"B_P": str(bp), "C_P": str(cp), "D_P": str(dp)}
          == receipt["details"]["fixed_cofactors"], "independent_fixed_cofactor_sum")
    base = (3 ** 165 + 13) // 128
    checkpoint = (3 ** 16 * base + bp) >> 51
    check(checkpoint * (1 << 58) == 3 ** 181 + cp,
          "original_source_prefix_normalization")
    check((5 * checkpoint - 1) * (1 << 58) == 5 * 3 ** 181 + dp,
          "source_run_cofactor_normalization")
    check(sum(prefix) + 1 == 52 and dp % 2 == 1, "clock_and_odd_cofactor")

    inverse_records = []
    previous = None
    for expected in receipt["details"]["exact_modular_source_run_controls"]:
        count = expected["run_length"]
        word = prefix + (3,) * count
        length, total, numerator = arith.word_data(word)
        bits = total - 51
        modulus = 1 << (total + 1)
        residue = (((1 << total) - numerator) * pow(3 ** length, -1, modulus)) % modulus
        normalized = (residue - arith.source_mod(0, total + 1)) % modulus
        check(normalized % (1 << 52) == 0 and bits == 3 * count,
              "complete_word_inverse_precision")
        parameter, _ = arith.inverse_doubling(normalized >> 52, bits)
        check(parameter == int(expected["canonical_parameter"]),
              "independent_full_word_inverse_agreement")
        source = arith.source_mod(parameter, total + 1)
        check(arith.word_holds(source, word), "independent_complete_odd_step_word")
        check((3 ** length * source + numerator - (1 << total)) % modulus == 0,
              "full_terminal_odd_source_congruence")
        altered = parameter ^ (1 << (bits - 1))
        altered_source = arith.source_mod(altered, total + 1)
        altered_numerator = 3 ** length * altered_source + numerator
        check(altered_numerator % (1 << total) == 0
              and (altered_numerator - (1 << total)) % modulus != 0,
              "terminal_odd_bit_cannot_be_omitted")
        if previous is not None:
            old_bits, old_parameter = previous
            check(parameter % (1 << old_bits) == old_parameter,
                  "canonical_inverse_prefix_persistence")
        previous = bits, parameter
        inverse_records.append({"run_length": count, "parameter": str(parameter), "precision": bits})

    check(sum((Fraction(4 ** k, factorial(k)) for k in range(11)), Fraction()) > 53,
          "strict_ln53_comparison")
    check(11 * (4 + 5) < 30 * (4 + 1) and 11 < 30, "initial_run_linear_majorant")
    for r in (64, 65, 128, 1024):
        power = 3 ** r
        check(power > 2 * 10 ** 18 * (r + 1) + 35,
              "ramp_exclusion_integer_comparison")
        check(Fraction(3 * power, 2) - Fraction(207, 4) > power >= r,
              "ramp_inverse_precision_integer_comparison")
        check(3 * (2 * 10 ** 18 * (r + 1) + 35)
              > 2 * 10 ** 18 * (r + 2) + 35, "exponential_comparison_induction_step")
    check(4 + (1 << 54) > 64, "nonbase_progression_exceeds_uniform_cutoff")
    DETAILS["independent_complete_word_inverses"] = inverse_records
    DETAILS["integer_comparison_parameters"] = [64, 65, 128, 1024]
    DETAILS["comparison_scope"] = "Elementary integer comparisons, not full source parameters or trajectories."

    sources = (
        HERE / "STRATEGY_REVIEW.md",
        HERE / "verify_strategy_review.py",
        HERE / "verify_source_lifts.py",
        STRATEGY / "EARLY_RAMP_SOURCE_EXCLUSION.md",
        STRATEGY / "verify_early_ramp.py",
        STRATEGY / "report_fragment.tex",
        STRATEGY / "validation.json",
        ROOT / "collatz_ordinal/parity_gap/arithmetic/RESULTS.md",
        ROOT / "research_directions/bounded-entry-carry-2026-12-08/strategy/MARKED_FORMAL_FAMILY_AND_INJECTIVITY.md",
        ROOT / "research_directions/source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md",
    )
    output = {
        "status": "passed",
        "review_outcome": "No mathematical correction required; restricted source exclusion and inverse-bit corollary are valid with the inherited late-repetition theorem.",
        "assertions": sum(COUNTS.values()),
        "categories": dict(sorted(COUNTS.items())),
        "details": DETAILS,
        "sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                   for path in sources},
        "scope": [
            "Independent in-project arithmetic and proof review; no new external source audit.",
            "No nonbase full source, full trajectory, Lean replay or general weight bound.",
            "Full-word inverse computation is independent of the strategy run-certificate inversion.",
        ],
    }
    (HERE / "strategy_review.json").write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({"status": output["status"], "assertions": output["assertions"],
                      "categories": output["categories"]}, indent=2))


if __name__ == "__main__":
    main()
