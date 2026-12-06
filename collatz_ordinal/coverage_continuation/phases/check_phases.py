#!/usr/bin/env python3
"""Purposeful finite checks; no exhaustive interval or random search.

The third implementation below counts phase boundaries directly in a raw
shortcut trajectory, independently of both phase construction and verification.
The script writes only beside itself, under its own component directory.
"""

from __future__ import annotations

from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys

from phase_certificates import synthesize
from verify_phases import VerificationError, verify_certificate

HERE = Path(__file__).resolve().parent


def literal_first_descent(start: int, step_limit: int = 20000) -> tuple[int, int]:
    """Return (shortcut time, containing phase index), with phases numbered 1..."""
    n = start
    completed_phases = 0
    for step in range(1, step_limit + 1):
        was_even = n % 2 == 0
        n = n // 2 if was_even else (3 * n + 1) // 2
        if n < start:
            return step, completed_phases + 1
        # A maximal even run ends exactly at an even -> odd transition.
        if was_even and n % 2:
            completed_phases += 1
    raise AssertionError(f"purposeful control exceeded explicit step limit: {start}")


def encode(certificate: dict) -> str:
    return json.dumps(certificate, indent=2, sort_keys=True) + "\n"


def retime_single_phase(certificate: dict, used_even: int) -> None:
    phase = certificate["phases"][0]
    phase["used_even_steps"] = used_even
    k = phase["odd_steps"] + used_even
    phase["used_affine"]["k"] = k
    phase["endpoint"] = phase["peak"] >> used_even
    certificate["endpoint"] = phase["endpoint"]
    certificate["consumed_steps"] = k
    certificate["affine"]["k"] = k
    certificate["rho"]["num"] = 1 << k


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    controls = [
        ("minimal_even", 2), ("odd_clip_inside_even_run", 3),
        ("one_step_odd_clip_with_longer_guard", 5), ("even_not_power_of_two", 6),
        ("three_initial_odd_steps", 7), ("four_initial_odd_steps", 15),
        ("local_contraction_above_original_target", 27),
        ("five_initial_odd_steps", 31), ("historical_parser_gap_703", 703),
        ("historical_parser_gap_927", 927), ("long_even_guard", 1 << 257),
        ("negative_five_center_lift", (1 << 80) - 5),
        ("negative_seventeen_center_lift", (1 << 80) - 17),
        ("reset_38", ((1 << 230) - 13) // 9),
    ]
    boundary_checks = []
    checked_count = 0
    status_counts = {"descent": 0, "gap": 0}
    for name, n in controls:
        first_step, first_phase = literal_first_descent(n)
        budgets = sorted({0, 1, first_phase - 1, first_phase, first_phase + 1})
        outcomes = []
        for budget in budgets:
            c = synthesize(n, budget)
            summary = verify_certificate(c)
            expected = "descent" if budget >= first_phase else "gap"
            assert c["status"] == expected
            work_bound = 3 * ((1 << budget) - 1) * (n.bit_length() - 1) + 2 * budget
            assert c["consumed_steps"] <= work_bound
            assert c["guard"]["bits"] <= work_bound + 1
            if expected == "descent":
                assert c["consumed_steps"] == first_step
                assert len(c["phases"]) == first_phase
            else:
                assert len(c["phases"]) == budget
            checked_count += 1
            status_counts[c["status"]] += 1
            outcomes.append({"budget": budget, "status": c["status"],
                             "consumed_steps": c["consumed_steps"],
                             "guard_bits": summary["guard_bits"]})
        boundary_checks.append({"control": name, "start": n,
                                "literal_first_descent_step": first_step,
                                "literal_first_descent_phase": first_phase,
                                "budget_checks": outcomes})

    # A genuine local contraction must not reset the original target.
    local_gap = synthesize(27, 3)
    assert local_gap["endpoint"] == 91
    assert local_gap["phases"][-1]["input"] == 121
    assert local_gap["status"] == "gap" and local_gap["target"] == 27

    clip = synthesize(5, 1)
    assert clip["consumed_steps"] == 2 and clip["endpoint"] == 4
    assert clip["phases"][0]["full_even_steps"] == 3
    assert clip["guard"] == {"residue": 5, "bits": 5}
    long_clip = synthesize(1 << 257, 1)
    assert long_clip["consumed_steps"] == 1 and long_clip["guard"]["bits"] == 258

    reset_checks = []
    examples = {"clip_5.json": clip,
                "clip_power_two_257.json": long_clip,
                "target_27_budget_3_gap.json": local_gap}
    for j in (38, 550):
        n = ((1 << (6 * j + 2)) - 13) // 9
        before = synthesize(n, 4)
        after = synthesize(n, 5)
        expected_shapes = [(2, 1), (6 * j - 1, 1), (1, 2), (1, 2), (2, 2)]
        assert [(p["odd_steps"], p["full_even_steps"])
                for p in after["phases"]] == expected_shapes
        z = (3**(6 * j + 1) + 13) // 128
        endpoint = (3**(6 * j + 3) + 757) // 2048
        assert before["endpoint"] == z == after["phases"][-1]["input"]
        assert after["endpoint"] == endpoint > n
        assert z % 32 == 19
        assert before["status"] == after["status"] == "gap"
        assert before["target"] == after["target"] == n
        examples[f"reset_{j}_budget_4_gap.json"] = before
        examples[f"reset_{j}_budget_5_gap.json"] = after
        reset_checks.append({"j": j, "start_bits": n.bit_length(),
                             "phase_shapes": [list(x) for x in expected_shapes],
                             "budget_4_steps": before["consumed_steps"],
                             "budget_5_steps": after["consumed_steps"],
                             "budget_5_guard_bits": after["guard"]["bits"],
                             "last_phase_is_1100": True,
                             "target_unchanged": True,
                             "before_and_after_exceed_original_target": True,
                             "status": "gap"})
    reset_n = ((1 << 230) - 13) // 9
    examples["reset_38_budget_122_gap.json"] = synthesize(reset_n, 122)
    examples["reset_38_budget_123_descent.json"] = synthesize(reset_n, 123)

    # A success also gives a guarded class with safe cutoff N.  These are
    # separate checks of that consequence, not class-wide claims for gaps.
    lift_checks = []
    for label, certificate in [("clip_5", clip), ("clip_3", synthesize(3, 1)),
                               ("long_even_clip", long_clip),
                               ("reset_38_descent", examples["reset_38_budget_123_descent.json"])]:
        n = certificate["start"]
        modulus = 1 << certificate["guard"]["bits"]
        a, b, k = (certificate["affine"][key] for key in ("A", "B", "k"))
        assert a < (1 << k) and b >= 0
        for lift in (1, 2, 7):
            m = n + lift * modulus
            current = m
            for _ in range(k):
                current = current // 2 if current % 2 == 0 else (3 * current + 1) // 2
            assert current < m
            assert current * (1 << k) == a * m + b
            lift_checks.append({"control": label, "positive_lift_multiplier": lift,
                                "affine_action_checked": True,
                                "descent_relative_to_lift_checked": True})

    rejections = []

    def reject(name: str, base: dict, mutate) -> None:
        candidate = deepcopy(base)
        mutate(candidate)
        try:
            verify_certificate(candidate)
        except VerificationError as exc:
            rejections.append({"case": name, "rejection": str(exc)})
        else:
            raise AssertionError(f"adversarial certificate accepted: {name}")

    reject("changed_original_target", local_gap, lambda c: c.update(target=121))
    reject("local_contraction_mislabeled_descent", local_gap,
           lambda c: c.update(status="descent", gap_reason=None))
    reject("budget_below_phase_count", local_gap, lambda c: c.update(phase_budget=2))
    reject("gap_before_exhausting_budget", local_gap, lambda c: c["phases"].pop())
    reject("gap_hiding_actual_descent", clip,
           lambda c: c.update(status="gap", gap_reason="phase_budget_exhausted"))
    reject("nonleast_but_valid_later_crossing", clip, lambda c: retime_single_phase(c, 2))
    reject("clip_before_crossing_original_target", synthesize(3, 1),
           lambda c: retime_single_phase(c, 1))
    reject("wrong_maximal_odd_length", clip,
           lambda c: c["phases"][0].update(odd_steps=2))

    def truncate_full_even_run(c):
        p = c["phases"][0]
        p["full_even_steps"] = 2
        p["full_endpoint"] = p["peak"] >> 2
        p["full_affine"]["k"] = 3
        for guard in (p["phase_guard"], p["original_guard"], c["guard"]):
            guard["bits"] = 4
            guard["residue"] %= 16

    reject("nonmaximal_even_run_with_coherent_shorter_guard", clip, truncate_full_even_run)

    def weaken_all_guards(c):
        p = c["phases"][0]
        # These remain legal guards for the consumed prefix, but omit required
        # information about the full maximal phase after the early crossing.
        for key in ("phase_guard", "original_guard"):
            p[key] = {"residue": 1, "bits": 2}
        c["guard"] = {"residue": 1, "bits": 2}

    reject("replace_full_guard_by_consumed_prefix_guard", clip, weaken_all_guards)
    reject("local_guard_substituted_for_original_input_guard", local_gap,
           lambda c: c["phases"][2].update(
               original_guard=deepcopy(c["phases"][2]["phase_guard"])))
    reject("disconnected_phase_input", local_gap,
           lambda c: c["phases"][1].update(input=32))
    reject("wrong_phase_affine_offset", clip,
           lambda c: c["phases"][0]["used_affine"].update(B=2))
    reject("wrong_aggregate_affine_denominator", clip,
           lambda c: c["affine"].update(k=3))
    reject("wrong_rho", clip, lambda c: c["rho"].update(num=8))
    reject("wrong_z", clip, lambda c: c["z"].update(den=9))
    reject("wrong_final_endpoint", clip, lambda c: c.update(endpoint=1))
    reject("weaken_only_aggregate_guard", clip,
           lambda c: c.update(guard={"residue": 1, "bits": 2}))
    reject("noncanonical_guard_residue", clip,
           lambda c: c["phases"][0]["phase_guard"].update(residue=37))
    reject("execute_after_first_descent", clip,
           lambda c: (c.update(phase_budget=2),
                      c["phases"].append(deepcopy(synthesize(4, 1)["phases"][0]))))
    reject("zero_budget_false_descent", synthesize(27, 0),
           lambda c: c.update(status="descent", gap_reason=None))
    reject("boolean_target", clip, lambda c: c.update(target=True))

    example_dir = HERE / "examples"
    example_dir.mkdir(exist_ok=True)
    example_records = []
    for filename, certificate in sorted(examples.items()):
        data = encode(certificate)
        (example_dir / filename).write_text(data)
        summary = verify_certificate(json.loads(data))
        summary.pop("phase_shapes")
        example_records.append({"path": f"examples/{filename}",
                                "sha256": hashlib.sha256(data.encode()).hexdigest(),
                                "verification": summary})

    source_hashes = {}
    for name in ("phase_certificates.py", "verify_phases.py", "check_phases.py", "REPORT.md"):
        path = HERE / name
        if path.exists():
            source_hashes[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    receipt = {
        "schema": "retained-maximal-phase-checks-v1",
        "result": "all checks passed",
        "scope": "selected structural controls, exact budget boundaries, and adversarial rejection",
        "production_components_imported": [],
        "purposeful_start_count": len(controls),
        "budget_boundary_certificate_count": checked_count,
        "budget_boundary_status_counts": status_counts,
        "boundary_checks": boundary_checks,
        "reset_1100_checks": reset_checks,
        "target_retention_control": {"start": 27, "last_phase_input": 121,
                                     "endpoint": 91, "status": "gap"},
        "clipping_controls": [{"start": 5, "used_steps": 2, "full_phase_steps": 4,
                               "retained_guard_bits": 5, "endpoint": 4},
                              {"start": 1 << 257, "used_steps": 1,
                               "full_phase_steps": 257, "retained_guard_bits": 258}],
        "adversarial_rejection_count": len(rejections),
        "adversarial_rejections": rejections,
        "guarded_success_lift_checks": lift_checks,
        "explicit_finite_work_bound_checked_on_boundary_controls": True,
        "examples": example_records,
        "source_sha256": source_hashes,
        "no_universal_coverage_claim": True,
        "no_new_contiguous_verification_bound": True,
    }
    receipt_path = HERE / "check_receipt.json"
    receipt_path.write_text(encode(receipt))
    print(json.dumps({"result": receipt["result"],
                      "purposeful_start_count": len(controls),
                      "budget_boundary_certificate_count": checked_count,
                      "adversarial_rejection_count": len(rejections),
                      "stored_example_count": len(examples),
                      "receipt": str(receipt_path)}, sort_keys=True))


if __name__ == "__main__":
    main()
