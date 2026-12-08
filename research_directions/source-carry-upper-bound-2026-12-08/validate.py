#!/usr/bin/env python3
"""Run this round's exact controls and preserve the parent evidence boundary.

Uniform mathematics is in the written proofs. This driver does not run
historical suites, construct a nonbase full source, or replay Lean.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = "d0f5c28f4d1c4d38492347faa4603fc5eb983255"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    sys.path.insert(0, str(ROOT / "tools"))
    from repository_paths import RepositoryPaths
    paths = RepositoryPaths(ROOT)
    old = json.loads(subprocess.check_output(
        ["git", "show", BASE + ":research_report/source_manifest.json"], cwd=ROOT))
    assert len(old["sources_sha256"]) == 796
    for relative, expected in old["sources_sha256"].items():
        paths.check_sha256(relative, expected)
    formal_count = declarations = 0
    for relative in old["formal_receipts"]:
        receipt = json.loads(paths.resolve(relative).read_text())
        assert receipt["status"] == "passed", relative
        declarations += receipt["public_declarations_audited"]
        for name, expected in receipt["sha256"].items():
            paths.check_sha256((Path(relative).parent / name).as_posix(), expected)
            formal_count += 1
    assert formal_count == 188 and declarations == 464

    suite_paths = {
        "dynamics": ("dynamics/verify_early_carry.py", "dynamics/validation.json"),
        "precision": ("precision/verify_precision.py", "precision/validation.json"),
        "arithmetic": ("arithmetic/verify_adjacent_cofactors.py", "arithmetic/validation.json"),
        "transfer": ("verify_transfer.py", "transfer_validation.json"),
    }
    suites = {}
    for name, (driver, record) in suite_paths.items():
        result = subprocess.run([sys.executable, str(HERE / driver)], cwd=ROOT,
                                capture_output=True, text=True)
        if result.returncode:
            sys.stderr.write(result.stdout + result.stderr)
            raise RuntimeError("Suite failed: " + name)
        receipt_path = HERE / record
        receipt = json.loads(receipt_path.read_text())
        assert receipt["status"] == "passed", name
        assert receipt["assertions"] == sum(receipt["categories"].values()), name
        for relative, expected in receipt["sha256"].items():
            assert sha(ROOT / relative) == expected, (name, relative)
        suites[name] = {
            "driver": str((HERE / driver).relative_to(ROOT)),
            "receipt": str(receipt_path.relative_to(ROOT)),
            "assertions": receipt["assertions"], "categories": receipt["categories"],
            "receipt_sha256": sha(receipt_path),
        }

    artifacts = sorted(p for p in HERE.rglob("*") if p.is_file()
                       and p.suffix in (".md", ".py", ".tex", ".json")
                       and p != HERE / "validation.json")
    receipt = {
        "schema_version": 1, "status": "passed", "date": "2026-12-08",
        "branch_base": BASE, "component": str(HERE.relative_to(ROOT)),
        "finite_assertions": {name: record["assertions"] for name, record in suites.items()},
        "total_finite_assertions": sum(record["assertions"] for record in suites.values()),
        "suites": suites,
        "prior_frozen_source_hashes_verified": len(old["sources_sha256"]),
        "historical_formal_artifact_hashes_verified": formal_count,
        "historical_recorded_public_declarations": declarations,
        "sha256": {str(p.relative_to(ROOT)): sha(p) for p in artifacts},
        "scope": {
            "ordinary_uniform_proofs_separate_from_controls": True,
            "independent_internal_assistant_reviews_recorded": True,
            "actual_early_exponentially_small_total_carry_proved": True,
            "actual_adaptive_stopped_carry_upper_bound_proved": True,
            "source_residue_decoder_and_terminal_bit_proved": True,
            "full_cut_upper_estimate_with_insufficient_slope_proved": True,
            "full_endpoint_upper_estimate_with_insufficient_slope_proved": True,
            "conditional_adjacent_cofactor_upper_certificate_proved": True,
            "uniform_source_upper_bound_m_over_60_proved": False,
            "required_adjacent_cofactor_source_coverage_proved": False,
            "uniform_central_band_exclusion_proved": False,
            "new_nonbase_actual_descent_proved": False,
            "universal_coefficient_crossing_proved": False,
            "universal_coverage_proved": False,
            "external_peer_review_claimed": False,
            "historical_research_suites_replayed": False,
            "lean_replayed": False,
            "nonbase_actual_full_trajectory_materialized": False,
            "nonbase_finite_modular_prefix_controls": True,
            "duplicate_reruns_counted_again": False,
        },
        "limitations": [
            "The uniform early window has length o(m), not a proved positive fraction of the full cut.",
            "The adaptive stopping prefix is before the cut; the later actual carry is not bounded by its early budget.",
            "The propagated and full-endpoint upper estimates remain above the sufficient contradiction threshold.",
            "Adjacent-cofactor coverage is an unproved arithmetic premise, not a consequence of the additive recurrence.",
            "Fixed-precision residue counts do not give a moving-horizon bound for one ordinary parameter.",
            "Inherited Yu, rotation, and Beukers--Schlickewei estimates are not proved by finite controls.",
        ],
    }
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "finite_assertions": receipt["finite_assertions"],
                      "total_finite_assertions": receipt["total_finite_assertions"],
                      "frozen_sources": len(old["sources_sha256"]),
                      "formal_artifact_hashes": formal_count}, indent=2))


if __name__ == "__main__":
    main()
