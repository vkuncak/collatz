#!/usr/bin/env python3
"""Replay this round's four targeted suites and check frozen dependencies.

The aggregate is deterministic. Historical suites and Lean are not replayed.
The parent manifest, not a future edition's growing manifest, fixes the
integrity boundary and avoids circular receipt dependencies.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = "913aeaf033f797d4ae8affca5af1586c51fec18e"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    sys.path.insert(0, str(ROOT / "tools"))
    from repository_paths import RepositoryPaths
    paths = RepositoryPaths(ROOT)
    old = json.loads(subprocess.check_output(
        ["git", "show", BASE + ":research_report/source_manifest.json"], cwd=ROOT))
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

    suites = {}
    for directory in ("source", "cover", "occupation", "arithmetic"):
        drivers = sorted((HERE / directory).glob("verify_*.py"))
        assert len(drivers) == 1, (directory, drivers)
        result = subprocess.run([sys.executable, str(drivers[0])], cwd=ROOT,
                                capture_output=True, text=True)
        if result.returncode:
            sys.stderr.write(result.stdout + result.stderr)
            raise RuntimeError("Suite failed: " + directory)
        receipt_path = HERE / directory / "validation.json"
        receipt = json.loads(receipt_path.read_text())
        assert receipt["status"] == "passed", directory
        assert receipt["assertions"] == sum(receipt["categories"].values()), directory
        for relative, expected in receipt["sha256"].items():
            assert sha(ROOT / relative) == expected, (directory, relative)
        suites[directory] = {"driver": str(drivers[0].relative_to(ROOT)),
                             "receipt": str(receipt_path.relative_to(ROOT)),
                             "assertions": receipt["assertions"],
                             "categories": receipt["categories"],
                             "receipt_sha256": sha(receipt_path)}

    artifact_paths = sorted(p for p in HERE.rglob("*") if p.is_file()
                            and p.suffix in (".md", ".py", ".tex", ".json")
                            and p != HERE / "validation.json")
    receipt = {
        "schema_version": 1, "status": "passed", "date": "2026-12-08",
        "branch_base": BASE,
        "component": str(HERE.relative_to(ROOT)),
        "finite_assertions": {name: suite["assertions"] for name, suite in suites.items()},
        "total_finite_assertions": sum(suite["assertions"] for suite in suites.values()),
        "suites": suites,
        "prior_frozen_source_hashes_verified": len(old["sources_sha256"]),
        "historical_formal_artifact_hashes_verified": formal_count,
        "historical_recorded_public_declarations": declarations,
        "sha256": {str(p.relative_to(ROOT)): sha(p) for p in artifact_paths},
        "scope": {
            "ordinary_uniform_proofs_separate_from_controls": True,
            "parallel_internal_mathematical_reviews_recorded": True,
            "external_peer_review_claimed": False,
            "source_sensitive_growing_shallow_free_window_proved": True,
            "bounded_ramp_formal_obstruction_proved": True,
            "normalized_source_carry_identity_proved": True,
            "conditional_carry_and_occupation_transfer_proved": True,
            "intrinsic_rank_and_coset_escape_proved": True,
            "source_carry_upper_bound_proved": False,
            "uniform_central_band_exclusion_proved": False,
            "universal_coefficient_crossing_proved": False,
            "historical_research_suites_replayed": False,
            "lean_replayed": False,
            "nonbase_actual_full_trajectory_materialized": False,
            "duplicate_reruns_counted_again": False,
        },
        "limitations": [
            "The actual shallow-free window is o(m); it does not contradict required linear occupation.",
            "The bounded ramp is formal; full prescribed-source congruence and terminal integrality are not asserted.",
            "Carry growth and arithmetic escape give targets or necessary conditions, not their contrary source estimates.",
            "Inherited Yu, Rhin, and Beukers--Schlickewei inputs are not proved by these finite checks.",
        ],
    }
    (HERE / "validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": "passed", "finite_assertions": receipt["finite_assertions"],
                      "total_finite_assertions": receipt["total_finite_assertions"],
                      "frozen_sources": len(old["sources_sha256"]),
                      "formal_artifact_hashes": formal_count}, indent=2))


if __name__ == "__main__":
    main()
