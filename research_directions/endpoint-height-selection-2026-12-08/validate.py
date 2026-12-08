#!/usr/bin/env python3
"""Replay this checkpoint's exact controls and verify frozen inputs.

The uniform mathematical claims have separate ordinary proofs. This driver
does not replay historical research or Lean, and does not prove Collatz.
"""
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = "e4ab65c2c398290a80af00d5bc20d95e92cc721f"
PARENT_MATH = "7a4acf164a739e90bd93ccad589becfc690bde44"
PARENT_DIR = "research_directions/precision-constrained-lattice-2026-12-08"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def bind(record):
    for relative, expected in record["sha256"].items():
        assert digest(ROOT / relative) == expected, relative
    return len(record["sha256"])


def replay(driver, receipt):
    before = receipt.read_bytes()
    run = subprocess.run([sys.executable, str(driver)], cwd=ROOT,
                         capture_output=True, text=True)
    assert run.returncode == 0, (driver.name, run.stdout, run.stderr)
    assert before == receipt.read_bytes(), ("receipt changed", receipt.name)
    record = json.loads(before)
    assert record["status"] == "passed"
    assert record["assertions"] == sum(record["categories"].values())
    return record


def main():
    sys.path.insert(0, str(ROOT / "tools"))
    from repository_paths import RepositoryPaths
    paths = RepositoryPaths(ROOT)
    old = json.loads(subprocess.check_output(
        ["git", "show", PARENT + ":research_report/source_manifest.json"], cwd=ROOT))
    assert len(old["sources_sha256"]) == 1010
    for relative, expected in old["sources_sha256"].items():
        paths.check_sha256(relative, expected)

    parent_names = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", PARENT_MATH, PARENT_DIR],
        cwd=ROOT, text=True).splitlines()
    assert len(parent_names) == 30
    for relative in parent_names:
        committed = subprocess.check_output(
            ["git", "show", PARENT_MATH + ":" + relative], cwd=ROOT)
        assert (ROOT / relative).read_bytes() == committed, relative

    suites = {}
    for label, driver, receipt, expected_count in (
        ("endpoint_arithmetic", "arithmetic/verify_endpoint_height.py",
         "arithmetic/validation.json", 3947),
        ("candidate_height", "strategy/verify_central_band.py",
         "strategy/validation.json", 483),
        ("full_exposure", "dynamics/verify_full_exposure.py",
         "dynamics/validation.json", 4218),
    ):
        record = replay(HERE / driver, HERE / receipt)
        assert record["assertions"] == expected_count
        suites[label] = {
            "driver": str((HERE / driver).relative_to(ROOT)),
            "receipt": str((HERE / receipt).relative_to(ROOT)),
            "receipt_sha256": digest(HERE / receipt),
            "assertions": record["assertions"], "categories": record["categories"],
            "bound_input_count": bind(record), "receipt_unchanged_by_rerun": True,
        }

    reviews = {}
    for label in ("arithmetic", "global"):
        driver = HERE / "review" / ("verify_" + label + "_review.py")
        controls_path = HERE / "review" / (label + "_controls.json")
        review_path = HERE / "review" / (label + "_review.json")
        controls = replay(driver, controls_path)
        record = json.loads(review_path.read_text())
        assert record["status"] == "accepted_with_stated_hypotheses"
        assert record["independent_assertions"] == controls["assertions"]
        reviews[label] = {
            "receipt": str(review_path.relative_to(ROOT)),
            "receipt_sha256": digest(review_path),
            "bound_input_count": bind(record),
            "separate_review_controls": controls["assertions"],
            "controls_receipt_unchanged_by_rerun": True,
        }
    links = 0
    for path in HERE.rglob("*.md"):
        content = re.sub(r"(```|~~~).*?\1", "", path.read_text(), flags=re.S)
        for link in re.findall(r"\[[^]]*\]\(([^)]+)\)", content):
            if re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", link) or link.startswith("#"):
                continue
            destination = (path.parent / link.split("#", 1)[0]).resolve()
            assert destination == HERE / "validation.json" or destination.exists(), (path, link)
            links += 1

    artifacts = sorted(path for path in HERE.rglob("*") if path.is_file()
                       and path.suffix in (".md", ".py", ".tex", ".json")
                       and path != HERE / "validation.json")
    result = {
        "schema_version": 1, "status": "passed", "date": "2026-12-08",
        "branch": "research/endpoint-height-selection-2026-12-08",
        "branch_base": PARENT, "parent_pr": 39,
        "parent_research_snapshot": PARENT_MATH,
        "prior_report_integration": PARENT, "component": str(HERE.relative_to(ROOT)),
        "finite_assertions": {key: value["assertions"] for key, value in suites.items()},
        "total_finite_assertions": sum(value["assertions"] for value in suites.values()),
        "separate_independent_review_controls": sum(
            value["separate_review_controls"] for value in reviews.values()),
        "suites": suites, "reviews": reviews,
        "prior_frozen_source_hashes_verified": 1010,
        "frozen_parent_component_sha256": {name: digest(ROOT / name) for name in parent_names},
        "local_markdown_links_checked": links,
        "sha256": {str(path.relative_to(ROOT)): digest(path) for path in artifacts},
        "scope": {
            "uniform_ordinary_proofs_separate_from_finite_controls": True,
            "full_exposure_conditional_weight_and_count_criteria_proved": True,
            "full_actual_survivor_guards_explicit": True,
            "old_cut_and_weights_unchanged": True,
            "true_final_truncation_retained": True,
            "terminal_precision_extension_and_capped_certificate_proved": True,
            "endpoint_lift_invariance_after_odd_reduction_proved": True,
            "single_terminal_and_recentering_height_lower_bounds_proved": True,
            "alternative_candidate_ratio_height_bound_proved": True,
            "terminal_anchor_counts_and_late_nonvanishing_proved": True,
            "incoming_state_correction_and_distinct_jump_identity_proved": True,
            "candidate_labels_claimed_actual": False,
            "heavy_charge_forces_small_pair_proved": False,
            "source_weight_or_count_upper_bound_proved": False,
            "unrestricted_endpoint_exclusion_proved": False,
            "universal_coverage_proved": False, "collatz_conjecture_proved": False,
            "new_deep_external_theorem_imported": False,
            "fresh_external_primary_source_inspection_claimed": False,
            "nonbase_full_source_materialized": False,
            "historical_suites_replayed": False, "parent_research_suites_replayed": False,
            "lean_replayed": False, "external_peer_review_claimed": False,
            "duplicate_reruns_counted_again": False,
            "new_pdf_compiled_by_this_mathematical_component": False,
            "further_endpoint_optimization_paused_by_latest_user_direction": True,
            "project_main_search_now_smaller_mergers_inside_20_mod_27": True,
        },
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "status": "passed", "primary_controls": result["total_finite_assertions"],
        "separate_review_controls": result["separate_independent_review_controls"],
        "review_bindings": sum(value["bound_input_count"] for value in reviews.values()),
        "prior_report_sources": 1010, "frozen_parent_files": len(parent_names),
        "component_files_including_receipt": len(artifacts) + 1,
    }, indent=2))


if __name__ == "__main__":
    main()
