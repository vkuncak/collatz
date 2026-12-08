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
PARENT = "0e3e9c06777035cccd206d6218cc34d20705dec0"
PARENT_MATH = "cba54f8743c93f79a779454a1b716afacc4784ce"
PARENT_DIR = "research_directions/source-cofactor-relations-2026-12-08"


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
    assert len(old["sources_sha256"]) == 980
    for relative, expected in old["sources_sha256"].items():
        paths.check_sha256(relative, expected)

    parent_names = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", PARENT_MATH, PARENT_DIR],
        cwd=ROOT, text=True).splitlines()
    assert len(parent_names) == 32
    for relative in parent_names:
        committed = subprocess.check_output(
            ["git", "show", PARENT_MATH + ":" + relative], cwd=ROOT)
        assert (ROOT / relative).read_bytes() == committed, relative

    suites = {}
    for label, driver, receipt, expected_count in (
        ("precision_lattice", "arithmetic/verify_precision_lattice.py",
         "arithmetic/validation.json", 12852),
        ("odd_geometry", "geometry/verify_odd_selection.py",
         "geometry/validation.json", 2224),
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
    for label in ("lattice", "geometry", "global"):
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
    manual_path = HERE / "review/source_divisor_review.json"
    manual = json.loads(manual_path.read_text())
    assert manual["status"] == "accepted_with_stated_hypotheses"
    assert manual["independent_assertions"] == 0
    reviews["source_divisor"] = {
        "receipt": str(manual_path.relative_to(ROOT)),
        "receipt_sha256": digest(manual_path), "bound_input_count": bind(manual),
        "separate_review_controls": 0,
        "kind": "Independent ordinary proof review, without new finite controls.",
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
        "branch": "research/precision-constrained-lattice-2026-12-08",
        "branch_base": PARENT, "parent_pr": 38,
        "parent_research_snapshot": PARENT_MATH,
        "prior_report_integration": PARENT, "component": str(HERE.relative_to(ROOT)),
        "finite_assertions": {key: value["assertions"] for key, value in suites.items()},
        "total_finite_assertions": sum(value["assertions"] for value in suites.values()),
        "separate_independent_review_controls": sum(
            value["separate_review_controls"] for value in reviews.values()),
        "suites": suites, "reviews": reviews,
        "prior_frozen_source_hashes_verified": 980,
        "frozen_parent_component_sha256": {name: digest(ROOT / name) for name in parent_names},
        "local_markdown_links_checked": links,
        "sha256": {str(path.relative_to(ROOT)): digest(path) for path in artifacts},
        "scope": {
            "uniform_ordinary_proofs_separate_from_finite_controls": True,
            "precision_constrained_lattice_equality_proved": True,
            "four_row_constructive_generation_proved": True,
            "odd_factor_saturation_and_height_equivalence_proved": True,
            "sharp_universal_odd_residue_norm_proved": True,
            "pigeonhole_parity_and_source_cut_nonvanishing_proved": True,
            "heavy_violation_has_eligible_anchors_proved": True,
            "direct_pair_certificate_with_explicit_cap_proved": True,
            "fixed_odd_source_divisor_and_scoped_capacity_limitation_proved": True,
            "generic_geometry_excludes_all_source_specific_improvements": False,
            "heavy_charge_forces_small_pair_proved": False,
            "source_weight_or_count_upper_bound_proved": False,
            "general_source_high_bit_forcing_proved": False,
            "unrestricted_endpoint_exclusion_proved": False,
            "universal_coverage_proved": False, "collatz_conjecture_proved": False,
            "new_deep_external_theorem_imported": False,
            "fresh_external_primary_source_inspection_claimed": False,
            "nonbase_full_source_materialized": False,
            "historical_suites_replayed": False, "parent_research_suites_replayed": False,
            "lean_replayed": False, "external_peer_review_claimed": False,
            "duplicate_reruns_counted_again": False,
            "new_pdf_compiled_by_this_mathematical_component": False,
        },
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "status": "passed", "primary_controls": result["total_finite_assertions"],
        "separate_review_controls": result["separate_independent_review_controls"],
        "review_bindings": sum(value["bound_input_count"] for value in reviews.values()),
        "prior_report_sources": 980, "frozen_parent_files": len(parent_names),
        "component_files_including_receipt": len(artifacts) + 1,
    }, indent=2))


if __name__ == "__main__":
    main()
