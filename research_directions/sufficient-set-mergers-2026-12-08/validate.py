#!/usr/bin/env python3
"""Reproduce this sufficient-set checkpoint and preserve its frozen inputs."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = "b2d61acb1f47265f2baf3d47b491ecb544c8ed94"
REPORT_PARENT = "e4ab65c2c398290a80af00d5bc20d95e92cc721f"
ENDPOINT = "research_directions/endpoint-height-selection-2026-12-08"
PRIMARY = {
    "global": ("verify_global_bridge.py", 88),
    "arithmetic": ("verify_dyadic_run_family.py", 1421),
    "expanding": ("verify_expanding_returns.py", 6825),
    "ascent": ("verify_long_ascent.py", 626),
}
REVIEWS = {"global": ("global_review_controls.json", 246),
           "arithmetic": ("arithmetic_controls.json", 238),
           "expanding": ("expanding_controls.json", 165),
           "ascent": ("ascent_controls.json", 323)}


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
    assert run.returncode == 0, (driver, run.stdout, run.stderr)
    assert receipt.read_bytes() == before, ("receipt changed", receipt)
    record = json.loads(before)
    assert record["status"] == "passed"
    assert record["assertions"] == sum(record["categories"].values())
    return record


def primary(label):
    driver, expected = PRIMARY[label]
    folder = HERE / label
    record = replay(folder / driver, folder / "validation.json")
    assert record["assertions"] == expected
    return label, {"driver": str((folder / driver).relative_to(ROOT)),
                   "receipt": str((folder / "validation.json").relative_to(ROOT)),
                   "receipt_sha256": digest(folder / "validation.json"),
                   "assertions": expected, "categories": record["categories"],
                   "bound_input_count": bind(record), "receipt_stable_on_replay": True}


def review(label):
    controls_name, expected = REVIEWS[label]
    folder = HERE / "review"
    controls = replay(folder / ("verify_" + label + "_review.py"), folder / controls_name)
    record_path = folder / (label + "_review.json")
    record = json.loads(record_path.read_text())
    assert record["status"] == "accepted_with_stated_hypotheses"
    assert record["independent_assertions"] == controls["assertions"] == expected
    return label, {"receipt": str(record_path.relative_to(ROOT)),
                   "receipt_sha256": digest(record_path),
                   "separate_review_controls": expected,
                   "bound_input_count": bind(record), "controls_stable_on_replay": True}


def main():
    sys.path.insert(0, str(ROOT / "tools"))
    from repository_paths import RepositoryPaths
    paths = RepositoryPaths(ROOT)
    old = json.loads(subprocess.check_output(
        ["git", "show", REPORT_PARENT + ":research_report/source_manifest.json"], cwd=ROOT))
    assert len(old["sources_sha256"]) == 1010
    for relative, expected in old["sources_sha256"].items():
        paths.check_sha256(relative, expected)
    endpoint_names = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", PARENT, ENDPOINT], cwd=ROOT,
        text=True).splitlines()
    assert len(endpoint_names) == 28
    for relative in endpoint_names:
        committed = subprocess.check_output(["git", "show", PARENT + ":" + relative], cwd=ROOT)
        assert committed == (ROOT / relative).read_bytes(), relative
    with ThreadPoolExecutor(max_workers=4) as pool:
        suites = dict(pool.map(primary, PRIMARY))
    with ThreadPoolExecutor(max_workers=4) as pool:
        reviews = dict(pool.map(review, REVIEWS))
    links = 0
    for path in HERE.rglob("*.md"):
        content = re.sub(r"(```|~~~).*?\1", "", path.read_text(), flags=re.S)
        for link in re.findall(r"\[[^]]*\]\(([^)]+)\)", content):
            if re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", link) or link.startswith("#"):
                continue
            destination = (path.parent / link.split("#", 1)[0]).resolve()
            assert destination == HERE / "validation.json" or destination.exists(), (path, link)
            links += 1
    artifacts = sorted(p for p in HERE.rglob("*") if p.is_file()
                       and p.suffix in (".py", ".md", ".tex", ".json")
                       and p != HERE / "validation.json")
    assert len(artifacts) == 40, len(artifacts)
    for p in artifacts:
        data = p.read_bytes()
        assert not any(v < 9 or 13 < v < 32 for v in data), p
        assert b"github_pat_" not in data or p.name == "validate.py", p
    result = {
        "schema_version": 1, "status": "passed", "date": "2026-12-08",
        "branch": "research/sufficient-set-mergers-2026-12-08",
        "branch_base": PARENT, "parent_pr": 40, "prior_report_integration": REPORT_PARENT,
        "component": str(HERE.relative_to(ROOT)),
        "finite_assertions": {key: value["assertions"] for key, value in suites.items()},
        "total_finite_assertions": sum(value["assertions"] for value in suites.values()),
        "separate_independent_review_controls": sum(
            value["separate_review_controls"] for value in reviews.values()),
        "suites": suites, "reviews": reviews,
        "prior_frozen_source_hashes_verified": 1010,
        "frozen_endpoint_component_sha256": {p: digest(ROOT / p) for p in endpoint_names},
        "local_markdown_links_checked": links,
        "sha256": {str(p.relative_to(ROOT)): digest(p) for p in artifacts},
        "scope": {
            "uniform_ordinary_proofs_separate_from_finite_controls": True,
            "primary_monks_statement_and_scope_audited": True,
            "known_hitting_theorem_independently_reconstructed": True,
            "global_same_set_induction_conditional": True,
            "unbounded_one_run_family_and_one_sixth_density_proved": True,
            "every_fixed_repeat_cylinder_intersects_one_run_family_proved": True,
            "five_expanding_endpoint_families_coefficientwise_proved": True,
            "common_remaining_class_explicit_at_every_repeat_depth": True,
            "finite_inverse_search_extrapolated": False,
            "long_ascent_relative_deadline_proved": False,
            "uniform_growth_ambient_transfer_obstruction_proved": True,
            "all_progression_methods_ruled_out": False,
            "whole_inselmann_paper_audited": False,
            "universal_smaller_S_merger_coverage_proved": False,
            "collatz_conjecture_proved": False,
            "historical_research_suites_replayed": False,
            "lean_replayed": False,
            "external_peer_review_claimed": False,
            "duplicate_reruns_counted_again": False,
            "primary_source_retrieval_or_visual_audit_repeated_by_this_driver": False,
            "new_pdf_compiled_by_this_mathematical_component": False,
        },
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "primary_controls": result["total_finite_assertions"],
                      "separate_review_controls": result["separate_independent_review_controls"],
                      "review_bindings": sum(v["bound_input_count"] for v in reviews.values()),
                      "prior_report_sources": 1010, "frozen_endpoint_files": 28,
                      "component_files": len(artifacts) + 1}, indent=2))


if __name__ == "__main__":
    main()
