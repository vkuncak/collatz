#!/usr/bin/env python3
"""Reproduce the residual checkpoint while preserving its sufficient-set parent."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = "cf12e99a0c3d66a4ac6e58bccc695c7a2d9aad0f"
REPORT_PARENT = "cf12e99a0c3d66a4ac6e58bccc695c7a2d9aad0f"
ENDPOINT = "research_directions/sufficient-set-mergers-2026-12-08"
PRIMARY = {
    "arithmetic": ("verify_residual_inverse.py", 1266),
    "dynamics": ("verify_post_exit_returns.py", 18188),
}
REVIEWS = {"arithmetic": ("arithmetic_controls.json", 462),
           "dynamics": ("dynamics_controls.json", 215),
           "global": ("global_controls.json", 137)}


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
    controls = replay(folder / ("global_review.py" if label == "global" else "verify_" + label + "_review.py"), folder / controls_name)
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
    assert len(old["sources_sha256"]) == 1079
    for relative, expected in old["sources_sha256"].items():
        paths.check_sha256(relative, expected)
    endpoint_names = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", PARENT, ENDPOINT], cwd=ROOT,
        text=True).splitlines()
    assert len(endpoint_names) == 41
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
    assert len(artifacts) == 27, len(artifacts)
    for p in artifacts:
        data = p.read_bytes()
        assert not any(v < 9 or 13 < v < 32 for v in data), p
        assert b"github_pat_" not in data or p.name == "validate.py", p
    result = {
        "schema_version": 1, "status": "passed", "date": "2026-12-08",
        "branch": "research/sufficient-set-residuals-2026-12-08",
        "branch_base": PARENT, "parent_pr": 41, "prior_report_integration": REPORT_PARENT,
        "component": str(HERE.relative_to(ROOT)),
        "finite_assertions": {key: value["assertions"] for key, value in suites.items()},
        "total_finite_assertions": sum(value["assertions"] for value in suites.values()),
        "separate_independent_review_controls": sum(
            value["separate_review_controls"] for value in reviews.values()),
        "suites": suites, "reviews": reviews,
        "prior_frozen_source_hashes_verified": 1079,
        "frozen_sufficient_set_component_sha256": {p: digest(ROOT / p) for p in endpoint_names},
        "local_markdown_links_checked": links,
        "sha256": {str(p.relative_to(ROOT)): digest(p) for p in artifacts},
        "scope": {'uniform_ordinary_proofs_separate_from_finite_controls': True,
         'direct_ancestor_odd_depth_obstruction_proved': True,
         'finite_direct_word_list_global_coverage_ruled_out': True,
         'arbitrary_two_arm_mergers_ruled_out': False,
         'unbounded_residual_inverse_family_proved': True,
         'all_exit_words_have_descending_refinements': True,
         'whole_exit_class_coverage_proved': False,
         'remaining_arm_length_lower_bound_scope_retained': True,
         'common_remaining_class_and_finite_no_descent_prefix_proved': True,
         'no_descent_prefix_claimed_nonconvergent': False,
         'late_recursive_candidate_in_bound_theorem_set': False,
         'late_recursive_candidate_used_in_current_proofs': False,
         'universal_smaller_S_merger_coverage_proved': False,
         'collatz_conjecture_proved': False,
         'fresh_external_primary_source_inspection_claimed': False,
         'historical_research_suites_replayed': False,
         'lean_replayed': False,
         'external_peer_review_claimed': False,
         'duplicate_reruns_counted_again': False,
         'new_pdf_compiled_by_this_mathematical_component': False},
    }
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "primary_controls": result["total_finite_assertions"],
                      "separate_review_controls": result["separate_independent_review_controls"],
                      "review_bindings": sum(v["bound_input_count"] for v in reviews.values()),
                      "prior_report_sources": 1079, "frozen_sufficient_set_files": 41,
                      "component_files": len(artifacts) + 1}, indent=2))


if __name__ == "__main__":
    main()
