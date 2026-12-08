#!/usr/bin/env python3
"""Reproduce the recursive checkpoint without changing its frozen report parent."""
from hashlib import sha256
from pathlib import Path
import io
import json
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = "77fb8e8bf4b5afd451cbbc730577e7c3199c565e"
FROZEN = "research_directions/sufficient-set-residuals-2026-12-08"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def bind(record):
    for relative, expected in record["sha256"].items():
        assert digest(ROOT / relative) == expected, relative
    return len(record["sha256"])


def replay(driver, receipts):
    before = {name: (HERE / name).read_bytes() for name in receipts}
    run = subprocess.run([sys.executable, str(HERE / driver)], cwd=ROOT,
                         capture_output=True, text=True)
    assert run.returncode == 0, (driver, run.stdout, run.stderr)
    for name, data in before.items():
        assert (HERE / name).read_bytes() == data, ("receipt changed", name)
    return {name: json.loads(data) for name, data in before.items()}


def frozen_tree(prefix, compare_current=True):
    names = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", PARENT, prefix],
        cwd=ROOT, text=True).splitlines()
    batch = "".join(PARENT + ":" + p + "\n" for p in names).encode()
    stream = io.BytesIO(subprocess.check_output(
        ["git", "cat-file", "--batch"], input=batch, cwd=ROOT))
    for relative in names:
        header = stream.readline().decode().split()
        assert len(header) == 3 and header[1] == "blob", (relative, header)
        data = stream.read(int(header[2]))
        assert stream.read(1) == b"\n"
        if compare_current:
            assert data == (ROOT / relative).read_bytes(), relative
    assert not stream.read()
    return names


def main():
    sys.path.insert(0, str(ROOT / "tools"))
    from repository_paths import RepositoryPaths
    paths = RepositoryPaths(ROOT)
    old = json.loads(subprocess.check_output(
        ["git", "show", PARENT + ":research_report/source_manifest.json"], cwd=ROOT))
    assert len(old["sources_sha256"]) == 1107
    for relative, expected in old["sources_sha256"].items():
        paths.check_sha256(relative, expected)
    parent_files = frozen_tree(FROZEN)
    assert len(parent_files) == 28
    report_files = frozen_tree("research_report", compare_current=False)
    parent_pdf = subprocess.check_output(
        ["git", "show", PARENT + ":research_report/collatz_ordinal_report.pdf"], cwd=ROOT)

    suites = {}
    for label, driver in (("arithmetic", "verify_recursive_prefix.py"),
                          ("global", "verify_source_coverage.py")):
        receipt_path = label + "/validation.json"
        receipt = replay(label + "/" + driver, [receipt_path])[receipt_path]
        assert receipt["status"] == "passed"
        assert receipt["assertions"] == sum(receipt["categories"].values())
        assert receipt["assertions"] == {"arithmetic": 353, "global": 251}[label]
        suites[label] = {"assertions": receipt["assertions"],
                         "categories": receipt["categories"],
                         "receipt_sha256": digest(HERE / receipt_path),
                         "bound_input_count": bind(receipt),
                         "receipt_stable_on_replay": True}

    co_names = ["review/recursive_prefix_controls.json", "review/recursive_prefix_review.json"]
    co = replay("review/verify_recursive_prefix_review.py", co_names)
    co_controls, co_review = (co[n] for n in co_names)
    assert co_controls["status"] == "passed"
    assert co_review["status"] == "accepted_with_stated_hypotheses"
    assert co_controls["assertions"] == sum(co_controls["categories"].values()) == 5188
    assert co_review["co_developer_assertions"] == 5188
    assert co_review["author_independent_assertions"] == 0
    assert co_review["reviewed_full_new_arithmetic_proof"] is True

    independent_names = ["review/global_controls.json", "review/global_review.json"]
    independent = replay("review/verify_global_review.py", independent_names)
    controls, review = (independent[n] for n in independent_names)
    assert controls["status"] == "passed"
    assert review["status"] == "accepted_with_stated_hypotheses"
    assert controls["assertions"] == sum(controls["categories"].values())
    assert review["independent_assertions"] == controls["assertions"]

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
    assert len(artifacts) == 19, len(artifacts)
    for p in artifacts:
        data = p.read_bytes()
        assert not any(v < 9 or 13 < v < 32 for v in data), p
        assert not re.search(rb"github_pat_[A-Za-z0-9_]{20,}|gh[pousr]_[A-Za-z0-9]{20,}", data), p

    result = {
        "schema_version": 1, "status": "passed", "date": "2026-12-08",
        "branch": "research/recursive-sufficient-set-2026-12-08",
        "branch_base": PARENT, "parent_pr": 42,
        "component": str(HERE.relative_to(ROOT)),
        "finite_assertions": {k: v["assertions"] for k, v in suites.items()},
        "total_finite_assertions": sum(v["assertions"] for v in suites.values()),
        "separate_co_developer_reconstruction_controls": co_controls["assertions"],
        "separate_independent_review_controls": controls["assertions"],
        "suites": suites,
        "reviews": {
            "recursive_prefix": {"kind": "co-developer reconstruction and full-proof audit",
                "controls": co_controls["assertions"], "bound_input_count": bind(co_review),
                "receipt_sha256": digest(HERE / co_names[1]), "stable_on_replay": True},
            "global": {"kind": "separate author-independent source-coverage review",
                "controls": controls["assertions"], "bound_input_count": bind(review),
                "receipt_sha256": digest(HERE / independent_names[1]), "stable_on_replay": True}},
        "prior_frozen_source_hashes_verified": 1107,
        "frozen_parent_component_files": len(parent_files),
        "prior_report_snapshot_bound": PARENT,
        "prior_report_committed_files_bound": len(report_files),
        "current_report_tree_compared_by_mathematical_checker": False,
        "prior_report_pdf_sha256": sha256(parent_pdf).hexdigest(),
        "local_markdown_links_checked": links,
        "sha256": {str(p.relative_to(ROOT)): digest(p) for p in artifacts},
        "scope": {
            "ordinary_uniform_proofs_separate_from_finite_controls": True,
            "new_full_recursive_family_proof": True,
            "selected_classes_intersect_every_finite_binary_prefix": True,
            "individual_source_full_eligible_family_test_proved": True,
            "canonical_run_subfamily_substituted_in_collapse": False,
            "entire_exact_annulus_17_missed_by_this_constructor": True,
            "all_smaller_S_mergers_on_annulus_17_excluded": False,
            "finite_base_direct_ancestor_only_closure_ruled_out": True,
            "universal_smaller_S_merger_coverage_proved": False,
            "collatz_conjecture_proved": False,
            "co_developer_controls_counted_as_author_independent": False,
            "new_results_in_prior_484_page_report": False,
            "historical_research_suites_replayed": False,
            "lean_replayed": False, "external_peer_review_claimed": False,
            "new_deep_external_input": False, "duplicate_runs_recounted": False}}
    (HERE / "validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "primary_controls": result["total_finite_assertions"],
        "co_developer_controls": co_controls["assertions"],
        "independent_controls": controls["assertions"],
        "review_bindings": bind(co_review) + bind(review),
        "prior_sources": 1107, "parent_report_files_bound": len(report_files),
        "component_files": len(artifacts) + 1}, indent=2))


if __name__ == "__main__":
    main()
