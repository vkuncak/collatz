#!/usr/bin/env python3
"""Check archived bytes and historical receipt bindings without replaying them."""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path, PurePosixPath
import json
import sys

from repository_paths import RepositoryPaths, load_json, sha256


ROOT = Path(__file__).resolve().parents[1]


def audit(paths: RepositoryPaths, *, against_git: bool = True) -> dict:
    archive = paths.verify_relocations(against_git=against_git)
    counts = Counter()
    primary_counts = Counter()
    receipts = []
    original_archive_identifiers = []
    directories = ["verification"] + [f"verification_cycle{i}" for i in range(2, 13)]

    def binding(logical: str, expected: str, category: str, *, primary: bool = False):
        paths.check_sha256(logical, expected)
        counts[category] += 1
        if primary:
            primary_counts[category] += 1

    for directory in directories:
        logical_files = sorted(
            logical for logical in paths.files
            if PurePosixPath(logical).parent.as_posix() == directory
            and logical.endswith(".json")
        )
        required = f"{directory}/python_receipt.json"
        if required not in logical_files:
            raise ValueError(f"Missing archived Python receipt: {required}")
        for logical in logical_files:
            # verify_relocations checked every receipt's raw bytes before parsing.
            record = load_json(paths.resolve(logical))
            if "status" in record and record["status"] != "passed":
                raise ValueError(f"Historical receipt did not record success: {logical}")
            primary = PurePosixPath(logical).name == "python_receipt.json"
            for field in ("source_sha256", "result_sha256", "sha256", "historical_documents_sha256"):
                for artifact, expected in record.get(field, {}).items():
                    binding(artifact, expected, field, primary=primary)
            for job in record.get("jobs", []):
                if job.get("exit_code") != 0:
                    raise ValueError(f"Historical job did not record success: {logical}")
                if "log_sha256" in job:
                    binding(job["log"], job["log_sha256"], "log_sha256", primary=primary)
                elif "log" in job:
                    paths.resolve(job["log"])
                    counts["unhashed_log_paths_present"] += 1
            if "previous_receipt_sha256" in record:
                binding(record["previous_receipt"], record["previous_receipt_sha256"], "previous_receipt_sha256")
            for field, filename in (
                ("baseline_preservation_sha256", "baseline_preservation.json"),
                ("formal_preservation_sha256", "formal_preservation.json"),
            ):
                if field in record:
                    target = (PurePosixPath(logical).parent / filename).as_posix()
                    binding(target, record[field], field)
            for field in ("baseline_bundle_sha256", "baseline_archive_sha256"):
                if field in record:
                    original_archive_identifiers.append({
                        "receipt": logical, "field": field, "sha256": record[field],
                        "scope": "Historical external archive identifier retained; archive bytes are not checked here.",
                    })
            receipts.append({"logical_path": logical, "current_path": paths.current_relative(logical), "sha256": sha256(paths.resolve(logical))})

    primary_total = sum(primary_counts.values())
    if primary_total != 1143:
        raise ValueError(f"Expected 1,143 primary historical file bindings, found {primary_total}")
    total_hash_bindings = sum(value for key, value in counts.items() if key != "unhashed_log_paths_present")
    return {
        "status": "passed",
        "scope": "Current integrity checks of preserved bytes and recorded bindings; no historical Python or Lean replay.",
        "baseline_commit": paths.baseline_commit,
        "archive": archive,
        "python_receipts_checked": len(directories),
        "all_archived_json_receipts_checked": len(receipts),
        "primary_python_receipt_hash_bindings": primary_total,
        "primary_bindings_by_category": dict(primary_counts),
        "all_available_file_hash_bindings": total_hash_bindings,
        "all_checks_by_category": dict(counts),
        "historical_external_archive_identifiers_not_rechecked": original_archive_identifiers,
        "archived_receipts": receipts,
        "checker_sources_sha256": {
            "historical/relocations.json": sha256(paths.ledger_path),
            "tools/repository_paths.py": sha256(ROOT / "tools/repository_paths.py"),
            "tools/check_historical.py": sha256(Path(__file__).resolve()),
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-git", action="store_true", help="Check ledger hashes without independently comparing baseline Git blobs.")
    parser.add_argument("--output", default="historical/integrity_validation.json", help="Repository-relative destination for this new integrity receipt.")
    args = parser.parse_args()
    try:
        paths = RepositoryPaths(ROOT, require_relocations=True)
        result = audit(paths, against_git=not args.no_git)
        target = paths.checked_path(args.output)
        if args.output in paths.files or args.output in {entry["path"] for entry in paths.files.values()}:
            raise ValueError("The integrity receipt cannot replace an archived source")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps({
            "status": "passed", **result["archive"],
            "primary_python_receipt_hash_bindings": result["primary_python_receipt_hash_bindings"],
            "all_available_file_hash_bindings": result["all_available_file_hash_bindings"],
            "receipt": args.output,
        }, indent=2))
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
