#!/usr/bin/env python3
"""Check the frozen report sources and existing formal-artifact receipts.

This is an integrity check. It does not run the research tests, replay Lean,
or establish that any proof or implementation is correct.
"""

from pathlib import Path, PurePosixPath
import re
import sys


def main() -> int:
    report = Path(__file__).resolve().parent
    root = report.parent
    sys.path.insert(0, str(root / "tools"))
    from repository_paths import RepositoryPaths, load_json

    try:
        paths = RepositoryPaths(root)
        relocation_checks = paths.verify_relocations()
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        return 1
    manifest = load_json(report / "source_manifest.json")
    failures = []

    def check(relative: str, expected: str) -> None:
        try:
            paths.check_sha256(relative, expected)
        except (OSError, ValueError, KeyError, TypeError) as error:
            failures.append(str(error))

    sources = manifest["sources_sha256"]
    for relative, expected in sources.items():
        check(relative, expected)

    cited = set()
    for path in (report / "sections").glob("*.tex"):
        cited.update(re.findall(r"\\source\{([^}]+)\}", path.read_text()))
    for relative in sorted(cited - sources.keys()):
        failures.append(f"Unmanifested source citation: {relative}")

    recorded_hashes = 0
    declarations = 0
    for relative in manifest["formal_receipts"]:
        try:
            receipt = load_json(paths.resolve(relative))
        except (OSError, ValueError, KeyError, TypeError) as error:
            failures.append(str(error))
            continue
        if receipt["status"] != "passed":
            failures.append(f"Recorded formal receipt did not pass: {relative}")
        declarations += receipt["public_declarations_audited"]
        for name, expected in receipt["sha256"].items():
            artifact = (PurePosixPath(relative).parent / name).as_posix()
            check(artifact, expected)
            recorded_hashes += 1

    expected_evidence = manifest["recorded_evidence"]
    if recorded_hashes != expected_evidence["formal_artifact_hashes"]:
        failures.append("Formal artifact count differs from manifest")
    if declarations != expected_evidence["lean_public_declarations"]:
        failures.append("Audited declaration count differs from manifest")

    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        return 1

    print(f"Research snapshot: {manifest['research_snapshot']}")
    print(f"Verified {len(sources)} source hashes, including {len(cited)} cited paths.")
    if relocation_checks["archived_files"]:
        relocated_sources = sum(relative in paths.files for relative in sources)
        print(f"Verified {relocation_checks['archived_files']} preserved archive files; "
              f"resolved {relocated_sources} frozen source paths through the exact relocation ledger.")
    print(f"Verified {recorded_hashes} recorded formal artifact hashes in "
          f"{len(manifest['formal_receipts'])} receipts.")
    print(f"Recorded audited Lean declarations: {declarations}.")
    print("Integrity check only; no new Python research-test or Lean replay claim.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
