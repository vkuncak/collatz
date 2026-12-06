#!/usr/bin/env python3
"""Check the frozen report sources and existing formal-artifact receipts.

This is an integrity check. It does not run the research tests, replay Lean,
or establish that any proof or implementation is correct.
"""

import hashlib
import json
from pathlib import Path
import re
import sys


def main() -> int:
    report = Path(__file__).resolve().parent
    root = report.parent
    manifest = json.loads((report / "source_manifest.json").read_text())
    failures = []

    def check(relative: str, expected: str) -> None:
        path = (root / relative).resolve()
        if not path.is_relative_to(root):
            failures.append(f"Path outside repository: {relative}")
            return
        if not path.is_file():
            failures.append(f"Missing source: {relative}")
            return
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != expected:
            failures.append(f"Hash mismatch: {relative}")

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
        receipt_path = root / relative
        receipt = json.loads(receipt_path.read_text())
        if receipt["status"] != "passed":
            failures.append(f"Recorded formal receipt did not pass: {relative}")
        declarations += receipt["public_declarations_audited"]
        for name, expected in receipt["sha256"].items():
            artifact = (receipt_path.parent / name).relative_to(root).as_posix()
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
    print(f"Verified {recorded_hashes} recorded formal artifact hashes in "
          f"{len(manifest['formal_receipts'])} receipts.")
    print(f"Recorded audited Lean declarations: {declarations}.")
    print("Integrity check only; no new Python research-test or Lean replay claim.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
