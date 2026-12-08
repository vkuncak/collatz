"""Replay the fourth cycle without overwriting prior verification records."""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import platform
import re
import subprocess
import sys


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    root = Path(__file__).resolve().parent
    output = root / "verification_cycle4"
    output.mkdir(exist_ok=True)
    jobs = [
        ("repeated_transfer_tests", ["-m", "unittest", "-v", "collatz_ordinal.repeated_transfer.test_closure"]),
        ("recursive_family_tests", ["-m", "unittest", "-v", "collatz_ordinal.recursive_families.test_families"]),
        ("dependency_tests", ["-m", "unittest", "-v", "collatz_ordinal.recursive_dependencies.test_dependencies"]),
        ("integration_tests", ["-m", "unittest", "-v", "collatz_ordinal.integration_cycle4.test_integrated"]),
        ("repeated_transfer_experiments", ["-m", "collatz_ordinal.repeated_transfer.experiments"]),
        ("recursive_family_experiments", ["-m", "collatz_ordinal.recursive_families.experiments"]),
        ("dependency_experiments", ["-m", "collatz_ordinal.recursive_dependencies.experiments"]),
        ("integration_experiments", ["-m", "collatz_ordinal.integration_cycle4.experiments"]),
    ]
    receipt = {
        "status": "running", "python": platform.python_version(),
        "scope": "Cycle-4 exact Python checks and finite replays; internal Lean verification has its own receipt.",
        "test_groups": 0, "jobs": [],
    }
    target = output / "python_receipt.json"
    for label, arguments in jobs:
        result = subprocess.run([sys.executable, *arguments], cwd=root,
                                text=True, capture_output=True)
        combined = result.stdout + result.stderr
        log = output / (label + ".log")
        log.write_text(combined)
        count = re.search(r"Ran (\d+) tests? in", combined)
        groups = int(count.group(1)) if count else 0
        receipt["test_groups"] += groups
        receipt["jobs"].append({
            "name": label, "arguments": arguments, "working_directory": ".",
            "exit_code": result.returncode, "test_groups": groups,
            "log": str(log.relative_to(root)), "log_sha256": sha256(log),
        })
        print(label + ": " + ("PASS" if result.returncode == 0 else "FAIL"), flush=True)
        if result.returncode:
            print(combined)
            receipt["status"] = "failed"
            target.write_text(json.dumps(receipt, indent=2) + "\n")
            return result.returncode
    sources = [Path(__file__)]
    for folder in ("arithmetic", "rewriting", "ordinals", "integration", "transport",
                   "rewrite_cycle2", "integration_cycle2", "obligations",
                   "switching_families", "switching_geometry", "switching_barriers",
                   "integration_cycle3", "repeated_transfer", "recursive_families",
                   "recursive_dependencies", "integration_cycle4"):
        sources.extend((root / "collatz_ordinal" / folder).glob("*.py"))
    receipt["source_sha256"] = {
        str(path.relative_to(root)): sha256(path) for path in sorted(set(sources))
    }
    receipt["result_sha256"] = {
        str(path.relative_to(root)): sha256(path)
        for path in (root / "collatz_ordinal" / folder / "results.json" for folder in
                     ("repeated_transfer", "recursive_families", "recursive_dependencies",
                      "integration_cycle4"))
    }
    receipt["status"] = "passed"
    receipt["completed_at_utc"] = datetime.now(timezone.utc).isoformat()
    target.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Cycle 4: {receipt['test_groups']} test groups passed; all experiment jobs passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
