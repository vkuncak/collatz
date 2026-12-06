"""Replay the third cycle without overwriting prior verification records."""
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
    output = root / "verification_cycle3"
    output.mkdir(exist_ok=True)
    jobs = [
        ("switching_family_tests", ["-m", "unittest", "-v", "collatz_ordinal.switching_families.test_families"]),
        ("geometry_tests", ["-m", "unittest", "-v", "collatz_ordinal.switching_geometry.test_geometry"]),
        ("dictionary_tests", ["-m", "unittest", "-v", "collatz_ordinal.switching_barriers.test_dictionary"]),
        ("integration_tests", ["-m", "unittest", "-v", "collatz_ordinal.integration_cycle3.test_integrated"]),
        ("switching_family_experiments", ["-m", "collatz_ordinal.switching_families.experiments"]),
        ("geometry_experiments", ["-m", "collatz_ordinal.switching_geometry.experiments"]),
        ("dictionary_experiments", ["-m", "collatz_ordinal.switching_barriers.experiments"]),
        ("integration_experiments", ["-m", "collatz_ordinal.integration_cycle3.experiments"]),
    ]
    receipt = {
        "status": "running", "python": platform.python_version(),
        "scope": "Cycle-3 exact Python checks and finite replays; internal Lean verification has its own receipt.",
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
                   "integration_cycle3"):
        sources.extend((root / "collatz_ordinal" / folder).glob("*.py"))
    receipt["source_sha256"] = {
        str(path.relative_to(root)): sha256(path) for path in sorted(set(sources))
    }
    receipt["result_sha256"] = {
        str(path.relative_to(root)): sha256(path)
        for path in (root / "collatz_ordinal" / folder / "results.json" for folder in
                     ("switching_families", "switching_geometry", "switching_barriers",
                      "integration_cycle3"))
    }
    receipt["status"] = "passed"
    receipt["completed_at_utc"] = datetime.now(timezone.utc).isoformat()
    target.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Cycle 3: {receipt['test_groups']} test groups passed; all experiment jobs passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
