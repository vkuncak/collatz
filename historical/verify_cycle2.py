"""Reproduce cycle-2 evidence; keep the prior cycle's receipt intact."""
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
    output = root / "verification_cycle2"
    output.mkdir(exist_ok=True)
    jobs = [
        ("transport_tests", ["-m", "unittest", "-v", "collatz_ordinal.transport.test_transport"]),
        ("rewrite_tests", ["-m", "unittest", "-v", "collatz_ordinal.rewrite_cycle2.test_cycle2"]),
        ("compressed_tests", ["-m", "unittest", "-v", "collatz_ordinal.integration_cycle2.test_compressed"]),
        ("pump_tests", ["-m", "unittest", "-v", "collatz_ordinal.obligations.test_pumps"]),
        ("transport_experiments", ["-m", "collatz_ordinal.transport.experiments"]),
        ("rewrite_witnesses", ["-m", "collatz_ordinal.rewrite_cycle2.window_witnesses"]),
        ("compressed_experiments", ["-m", "collatz_ordinal.integration_cycle2.experiments"]),
        ("pump_experiments", ["-m", "collatz_ordinal.obligations.experiments"]),
    ]
    receipt = {
        "status": "running",
        "python": platform.python_version(),
        "scope": "Cycle-2 Python tests and finite exact experiments; separate pinned Lean receipts apply.",
        "jobs": [],
        "test_groups": 0,
    }
    receipt_file = output / "python_receipt.json"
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
        if result.returncode != 0:
            print(combined)
            receipt["status"] = "failed"
            receipt_file.write_text(json.dumps(receipt, indent=2) + "\n")
            return result.returncode
    # Include all Python research dependencies without walking the upstream
    # repository or compiler, and include the regenerated cycle-2 evidence.
    sources = [Path(__file__)]
    for name in ("arithmetic", "rewriting", "ordinals", "integration", "transport",
                 "rewrite_cycle2", "integration_cycle2", "obligations"):
        sources.extend((root / "collatz_ordinal" / name).glob("*.py"))
    receipt["source_sha256"] = {
        str(p.relative_to(root)): sha256(p) for p in sorted(set(sources))
    }
    receipt["result_sha256"] = {
        str(p.relative_to(root)): sha256(p)
        for p in [root / "collatz_ordinal" / name / filename for name, filename in (
            ("transport", "results.json"), ("rewrite_cycle2", "witnesses.json"),
            ("integration_cycle2", "results.json"), ("obligations", "results.json"))]
    }
    receipt["status"] = "passed"
    receipt["completed_at_utc"] = datetime.now(timezone.utc).isoformat()
    receipt_file.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Cycle 2: {receipt['test_groups']} test groups passed; all experiment jobs passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
