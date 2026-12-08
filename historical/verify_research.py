"""Run the reproducible Python evidence; Lean has a separate pinned build script."""
from __future__ import annotations

import json
import platform
import subprocess
import sys
from pathlib import Path


def main() -> int:
    root = Path(__file__).resolve().parent
    output = root / "verification"
    output.mkdir(exist_ok=True)
    jobs = [
        ("arithmetic_tests", root / "collatz_ordinal/arithmetic",
         ["-m", "unittest", "-v", "test_certificates"]),
        ("rewriting_tests", root, ["-m", "unittest", "-v", "collatz_ordinal.rewriting.test_rewriting"]),
        ("ordinal_tests", root, ["-m", "unittest", "-v", "collatz_ordinal.ordinals.test_polynomial"]),
        ("integration_tests", root, ["-m", "unittest", "-v", "collatz_ordinal.integration.test_checkpoint"]),
        ("arithmetic_experiments", root / "collatz_ordinal/arithmetic",
         ["run_experiments.py", "--limit", "100000", "--depth", "20", "--family-max-h", "64"]),
        ("rewriting_experiments", root, ["-m", "collatz_ordinal.rewriting.experiments"]),
        ("integration_experiments", root, ["-m", "collatz_ordinal.integration.checkpoint"]),
    ]
    receipt = {
        "python": platform.python_version(),
        "scope": "Executed Python tests and bounded experiments; see separate Lean receipts.",
        "jobs": [],
    }
    for label, cwd, arguments in jobs:
        result = subprocess.run([sys.executable, *arguments], cwd=cwd, text=True, capture_output=True)
        log = output / (label + ".log")
        log.write_text(result.stdout + result.stderr)
        receipt["jobs"].append({
            "name": label, "arguments": arguments,
            "working_directory": str(cwd.relative_to(root)),
            "exit_code": result.returncode,
            "log": str(log.relative_to(root)),
        })
        print(label + ": " + ("PASS" if result.returncode == 0 else "FAIL"), flush=True)
        if result.returncode != 0:
            print(result.stdout + result.stderr)
            (output / "python_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
            return result.returncode
    (output / "python_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
