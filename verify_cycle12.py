"""Replay cycle 12 and verify preservation of recorded cycle-11 sources."""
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
    output = root / "verification_cycle12"
    output.mkdir(exist_ok=True)
    previous = root / "verification_cycle11" / "python_receipt.json"
    baseline = json.loads(previous.read_text())
    preserved = {}
    for field in ("source_sha256", "result_sha256"):
        for name, expected in baseline[field].items():
            actual = sha256(root / name)
            if actual != expected:
                raise AssertionError("previous recorded artifact changed: " + name)
            preserved[name] = actual
    preservation = {
        "status": "passed", "previous_receipt": str(previous.relative_to(root)),
        "previous_receipt_sha256": sha256(previous),
        "recorded_artifacts_preserved": len(preserved), "sha256": preserved,
    }
    (output / "baseline_preservation.json").write_text(json.dumps(preservation, indent=2) + "\n")
    formal_preserved = {}
    for directory in ["formal"] + [f"formal_cycle{i}" for i in range(2, 12)]:
        folder = root / "collatz_ordinal" / directory
        formal_receipt = folder / "verification_receipt.json"
        recorded = json.loads(formal_receipt.read_text())
        for name, expected in recorded["sha256"].items():
            path = folder / name
            actual = sha256(path)
            if actual != expected:
                raise AssertionError("previous recorded formal artifact changed: " + str(path))
            formal_preserved[str(path.relative_to(root))] = actual
    (output / "formal_preservation.json").write_text(json.dumps({
        "status": "passed",
        "scope": "Hash preservation only; no new Lean compilation or declarations in cycle 12.",
        "recorded_artifacts_preserved": len(formal_preserved),
        "sha256": formal_preserved,
    }, indent=2) + "\n")
    jobs = [
        ("connector_tail_tests", ["-m", "unittest", "-v", "collatz_ordinal.connector_tails.test_connector_tails"]),
        ("connector_tail_arithmetic_tests", ["-m", "unittest", "-v", "collatz_ordinal.connector_tail_arithmetic.test_arithmetic"]),
        ("connector_tail_density_tests", ["-m", "unittest", "-v", "collatz_ordinal.connector_tail_density.test_density"]),
        ("connector_tail_experiments", ["-m", "collatz_ordinal.connector_tails.experiments"]),
        ("connector_tail_arithmetic_experiments", ["-m", "collatz_ordinal.connector_tail_arithmetic.experiments"]),
        ("connector_tail_density_experiments", ["-m", "collatz_ordinal.connector_tail_density.experiments"]),
    ]
    receipt = {
        "status": "running", "python": platform.python_version(),
        "scope": "Cycle-12 exact Python checks and finite replays. Prior Lean artifacts are preserved; no new Lean theorems.",
        "test_groups": 0, "jobs": [],
    }
    target = output / "python_receipt.json"
    for label, arguments in jobs:
        result = subprocess.run([sys.executable, *arguments], cwd=root, text=True, capture_output=True)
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
    sources = [root / name for name in baseline["source_sha256"]]
    sources.append(Path(__file__))
    folders = ("connector_tails", "connector_tail_arithmetic", "connector_tail_density")
    for folder in folders:
        sources.extend((root / "collatz_ordinal" / folder).glob("*.py"))
    receipt["source_sha256"] = {str(path.relative_to(root)): sha256(path) for path in sorted(set(sources))}
    receipt["result_sha256"] = {
        str(path.relative_to(root)): sha256(path)
        for path in (root / "collatz_ordinal" / folder / "results.json" for folder in folders)
    }
    receipt["baseline_preservation_sha256"] = sha256(output / "baseline_preservation.json")
    receipt["formal_preservation_sha256"] = sha256(output / "formal_preservation.json")
    receipt["status"] = "passed"
    receipt["completed_at_utc"] = datetime.now(timezone.utc).isoformat()
    target.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Cycle 12: {receipt['test_groups']} test groups and all experiment jobs passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
