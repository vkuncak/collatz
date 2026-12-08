#!/usr/bin/env python3
"""Replay a preserved historical driver in an isolated baseline export.

The archive and current checkout are never used as the replay output tree.
Python 3.10+ and the local Git object database are sufficient; no network
access, credential, Git worktree registration, or shell command is needed.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def extract_snapshot(archive: Path, destination: Path) -> None:
    """Extract only ordinary files/directories into a fresh private tree."""
    destination.mkdir()
    with tarfile.open(archive, "r:") as bundle:
        for member in bundle:
            logical = PurePosixPath(member.name)
            if logical.is_absolute() or ".." in logical.parts:
                raise ValueError(f"Unsafe snapshot path: {member.name}")
            target = destination.joinpath(*logical.parts)
            if member.isdir():
                target.mkdir(parents=True, exist_ok=True)
            elif member.isfile():
                target.parent.mkdir(parents=True, exist_ok=True)
                source = bundle.extractfile(member)
                if source is None:
                    raise ValueError(f"Unreadable snapshot file: {member.name}")
                with source, target.open("xb") as output:
                    shutil.copyfileobj(source, output)
                target.chmod(member.mode & 0o777)
            else:
                raise ValueError(f"Unsupported nonregular snapshot entry: {member.name}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--cycle", type=int, choices=range(1, 13), default=12,
                        help="historical cycle to replay (default: 12)")
    action.add_argument("--package", action="store_true",
                        help="run the historical cycle-3 bundle packager")
    parser.add_argument("--workspace", type=Path,
                        help="new directory for the retained export and replay results")
    parser.add_argument("--prepare-only", action="store_true",
                        help="export and verify the old layout without executing a driver")
    args = parser.parse_args()

    ledger = json.loads((ROOT / "historical" / "relocations.json").read_text())
    baseline = ledger["baseline_commit"]
    if not isinstance(baseline, str) or not re.fullmatch(r"[0-9a-f]{40}", baseline):
        raise ValueError("The archive baseline must be an exact Git commit ID")
    subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", f"{baseline}^{{commit}}"],
                   check=True)
    if args.workspace is None:
        workspace = Path(tempfile.mkdtemp(prefix="collatz-history-replay-", dir=ROOT.parent))
    else:
        workspace = args.workspace.expanduser().resolve()
        if workspace.is_relative_to(ROOT):
            parser.error("--workspace must be outside the current checkout")
        if workspace.exists():
            parser.error("--workspace must name a new directory; existing trees are never overwritten")
        workspace.mkdir(parents=True)

    archive = workspace / "snapshot.tar"
    snapshot = workspace / "snapshot"
    subprocess.run(["git", "-C", str(ROOT), "archive", "--format=tar",
                    f"--output={archive}", baseline], check=True)
    extract_snapshot(archive, snapshot)
    archive.unlink()

    for logical_name, entry in ledger["files"].items():
        logical = PurePosixPath(logical_name)
        if logical.is_absolute() or ".." in logical.parts:
            raise ValueError(f"Unsafe historical logical path: {logical_name}")
        path = snapshot.joinpath(*logical.parts)
        if not path.is_file() or sha256(path.read_bytes()).hexdigest() != entry["sha256"]:
            raise ValueError(f"Pinned snapshot differs from the archive ledger: {logical_name}")

    driver = ("package_research.py" if args.package else
              "verify_research.py" if args.cycle == 1 else f"verify_cycle{args.cycle}.py")
    print(f"Historical baseline: {baseline}", flush=True)
    print(f"Verified {len(ledger['files'])} archived-file bindings in the isolated export.", flush=True)
    print(f"Retained replay workspace: {workspace}", flush=True)
    print(f"Driver: {driver}", flush=True)
    if args.prepare_only:
        print("Preparation complete; no historical tests or experiments were executed.", flush=True)
        return 0

    result = subprocess.run([sys.executable, str(snapshot / driver)], cwd=snapshot)
    print(f"Historical driver exit code: {result.returncode}", flush=True)
    print(f"Replay outputs remain under: {snapshot}", flush=True)
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
