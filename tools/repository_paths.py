"""Resolve preserved logical source paths after the historical relocation.

The relocation ledger is an exact one-hop mapping. A mapped logical path
never silently falls back to its former location. Receipt contents and
their original path keys remain unchanged.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def load_json(path: Path):
    return json.loads(path.read_text(), object_pairs_hook=_unique_object)


def normalized_relative(relative: str) -> str:
    if not isinstance(relative, str) or not relative or relative == ".":
        raise ValueError("A nonempty repository-relative path is required")
    if "\\" in relative or any(ord(character) < 32 for character in relative):
        raise ValueError(f"Invalid repository path: {relative!r}")
    path = PurePosixPath(relative)
    if path.is_absolute() or ".." in path.parts or path.as_posix() != relative:
        raise ValueError(f"Noncanonical repository path: {relative}")
    return relative


def valid_digest(value: str) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


class RepositoryPaths:
    def __init__(self, root: Path, *, require_relocations: bool = False):
        self.root = root.resolve()
        self.ledger_path = self.root / "historical/relocations.json"
        self.files = {}
        self.baseline_commit = None
        if not self.ledger_path.exists():
            if require_relocations:
                raise ValueError("Missing historical/relocations.json")
            return
        self.checked_path("historical/relocations.json")
        ledger = load_json(self.ledger_path)
        if not isinstance(ledger, dict):
            raise ValueError("Relocation ledger must be a JSON object")
        commit = ledger.get("baseline_commit")
        if not isinstance(commit, str) or not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise ValueError("Relocation ledger requires a full baseline commit")
        entries = ledger.get("files")
        if not isinstance(entries, dict):
            raise ValueError("Relocation ledger requires a files mapping")
        destinations = set()
        for logical, entry in entries.items():
            normalized_relative(logical)
            if not isinstance(entry, dict):
                raise ValueError(f"Invalid relocation record: {logical}")
            destination = normalized_relative(entry.get("path"))
            if destination != "historical/" + logical:
                raise ValueError(f"Unexpected archive destination: {logical}")
            if destination in destinations:
                raise ValueError(f"Duplicate archive destination: {destination}")
            if destination in entries:
                raise ValueError(f"Relocation chains are forbidden: {logical}")
            if not valid_digest(entry.get("sha256")):
                raise ValueError(f"Invalid relocation digest: {logical}")
            self.checked_path(logical)
            self.checked_path(destination)
            destinations.add(destination)
        self.files = entries
        self.baseline_commit = commit

    def checked_path(self, relative: str) -> Path:
        relative = normalized_relative(relative)
        candidate = self.root / relative
        resolved = candidate.resolve()
        if not resolved.is_relative_to(self.root):
            raise ValueError(f"Path outside repository: {relative}")
        return resolved

    def current_relative(self, logical: str) -> str:
        normalized_relative(logical)
        return self.files[logical]["path"] if logical in self.files else logical

    def resolve(self, logical: str) -> Path:
        destination = self.current_relative(logical)
        path = self.checked_path(destination)
        if not path.is_file():
            raise ValueError(f"Missing source: {logical} (current path: {destination})")
        return path

    def check_sha256(self, logical: str, expected: str) -> str:
        if not valid_digest(expected):
            raise ValueError(f"Invalid expected digest: {logical}")
        if logical in self.files and self.files[logical]["sha256"] != expected:
            raise ValueError(f"Expected digest conflicts with relocation ledger: {logical}")
        actual = sha256(self.resolve(logical))
        if actual != expected:
            raise ValueError(f"Hash mismatch: {logical}")
        return actual

    def verify_relocations(self, *, against_git: bool = False) -> dict:
        total_bytes = 0
        git_checks = 0
        for logical, entry in self.files.items():
            old_path = self.root / logical
            if old_path.exists() or old_path.is_symlink():
                raise ValueError(f"Relocated logical path still exists: {logical}")
            self.check_sha256(logical, entry["sha256"])
            path = self.resolve(logical)
            total_bytes += path.stat().st_size
            if against_git:
                result = subprocess.run(
                    ["git", "show", f"{self.baseline_commit}:{logical}"],
                    cwd=self.root, capture_output=True, check=False,
                )
                if result.returncode:
                    raise ValueError(f"Missing baseline Git source: {logical}")
                if hashlib.sha256(result.stdout).hexdigest() != entry["sha256"]:
                    raise ValueError(f"Archive digest differs from baseline Git source: {logical}")
                git_checks += 1
        return {
            "archived_files": len(self.files),
            "archived_bytes": total_bytes,
            "baseline_git_blobs_checked": git_checks,
        }
