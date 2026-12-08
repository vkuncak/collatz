"""Validate recorded evidence and create the research source archive."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import zipfile


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    root = Path(__file__).resolve().parent
    destination = root / "deliverables"
    destination.mkdir(exist_ok=True)
    verification = root / "verification_cycle3"
    integrity = {"status": "passed", "formal_receipts": [], "python_hashes_checked": 0}
    for folder in ("formal", "formal_cycle2", "formal_cycle3"):
        directory = root / "collatz_ordinal" / folder
        receipt = json.loads((directory / "verification_receipt.json").read_text())
        assert receipt["status"] == "passed"
        for name, expected in receipt["sha256"].items():
            assert digest(directory / name) == expected, str(directory / name)
        for name, expected in receipt.get("prior_source_sha256", {}).items():
            assert digest(root / "collatz_ordinal/formal" / name) == expected, name
        integrity["formal_receipts"].append({
            "folder": folder,
            "source_and_log_hashes": len(receipt["sha256"]),
            "prior_dependency_hashes": len(receipt.get("prior_source_sha256", {})),
            "audited_public_declarations": receipt["public_declarations_audited"],
        })
    integrity["python_receipts"] = []
    for folder in ("verification_cycle2", "verification_cycle3"):
        python_receipt = json.loads((root / folder / "python_receipt.json").read_text())
        assert python_receipt["status"] == "passed"
        for key in ("source_sha256", "result_sha256"):
            for name, expected in python_receipt[key].items():
                assert digest(root / name) == expected, name
                integrity["python_hashes_checked"] += 1
        for job in python_receipt["jobs"]:
            assert job["exit_code"] == 0
            assert digest(root / job["log"]) == job["log_sha256"], job["log"]
            integrity["python_hashes_checked"] += 1
        integrity["python_receipts"].append({
            "folder": folder, "test_groups": python_receipt["test_groups"],
            "status": python_receipt["status"],
        })
    integrity["additional_test_groups"] = python_receipt["test_groups"]
    integrity["scope"] = "Recorded execution hashes verified; this packaging step is not an additional theorem or test replay."
    (verification / "package_integrity.json").write_text(json.dumps(integrity, indent=2) + "\n")

    files: dict[str, Path] = {}

    def add(path: Path, name: str | None = None) -> None:
        assert path.is_file(), str(path)
        key = name or str(path.relative_to(root))
        assert key not in files, key
        files[key] = path

    for name in ("Collatz_Ordinal_Research_Report.md", "Collatz_Ordinal_Revised_Plan.md",
                 "Collatz_Ordinal_Cycle1_Report.md", "Collatz_Ordinal_Cycle2_Report.md",
                 "Collatz_Ordinal_Cycle2_Plan.md"):
        path = root / name if (root / name).is_file() else destination / name
        add(path, name)
    readme = root / "README_research.md"
    add(readme if readme.is_file() else root / "README.md", "README.md")
    for name in ("verify_research.py", "verify_cycle2.py", "verify_cycle3.py", "package_research.py"):
        add(root / name)
    for folder in ("arithmetic", "rewriting", "ordinals", "integration", "transport",
                   "rewrite_cycle2", "integration_cycle2", "obligations",
                   "switching_families", "switching_geometry", "switching_barriers",
                   "integration_cycle3"):
        for path in sorted((root / "collatz_ordinal" / folder).iterdir()):
            if path.is_file() and path.suffix in (".py", ".md", ".json"):
                add(path)
    for folder in ("formal", "formal_cycle2", "formal_cycle3"):
        directory = root / "collatz_ordinal" / folder
        manifest = directory / "deliverable_files.json"
        add(manifest)
        for name in json.loads(manifest.read_text()):
            add(directory / name)
    for folder in ("verification", "verification_cycle2", "verification_cycle3"):
        for path in sorted((root / folder).iterdir()):
            if path.is_file() and path.suffix in (".json", ".log"):
                add(path)

    manifest = "".join(f"{digest(path)}  {name}\n" for name, path in sorted(files.items()))
    archive = destination / "Collatz_Ordinal_Research_Bundle.zip"
    prefix = "Collatz_Ordinal_Research/"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, path in sorted(files.items()):
            z.write(path, prefix + name)
        z.writestr(prefix + "MANIFEST.sha256", manifest)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert len(z.namelist()) == len(files) + 1
        for name, path in files.items():
            assert hashlib.sha256(z.read(prefix + name)).hexdigest() == digest(path), name
        assert z.read(prefix + "MANIFEST.sha256").decode() == manifest
    print(json.dumps({
        "status": "passed", "archive": str(archive),
        "entries": len(files) + 1, "bytes": archive.stat().st_size,
        "sha256": digest(archive), "integrity": integrity,
    }, indent=2))


if __name__ == "__main__":
    main()
