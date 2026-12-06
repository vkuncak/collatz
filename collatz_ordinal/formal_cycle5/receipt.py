"""Validate cycle 5 compilation, full public-root audits, and prior hashes."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT.parent
MODULES = ("CollatzDyadicArithmetic", "CollatzDyadicProgressions")
PRIOR_MODULES = {
    "formal": ("CollatzFirstDescent", "CollatzArithmetic"),
    "formal_cycle3": ("CollatzAffineSoundness", "CollatzAffineTransport", "CollatzAffineExamples"),
    "formal_cycle4": ("CollatzParityEvaluator",),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


decls = []
theorem_count = 0
definition_count = 0
for module in MODULES:
    source = (ROOT / f"{module}.lean").read_text()
    assert not re.search(r"\b(sorry|admit|sorryAx)\b", source)
    assert not re.search(r"^\s*(axiom|unsafe|partial)\b", source, re.M)
    assert "import Mathlib" not in source
    decls.extend(re.findall(r"^(?:noncomputable )?(?:def|theorem) (\w+)", source, re.M))
    theorem_count += len(re.findall(r"^theorem ", source, re.M))
    definition_count += len(re.findall(r"^(?:noncomputable )?def ", source, re.M))
    log = (ROOT / f"{module}.build.log").read_text()
    assert "error:" not in log and "error(" not in log
for modules in PRIOR_MODULES.values():
    for module in modules:
        log = (ROOT / f"dependency.{module}.build.log").read_text()
        assert "error:" not in log and "error(" not in log

audit_source = (ROOT / "CollatzCycle5Audit.lean").read_text()
audit = (ROOT / "axiom_audit.log").read_text()
assert f"Representation audit passed for {len(decls)} roots" in audit
assert "sorryAx" not in audit and "error:" not in audit and "error(" not in audit
found = set(re.findall(r"'CollatzOrdinal\.(\w+)' (?:depends on axioms|does not depend on any axioms)", audit))
assert found == set(decls), (set(decls) - found, found - set(decls))
representation_section = audit_source.split("#audit_set_representations [", 1)[1].split("] excluding", 1)[0]
assert set(re.findall(r"CollatzOrdinal\.(\w+)", representation_section)) == set(decls)
used = set()
for axiom_list in re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit):
    used.update(item.strip() for item in axiom_list.split(",") if item.strip())
assert used <= ALLOWED, used
assert "Build completed successfully" in (ROOT / "upstream_build.log").read_text()

prior_receipts = {}
for directory in ("formal", "formal_cycle2", "formal_cycle3", "formal_cycle4"):
    receipt_path = PROJECT / directory / "verification_receipt.json"
    previous = json.loads(receipt_path.read_text())
    assert previous["status"] == "passed"
    for name, expected in previous["sha256"].items():
        actual = sha256(PROJECT / directory / name)
        assert actual == expected, (directory, name, expected, actual)
    prior_receipts[directory] = {
        "receipt_sha256": sha256(receipt_path),
        "recorded_hashes_preserved": len(previous["sha256"]),
    }

files = [f"{m}.lean" for m in MODULES] + [
    "CollatzCycle5Audit.lean", "build.sh", "receipt.py", "axiom_audit.log", "upstream_build.log"
] + [f"{m}.build.log" for m in MODULES] + [
    f"dependency.{m}.build.log" for modules in PRIOR_MODULES.values() for m in modules
]
receipt = {
    "status": "passed",
    "completed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "upstream_repository": "https://github.com/vkuncak/jech-formal",
    "upstream_revision": "d1e620e5f5ba43c73579f1689542a2fde6886944",
    "lean": (ROOT / "lean_version.txt").read_text().strip(),
    "lake": (ROOT / "lake_version.txt").read_text().strip(),
    "public_declarations_audited": len(decls),
    "theorems": theorem_count,
    "definitions": definition_count,
    "representation_roots_checked": len(decls),
    "representation_exclusions": ["Nat", "Int", "Rat", "List", "Fin", "Quotient", "ConLeche.SetTheory.vnat"],
    "kernel_axioms": sorted(used),
    "ambient_hypothesis": "Explicit [ConLeche.SetTheory V]; inherited upstream bootstrap assumptions remain in force.",
    "commands": [
        "lake build",
        "lake env lean (six prior and two new modules, warnings as errors)",
        "lake env lean CollatzCycle5Audit.lean",
    ],
    "formalized": [
        "Internal half and parity stability under addition of an even increment",
        "Exact one-step dyadic lift formulas for both shortcut branches",
        "Finite iteration consumes dyadic depth j+d to d while preserving a nonnegative internal lift",
        "All actual prefix parities at indices i<d agree on the progression m+2^d*t",
        "A representative's guarded length-k word transfers to every lift when k<=d",
        "Actual finite-word affine equation and strict class-wide descent on that progression",
        "Equivalence between a guarded representative's strict threshold and its actual finite descent",
        "Any known finite descent extends to all sufficiently deep dyadic lifts",
    ],
    "not_formalized": [
        "Normalized modulo/remainder syntax and its exact equivalence to a progression above a cutoff",
        "Construction of the least eligible residue representative from encoded depth/residue/lower-bound data",
        "The complete executable certificate record and acceptance predicate",
        "A verified executable implementation or extraction of the internal graphs",
        "The concrete Python selector hierarchy and its universal coverage",
        "Universal Collatz termination",
    ],
    "sha256": {name: sha256(ROOT / name) for name in files},
    "prior_source_sha256": {
        f"{directory}/{m}.lean": sha256(PROJECT / directory / f"{m}.lean")
        for directory, modules in PRIOR_MODULES.items() for m in modules
    },
    "prior_verification_receipts": prior_receipts,
}
(ROOT / "verification_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({key: receipt[key] for key in [
    "status", "public_declarations_audited", "theorems", "definitions",
    "representation_roots_checked", "kernel_axioms", "prior_verification_receipts",
]}))
