"""Validate cycle 4 proof evidence and preservation of earlier audits."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT.parent
MODULES = ("CollatzParityEvaluator", "CollatzRecursiveDependencies")
PRIOR_MODULES = {
    "formal": ("CollatzFirstDescent", "CollatzArithmetic"),
    "formal_cycle3": ("CollatzAffineSoundness", "CollatzAffineTransport", "CollatzAffineExamples"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPRESENTATION_ROOTS = 20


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

audit = (ROOT / "axiom_audit.log").read_text()
assert f"Representation audit passed for {REPRESENTATION_ROOTS} roots" in audit
assert "sorryAx" not in audit and "error:" not in audit and "error(" not in audit
found = set(re.findall(r"'CollatzOrdinal\.(\w+)' (?:depends on axioms|does not depend on any axioms)", audit))
assert found == set(decls), (set(decls) - found, found - set(decls))
used = set()
for axiom_list in re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit):
    used.update(item.strip() for item in axiom_list.split(",") if item.strip())
assert used <= ALLOWED, used
assert "Build completed successfully" in (ROOT / "upstream_build.log").read_text()

prior_receipts = {}
for directory in ("formal", "formal_cycle2", "formal_cycle3"):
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
    "CollatzCycle4Audit.lean", "build.sh", "receipt.py", "axiom_audit.log", "upstream_build.log"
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
    "representation_roots_checked": REPRESENTATION_ROOTS,
    "representation_exclusions": ["Nat", "Int", "Rat", "List", "Fin", "Quotient", "ConLeche.SetTheory.vnat"],
    "kernel_axioms": sorted(used),
    "ambient_hypothesis": "Explicit [ConLeche.SetTheory V]; inherited upstream bootstrap assumptions remain in force.",
    "commands": [
        "lake build",
        "lake env lean (five prior and two new modules, warnings as errors)",
        "lake env lean CollatzCycle4Audit.lean",
    ],
    "formalized": [
        "Internal finite parity-word graph and total coefficient-history graph into omega x omega",
        "Finite actual-parity-word construction without any descent or termination search",
        "Exact actual-iterate affine identity at every finite prefix under all explicit parity guards",
        "Class-wide descent from parity guards, a lower representative, and the strict affine threshold",
        "Well-foundedness of fixed-anchor recursive dependencies that strictly decrease the current natural",
        "Finite partial-selector closure to original-target descent or an explicitly preserved gap",
        "Original-target correctness after an arbitrary finite initial phase",
    ],
    "not_formalized": [
        "Symbolic residue or valuation guards implying the semantic per-prefix parity guards",
        "Least eligible residue representative construction",
        "The complete executable certificate record and acceptance predicate",
        "Extraction of the noncomputable internal graphs into a verified executable checker",
        "An internal graph implementation of the specific Python partial selector",
        "Absence of selector gaps or universal certificate coverage",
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
