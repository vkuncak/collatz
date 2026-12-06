"""Check cycle3 compilation/audit evidence and record exact source hashes."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
PREVIOUS = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT.parent / "formal"
MODULES = ("CollatzAffineSoundness", "CollatzAffineTransport", "CollatzAffineExamples")
PREVIOUS_MODULES = ("CollatzFirstDescent", "CollatzArithmetic")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
decls = []
for module in MODULES:
    source = (ROOT / f"{module}.lean").read_text()
    assert not re.search(r"\b(sorry|admit|sorryAx)\b", source)
    assert not re.search(r"^\s*(axiom|unsafe|partial)\b", source, re.M)
    decls.extend(re.findall(r"^(?:noncomputable )?(?:def|theorem) (\w+)", source, re.M))
    log = (ROOT / f"{module}.build.log").read_text()
    assert "error:" not in log and "error(" not in log
for module in PREVIOUS_MODULES:
    log = (ROOT / f"dependency.{module}.build.log").read_text()
    assert "error:" not in log and "error(" not in log

audit = (ROOT / "axiom_audit.log").read_text()
assert "Representation audit passed for 11 roots" in audit
assert "sorryAx" not in audit and "error:" not in audit and "error(" not in audit
found = set(re.findall(r"'CollatzOrdinal\.(\w+)' (?:depends on axioms|does not depend on any axioms)", audit))
assert found == set(decls), (set(decls) - found, found - set(decls))
used = set()
for axiom_list in re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit):
    used.update(item.strip() for item in axiom_list.split(",") if item.strip())
assert used <= ALLOWED, used
assert "Build completed successfully" in (ROOT / "upstream_build.log").read_text()
files = [f"{m}.lean" for m in MODULES] + [
    "CollatzCycle3Audit.lean", "build.sh", "receipt.py", "axiom_audit.log", "upstream_build.log"
] + [f"{m}.build.log" for m in MODULES] + [f"dependency.{m}.build.log" for m in PREVIOUS_MODULES]
receipt = {
    "status": "passed",
    "completed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "upstream_repository": "https://github.com/vkuncak/jech-formal",
    "upstream_revision": "d1e620e5f5ba43c73579f1689542a2fde6886944",
    "lean": (ROOT / "lean_version.txt").read_text().strip(),
    "lake": (ROOT / "lake_version.txt").read_text().strip(),
    "public_declarations_audited": len(decls),
    "representation_roots_checked": 11,
    "representation_exclusions": ["Nat", "Int", "Rat", "List", "Fin", "Quotient", "ConLeche.SetTheory.vnat"],
    "kernel_axioms": sorted(used),
    "ambient_hypothesis": "Explicit [ConLeche.SetTheory V]; inherited upstream bootstrap assumptions remain in force.",
    "commands": ["lake build", "lake env lean (two prior and three new modules, warnings as errors)", "lake env lean CollatzCycle3Audit.lean"],
    "formalized": [
        "Internal affine threshold A*m+b<d*m implies multiplier A<denominator d",
        "The strict threshold propagates from internal m to every internal n>=m",
        "If d*x=A*n+b and m<=n, the threshold proves x<n",
        "Class-wide affine endpoint soundness with explicit eligibility/lower-bound/identity hypotheses",
        "Exact original-target affine composition: (d*e)*y=(U*A)*n+(U*b+d*c)",
        "Composed class-wide descent for actual internal shortcut iterates at k+j, under explicit block identities",
        "Concrete positive-even-input first descent through the new affine theorem"
    ],
    "not_formalized": [
        "General internal parity-word affine evaluator and exact residue correspondence",
        "Internal least eligible residue representative construction",
        "Full certificate encoding and acceptance predicate corresponding to the Python checker",
        "General joint parity/residue guard checking for composed blocks",
        "Completeness or universal certificate coverage",
        "Universal Collatz termination"
    ],
    "sha256": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in files},
    "prior_source_sha256": {f"{m}.lean": hashlib.sha256((PREVIOUS / f"{m}.lean").read_bytes()).hexdigest() for m in PREVIOUS_MODULES},
}
(ROOT / "verification_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({key: receipt[key] for key in ["status", "public_declarations_audited", "representation_roots_checked", "kernel_axioms"]}))
