"""Validate build/audit evidence and record hashes, without theorem proving."""
from pathlib import Path
import datetime
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
MODULES = ("CollatzFirstDescent", "CollatzArithmetic", "CollatzCalibration")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
decls = []
for module in MODULES:
    source = (ROOT / f"{module}.lean").read_text()
    assert not re.search(r"\b(sorry|admit|sorryAx)\b", source)
    assert not re.search(r"^\s*(axiom|unsafe|partial)\b", source, re.M)
    decls.extend(re.findall(r"^(?:noncomputable )?(?:def|theorem) (\w+)", source, re.M))
    log = (ROOT / f"{module}.build.log").read_text()
    assert "error:" not in log and "error(" not in log

audit = (ROOT / "axiom_audit.log").read_text()
assert "Representation audit passed for 15 roots" in audit
assert "sorryAx" not in audit and "error:" not in audit and "error(" not in audit
found = set(re.findall(r"'CollatzOrdinal\.(\w+)' (?:depends on axioms|does not depend on any axioms)", audit))
assert found == set(decls), (set(decls) - found, found - set(decls))
used = set()
for axiom_list in re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit):
    used.update(item.strip() for item in axiom_list.split(",") if item.strip())
assert used <= ALLOWED, used
assert "Build completed successfully" in (ROOT / "upstream_build.log").read_text()
files = [f"{m}.lean" for m in MODULES] + [
    "CollatzAudit.lean", "build.sh", "receipt.py", "axiom_audit.log", "upstream_build.log"
] + [f"{m}.build.log" for m in MODULES]
receipt = {
    "status": "passed",
    "completed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "upstream_repository": "https://github.com/vkuncak/jech-formal",
    "upstream_revision": "d1e620e5f5ba43c73579f1689542a2fde6886944",
    "lean": (ROOT / "lean_version.txt").read_text().strip(),
    "lake": (ROOT / "lake_version.txt").read_text().strip(),
    "public_declarations_audited": len(decls),
    "representation_roots_checked": 15,
    "representation_exclusions": ["Nat", "Int", "Rat", "List", "Fin", "Quotient", "ConLeche.SetTheory.vnat"],
    "kernel_axioms": sorted(used),
    "ambient_hypothesis": "Explicit [ConLeche.SetTheory V]; inherited upstream bootstrap assumptions remain in force.",
    "commands": ["lake build", "lake env lean (three new modules with warnings as errors)", "lake env lean CollatzAudit.lean"],
    "formalized": [
        "Internal positive carrier, parity quotient, ordinary and shortcut function graphs",
        "Internal finite iterations, histories, first hits, and stopped relation",
        "First descent iff all inputs terminate iff stopped relation is well-founded",
        "Pointwise ordinary/shortcut basin equality",
        "Ordinary 3 -> 10, shortcut 3 -> 5, terminal stopped state 1",
        "For every internal k, the first ordinary hitting time of 2^k is exactly k"
    ],
    "not_formalized": [
        "Exact basin ordinal rank and height",
        "Expanded multiset root rank omega^omega",
        "Affine certificate or rewrite certificate checker correctness",
        "Universal Collatz termination or universal certificate coverage"
    ],
    "sha256": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in files},
}
(ROOT / "verification_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({key: receipt[key] for key in ["status", "public_declarations_audited", "representation_roots_checked", "kernel_axioms"]}))
