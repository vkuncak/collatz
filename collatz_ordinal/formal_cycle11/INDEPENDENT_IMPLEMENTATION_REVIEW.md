# Independent clipping and connector review

Reviewed on 2026-12-06 by the formal cycle 11 worker, independently of the
authors of the executable clipping and even-connector components.

## Result

No correctness defect was found in the reviewed clipping formula,
retained-target checks, full-phase precision, or immediate-connector
endpoint guard. The two implementation test modules were rerun together:
all 15 test groups passed. One reproducibility typo in the connector
report (`python 3` instead of `python3`) was reported to its author and
corrected before the file hashes below were recorded.

This review adds no formal declarations and changes no audited Lean
source, build log, or verification receipt. It is a separate implementation
review, with the formal refinement boundary stated explicitly below.

## 1. Closed clipping arithmetic and retained targets

The reviewed files are `phase_clipping/clipping.py`, its tests,
experiment driver, saved results, and report. The original affine
certificate checker was also inspected where the constructor invokes it.

For an even start x at or above a positive retained target N, the chosen
threshold j is characterized by the two exact integer inequalities

\[
N2^{j-1}\le x<N2^j.
\]

Since x/N is at least one, j is positive. These inequalities show both
that the j-th halving is strictly below N and that every earlier
halving remains at or above N. The checker verifies them directly,
without trusting `bit_length` as a witness by itself. Its separate
identity x=2^b y, with positive odd y, establishes the exact available
maximal even-run length. Thus a crossing exists inside the run exactly
when j<=b; the selected used length is min(j,b).

The phase record separately verifies n+1=2^h a with odd positive a,
and x=3^h a-1. These identities establish the maximal odd run and its
actual even endpoint. Positive odd shortcut steps increase, so no
earlier odd-run checkpoint crosses a target N<=n. The even clipping
record is required to start at that computed x and use the phase's
unchanged target.

Both record checkers reject a supplied `expected_target` that differs
from the record's target. This is necessary because a mathematically
valid record for another target is not a proof of the caller's retained
obligation. The regression at n=15 distinguishes local descent to 5
from failure to cross the retained target 4. The no-crossing case N=1
and exact-equality threshold cases are covered explicitly.

The saved experiment reports 1,048,575 odd-phase/target pairs and
1,049,600 even-run/target pairs, totaling 2,098,175, with no mismatch.
Those counts agree with the displayed finite domains: odd starts 3
through 2047 and even starts 2 through 2048, each paired with every
target from 1 through its start. The phase domain excludes terminal
start 1. The experiment and saved counts were inspected; the complete
2,098,175-pair run was performed by the component author, not rerun
as part of this independent review. The smaller exhaustive checks in
the test module were rerun here.

## 2. Full guards and lifted original-input certificates

An exact even run of length b needs b even chronological input bits
and the following odd endpoint bit. Its guard depth is therefore b+1.
An exact odd/even phase of lengths h and b needs depth h+b+1. The
record preserves these full lengths even when it returns fewer steps.

For n=3, the full word is `11000`, its first crossing uses `1100`,
and its full guard depth is 6. The code and tests retain depth 6.
The constructor for successful own-input phases uses

\[
d=\max(\operatorname{bitlength}(n),h+b+1)
\]

and residue n. This makes n the least eligible member of its class
and preserves the full chronological phase and its final odd bit.
The existing affine checker verifies descent along the shorter
returned word throughout this class. These are two related guarantees:
the affine checker certifies the returned descent word; the constructor's
chosen precision preserves the separately identified full phase.

The report correctly limits first-crossing minimality to the represented
input. It does not claim that all lifts cross their own target for the
first time at the same index, nor does it promote the general two-input
record into an infinite class for a fixed absolute target N.

## 3. Immediate-connector endpoint precision

The reviewed connector files are `even_connector/program.py`,
`parser.py`, `test_connector.py`, and the report. The main issue examined
was maximality when a certificate stops immediately after an even
connector.

A K-step affine word with action (3^s n+c)/2^K fixes its K chronological
parity bits, but does not fix the parity of its endpoint. The terminal
connector constructor adds an odd endpoint condition and uses

\[
d=K+1,\qquad
r=(2^K-c)(3^s)^{-1}\pmod{2^{K+1}}.
\]

The program checker requires depth greater than K whenever endpoint
parity is present and checks that parity directly. The family checker
reconstructs the required endpoint parity, so dropping the metadata
cannot silently turn a coarse affine class into a maximal-connector
family. When a second burst follows, its next odd chronological bit
already supplies the connector's endpoint guard.

The regression is concrete: 7 follows `1110100` to 5, whereas 135 has
the same seven chronological bits and ends at even 86. The depth-eight
class containing 7 excludes 135; recognizing 135 finds its actual
two-step connector and endpoint 43. The test also verifies that a
coarse seven-bit descent certificate alone remains insufficient for
the claimed maximal one-step connector.

The additional endpoint bit is guard precision, not an executed step.
The parser's consumed length, certificate `steps`, and 39B/31B bounds
all count K rather than K+1. The cap uses the original input's bit
length B. Its exact class lower bound 2^(b-1) is equivalent to b<=B,
so later expanded values cannot enlarge the connector allowance.

## 4. Parser scope and completeness argument

The parser retains the original n at every success check and uses the
same finite natural step budget throughout. A continuing phase consumes
at least three units; tail and connector consumptions also strictly
decrease the remaining budget. The full connector is consumed, including
when it supplies the successful stage. This component does not silently
replace it by a clipped connector.

The written completeness argument agrees with the code's grammar.
Nonfinal tails are forced maximal: an unexhausted tail leaves a value
1 modulo 4, unsuitable for either an even connector or an expanding
odd run of length at least two. A final compatible tail may be extended
to its maximum because each remaining pair decreases the value. The
input-derived full-word bounds still apply to that extended word.

Generic fixed-word families can descend at an earlier stage, and the
parser then returns an earlier valid certificate. The report and replay
records state that distinction. The stronger first-tail-failure and
minimum-tier claims are confined to the named bridge subclass and its
separate arithmetic proof. This review does not replace the independent
frozen-base exclusion audit for that subclass.

## 5. Verification and formal boundary

The following command completed successfully during this review:

```sh
python3 -m unittest -v collatz_ordinal.phase_clipping.test_clipping collatz_ordinal.even_connector.test_connector
```

Result: 15 test groups passed, comprising seven clipping groups and
eight connector groups. Tests cover exact arithmetic, independent
chronological replay, retained targets, lifted classes, malformed
records, endpoint precision, budgets, and preserved fallback successes.

Formal cycle 11 proves least-crossing selection and its guard, actual
reachability, square-bound, and natural-rank consequences inside V.
It does not prove that these Python functions implement those internal
definitions. In particular, Python integer division, bit lengths,
serialization, residue precision, the connector grammar, its budget,
and selector coverage are not supplied as Lean refinement theorems.
Both executable reports acknowledge this boundary. No universal first
descent or Collatz termination result follows from these checks.

## Reviewed file hashes

The following SHA-256 hashes identify the final reviewed executable
artifacts. They are independent of the frozen formal build receipt.

| File relative to `collatz_ordinal/` | SHA-256 |
|---|---|
| `phase_clipping/clipping.py` | `95245dd1e2428f80616044cd036e7d5409c2861b2a475125aaf81b37a827c6fb` |
| `phase_clipping/test_clipping.py` | `5076edf2119d9e500a44185867c481132d0eb3ada322f454ee86f160b08185e0` |
| `phase_clipping/experiments.py` | `dc9e0dd26603d1f05b59f5dbcc297c0220900ea72bdef0759f0db4f3fb963763` |
| `phase_clipping/results.json` | `48b5cd657f2fb70f57f48e2691ede6f4b355ba594432fdb5cfdf4ed028aa03bf` |
| `phase_clipping/REPORT.md` | `a4ecae07aa3ddfdf5a9fa0331aeeb9cb3a965ad5ab4c9b937c348292b706769b` |
| `even_connector/program.py` | `6fee2932f8b359e25688c0f8098c76ec36a8ffdc4302dc3d5c8a0a32db3f128a` |
| `even_connector/parser.py` | `b716575ac4122cf72edd0dd76b390074c38c91bc130f5359852efc3ce7591e28` |
| `even_connector/test_connector.py` | `df3bea6c74c28e72de5bf384620cc33cbc7235055a4f7adb5ea76ea34e652a5c` |
| `even_connector/REPORT.md` | `8cd3bb04e0dbb52ad714f166b6ecab67bfcd0e6fd88cfa86899cb8084fb0f915` |
