# Independent review of repeated transfer

## Reviewed snapshot and verdict

The final reviewed implementation is `repeated_transfer/closure.py`, SHA-256
`6241d9c0668c1b52ea6e30cd376128e2b7b0b8873a1b44be2991791e8dd650ff`.
The final reviewed test module is `repeated_transfer/test_closure.py`, SHA-256
`7d7039da530489103c48aa919694ebad993d2ae1550dc5504437d9ac360b4258`.
No root implementation or test file was edited in this review.

The mathematical dependency order, lifted class guards, original-target
clipping, and relative-completeness argument are sound. Two issues found
in the initial review have both been fixed and independently rechecked:

1. The public witness checker now verifies exact source provenance by
   default. Its explicitly selected arithmetic-only mode is separately
   documented and reported in the returned result.
2. The reported malformed transport structures now produce rejected
   `WitnessCheck` results instead of escaping as `TypeError`.

No unresolved mathematical soundness or termination issue was found in
the final reviewed snapshot. The review still distinguishes class-wide
certificate soundness, source provenance, and global coverage.

## 1. Typed dependency order

The supplied ordinal coordinate is

\[
\begin{aligned}
r(\operatorname{Resolve}(\ell,n))&=\omega(2\ell+1)+n,\\
r(\operatorname{Drain}(\ell,N,y))&=\omega(2\ell)+y.
\end{aligned}
\]

For every finite level it lies below omega squared. Each recursive
dependency decreases it:

- Inheritance calls `Resolve(ell-1,n)`.
- The initial phase calls `Drain(ell,N,y)`, allowing arbitrary finite y.
- A drain calls its source at `Resolve(ell-1,y)`.
- An unfinished continuation calls `Drain(ell,N,z)` with z<y.

The lower ordinal coefficient handles the potentially large initial
reset and the lower-level source lookup. Strict current-value descent
handles repeated continuations at one level. This argument assumes only
the previously established totality of the fixed level-zero selector and
the finite arithmetic operations in a phase or certificate replay.

The code correctly describes this as a rank on call dependencies. A
return from a child frame to its parent need not decrease that coordinate;
the implementation does not assert a rank decrease on every interpreter
event. The explicit stack correctly separates return values from active
frames and avoids dependence on Python's recursion limit. Cached inherited
results may report the lower level at which the certificate was first
obtained; source annotations record the requested source-call level.

## 2. Class guards and the extra endpoint bit

Suppose a source is entered after j steps and has residue depth d.
The final cylinder depth D is required to satisfy D>=j+d. At a lifted
input n'=n+t*2^D, the actual j-step affine prefix gives

\[
y'=y+3^a t\,2^{D-j},
\]

where a is the prefix odd-step count. Consequently y'=y modulo 2^d,
and y'>=y. The source residue and lower-bound conditions therefore both
survive the lift. Requiring n<2^D makes n the least input of the lifted
cylinder, so all permitted lifts have t>=0.

The initial maximal phase also requires its endpoint to remain odd.
If its full word has length p, depth D>=p+1 preserves the parity at index p
as well as the p phase parities. Merely preserving p bits would preserve
the displayed run but would not establish maximality of its final even
run. The implementation includes the necessary extra bit.

An isolated executed regression demonstrates the distinction:

- At anchor 3 the maximal phase is `11000`; the first descent prefix is
  `1100`, ending at 2.
- A transfer witness with depth 6 is accepted.
- Reducing its depth to 5 is rejected, even though the flat descent
  certificate itself remains valid.
- The lift 3+2^5=35 has phase `110000`, with an even run of length 4
  instead of 3.

The final test module now includes this dedicated regression and checks
that the depth-6 lift 67 retains the original even-run length 3. This
isolates the endpoint-bit condition from the potentially larger source
depths in the other examples.

Guard preservation establishes the applicability of the displayed source
certificates throughout the cylinder. It does not assert that rerunning
the deterministic selector on every lifted input chooses exactly the same
sources or clips at exactly the same index. That stronger operational
uniformity is unnecessary for the class-wide affine descent certificate.

## 3. Clipping and the retained target

`trace_to_target` replays only the supplied finite word and stops at the
first visited value below the original target. In the resolver it is
called only when its starting checkpoint is at or above that target.
Every unfinished source therefore either produces a smaller checkpoint
still above the target or closes the original descent obligation.

Clipping is essential for the completeness proof, not merely an
optimization. A valid source certificate might pass below the original
target and finish above it while still finishing below its own starting
checkpoint. The supplied regression 13→20→10→5→8 with target 7 correctly
clips at 5 and rejects the uncut purported result at 8.

Every source begins at current>=target>1. If its actual prefix reaches
one, that value is already below target and replay returns immediately.
The stopped-at-one convention is therefore respected. The final flat
transport check independently verifies strict descent relative to the
original input on the entire lifted cylinder.

## 4. Precise relative completeness

Let A_ell be the **certified acceptance set**

\[
A_\ell=\{n>1:S_\ell(n)\text{ returns a certified result}\}.
\]

These are acceptance sets, not domains of definition: every S_ell is a
total partial selector, including its explicit gap and terminal outcomes.
Inheritance proves A_ell is contained in A_(ell+1).

The following relative-completeness statement is valid:

> If a positive n>1 has an actual first-descent witness within T shortcut
> steps, then S_T(n) returns a certified result.

A convenient induction statement P(T) quantifies over every n with any
descent witness at a time t satisfying 1<=t<=T. The T=0 statement is
vacuous. At level T, an inherited success already suffices. Otherwise
the resolver computes its finite initial phase. If that phase contains
the known crossing below n, clipping closes the target.

If a transfer remains unfinished, its concatenated replay has consumed
j>=1 actual steps with j<t. Its current checkpoint is

\[
y=C^j(n)\ge n,
\]

while the known endpoint C^t(n)<n is a descent witness from y in
t-j<=T-1 steps. The induction hypothesis makes the requested source
S_(T-1)(y) succeed. If its supplied word extends through the original
crossing, clipping closes there. Otherwise its complete word advances j
by a positive amount while keeping j<t, and the same argument applies
again. A source gap cannot occur, and only finitely many such unfinished
advances are possible.

Soundness of returned certificates gives the reverse containment, hence

\[
\boxed{\bigcup_{\ell<\omega}A_\ell
=\{n>1:\exists t>0,\ C^t(n)<n\}.}
\]

The terminal input n=1 must be excluded from this equality. A reported
terminal outcome is not a positive-time first-descent certificate.

This is relative completeness for a recursively enumerable property.
It does not prove that the union contains every n>1, provide a known
computable successful-level bound for every input, or decide the
complement. Universal coverage is still equivalent to the missing global
first-descent assertion.

## 5. Resolved review findings

### Exact source provenance is now checked by default

In the initial snapshot, `clipping_witness` was accepted with source level
zero, source start 13, and source word `1001`, although `resolve(13,0)`
returns a certificate with word `10`. Both are valid arithmetic
certificates, but only the latter is the precise frozen selector output.

The final checker has `verify_provenance=True` by default. It replays
`resolve(current, source_level)` and requires certified status, the exact
source certificate, and the exact source name. The foreign supplied tail
above is now rejected in default mode. It remains accepted when the caller
explicitly chooses `verify_provenance=False`, which establishes arithmetic
transfer soundness only. The result records this distinction in
`source_provenance_checked`.

The resolver's internal `_closed` path uses arithmetic-only validation
because its sources have just been obtained from the actual lower-level
calls. This avoids recursively replaying provenance inside construction.
Public provenance replay calls the same independently total explicit-stack
resolver, so the fix does not introduce a Collatz-dependent termination
assumption or a recursive Python evaluator.

Cold-cache public checks of generated witnesses at (159,1), (327,2), and
(1819,3) all pass with source provenance reported as checked. Changing a
source name rejects the witness in default mode while preserving its
acceptance in explicitly arithmetic-only mode.

This verifies the source provenance of the presented transfer. It need
not assert that its complete top-level certificate is the canonical output
of `resolve(anchor, level)` when that call would return an inherited
certificate first. This distinction does not affect arithmetic soundness
or membership in the level's certified acceptance set.

### Malformed transport structures are now rejected

In the initial snapshot, replacing a valid transport's `blocks` with
`(42,)`, `None`, or `"bad"` caused `TypeError` during dataclass
serialization. The final checker converts the expected structural
exceptions into an explicit malformed-transport rejection.

All three cases were rechecked on a genuine generated witness in default
provenance mode and returned rejection without an exception. The revised
test suite also covers them in arithmetic-only mode, ensuring rejection
is not merely an earlier failure to establish provenance.

## 6. Executed checks

All ten tests in the final supplied suite passed. Additional read-only
probes confirmed cold-cache source provenance, strict rejection of a
changed source name, the explicit arithmetic-only mode, and rejection
of all three originally reported malformed structures. All 14 file hashes
recorded by the cycle-4 formal proof receipt remain unchanged.

The review's mathematical conclusions come from the dependency and guard
arguments, not from extrapolating the finite tested input ranges.

This review does not modify any built Lean module, audit log, or proof
receipt. Its conclusions about the Python hierarchy are mathematical and
implementation review results, not additional kernel-checked theorems.
