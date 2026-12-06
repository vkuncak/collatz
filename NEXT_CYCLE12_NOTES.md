# Next research task: direct post-connector tails and longer bridges

Status: future directions following the completed cycle-11 checkpoint.
The statements below identify proof obligations and finite read-only
probes. They are not added to the cycle-11 test or formal declaration
counts. Preserve all completed source files and receipts.

## 1. Direct tail after a connector

Cycle 11 requires a nonempty expanding-phase list after its maximal
even connector. An odd connector endpoint congruent to 1 modulo 4
instead begins an alternating tail. Permit an empty second phase
list in precisely this post-connector case, followed by a nonempty tail.

The existing slope bound should remain
2ell<15Q+36b. Its two-tail comparison used v<u_2 for a nonempty
expanding second list. With an empty list v=u_2, the strict tail
inequality u_2^3<x_2^4 still gives v^3<x_2^4, hence the same
K<14B+25b<=39B estimate. Check every branch before claiming
complete parsing, especially connector-terminal success, exhaustion,
maximality, and the original target.

A candidate uniform family is

\[
W_t=P_2^t\,A\,T_{t+2},
\qquad A=P_5T_1\,0,\quad t\ge3.
\]

Its full multiplier is

\[
(9/8)^t(729/512)(3/4)^{t+2}
=\frac{6561}{8192}(27/32)^t<1.
\]

The exact cutoff supplies final original-target descent. The bridge
expands, so neither the first tail nor the connector has already
closed the original target. Its odd endpoint immediately begins a
tail and is rejected by the cycle-11 raw grammar.

A preliminary candidate is the 28-bit class with residue 74,680,315,
cutoff 4, and full endpoint 35,927,551 at the least member.
Finite read-only probes for t=3..10 and three lifts show S_t gaps,
S_(t+1) successes, and cycle-11 public gaps. These are candidate
evidence, not a uniform minimum-tier theorem. Audit every frozen
direct family, both pullbacks, the suffix bank, and the pumped source.
The expected exact tier is t+1, not the t+u+2 formula for a nonempty
final expanding group.

Do not infer that the entire reset family descends just because this
extension removes its j congruent to 6 modulo 8 syntax obstruction.

## 2. Unbounded connector lengths within named expanding bridges

Consider

\[
A_{H,b}=P_HT_1\,0^b,\quad b\ge1,\qquad
\mu_{H,b}=\frac{3^{H+1}}{2^{H+b+3}}>1.
\]

A longer connector has one contiguous multi-zero block, rather than
only one occurrence of 00. A compatible frozen bank prefix might end
at any position in that block. Show that its composite multiplier is
at least the final expanding multiplier, ruling out all those possible
bank stops. Recheck the opposite prefix direction and the pumped source's
separated multi-zero blocks. The proposed exact tier is t+u+2.

The suggested uniform specialization is

\[
H=2b+3,\qquad
P_2^t A_{2b+3,b}P_2^uP_hT_{2h},
\qquad h\ge t+u+b+2.
\]

Here mu=(9/8)^(b+2). A shifted n+5 calculation may prove uniform
contraction and unbounded required final-tail work. The actual final
tail also implies n>3^(2h), which should force b<=bitlength(n).
Prove each inequality with its precise domain.

Twelve read-only probes through the existing generic connector APIs
used b=2,3,5,8 and (t,u)=(0,0),(2,0),(0,2). They support the candidate
and expected tiers, but are outside the completed replay receipt.

## 3. Implementation and verification requirements

- Use new component directories; leave every cycle-11 source frozen.
- Keep the entire cycle-11 public selector as fallback.
- Separate generic soundness/completeness from named-family exact tiers.
- Carry the full affine cutoff, original target, connector cap, and
  maximal-run endpoint parity through both flat and compressed checks.
- Include malformed records and genuine residual gaps as controls.
- Prove the new parser's measure without an assumed descent or tier search.
- Keep finite evidence, paper proofs, and internal Lean claims separate.

The formal next bridge is independent: prove the closed division/bit-length
clipping formula equal to the internal least-crossing definition, then
connect serialized records and the concrete checker/compiler to the
existing mathematical certificate interface.

Universal first descent, a universally successful input-derived tier,
and a global progress argument remain unproved.
