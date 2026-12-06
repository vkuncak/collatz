# A certificate-guided ordinal measure below omega cubed

## State and invariant

Use legal words LwR from the mixed-base system. Let val(w) be their positive
integer value, and A(w) the exact administrative normalization length proved
in rewriting/REPORT.md. A is computed by scanning the finite input word;
it does not require a Collatz orbit to terminate.

An augmented state (a,r,w,c) has a positive anchor a>1, a checked residue
certificate c covering a with k>=1 arithmetic steps, and 0<=r<=k. Its semantic
invariant is val(w)=C^(k-r)(a), evaluated from the finite affine prefix in c.
If val(w)=1, the machine is terminal even if the unused certificate suffix
describes further unrestricted iterations.

Define the finite Cantor polynomial

    Phi(a,r,w,c)=omega^2*a + omega*r + A(w) < omega^3.

It has three different kinds of strictly decreasing transitions:

1. An administrative rewrite preserves a and r and decreases A by exactly 1.
2. A dynamic rewrite fR->R or tR->2R is allowed only when r>0. It simulates
   exactly one shortcut step and reduces r by 1. A may grow by any finite
   amount, which cannot offset the decrease in the coefficient of omega.
3. At r=0, the certificate proves val(w)=m<a. If m>1 and a new checked
   certificate for m is supplied, renew the state to (m,k_new,w,c_new).
   The omega^2 coefficient decreases. Neither the new block length nor the
   new finite administrative cost needs a fixed uniform bound.

The actual integer can grow during a block. The comparison at renewal uses
the original anchor, never only the immediately preceding integer. These
facts are checked in checkpoint.py on every generated event.

## Unconditional theorem and conditional progress

The augmented transition relation just specified is well-founded, regardless
of whether every integer has a certificate: every transition strictly lowers
Phi. This is a theorem about a restricted, annotated machine.

At a state with r>0 and val(w)>1, some legal rewrite is available. If there is
a ternary digit, the leftmost ternary either immediately follows L or has a
binary predecessor, giving an administrative redex. With no ternary digits,
the final binary digit gives a dynamic redex. Infinite administrative
stalling is impossible because A decreases. At r=0 the anchor has decreased,
but renewal needs a new certificate. A missing certificate is an unresolved
coverage state, not successful termination.

If an independently total selector supplies an accepted certificate for
every a>1, every nonterminal state can progress. Well-foundedness then forces
arrival at 1, proving Collatz. Existence of such complete certificate coverage
is itself equivalent to first descent by the arithmetic checker theorem.
Consequently this construction exposes rather than solves the missing
mathematics. Running until 1 to define the selector would be circular.

The executable default selector is independently total and searches no orbit,
but returns None outside the known symbolic families. It reports
coverage_gap for starts such as 7 and 27. A separate bounded-search selector
is included only as an experiment that checks long finite traces, including
27. The trace records all ordinal coefficients and the original anchors.

## Why this is useful for the large-ordinal program

Unbounded certified block lengths and unbounded administrative costs already
fit below omega^3. A larger ordinal is unnecessary for these two sources of
complexity. The unresolved work concerns coverage or a different
representation-sensitive obligation system with its own independently
proved progress theorem. This does not exclude a useful larger-ordinal
approach; it locates what such an approach must add.

## Reproduction

    python3 -m unittest collatz_ordinal.integration.test_checkpoint -v
    python3 -m collatz_ordinal.integration.checkpoint

The ordinal and semantic argument above is a paper proof. Python assertions
verify individual traces; no claim is made that this entire machine has been
formalized in Jech or checked by Lean.
