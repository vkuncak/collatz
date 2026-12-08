# Recovery of the final Collatz research notes

Date: 8 December 2026.

## Outcome and provenance

The previous research conversation reached its length limit. The user supplied
its generated report and a short collection of later progress messages to
recover work that might not have reached the report or repository.

The attached `collatz_ordinal_report.pdf` is identical to
[`research_report/collatz_ordinal_report.pdf`](../../research_report/collatz_ordinal_report.pdf):

- size: 1,636,888 bytes;
- pages: 305;
- SHA-256: `02dc65885b11466ec18a8e46771af01d3be00ef41188c16e2be6e5d7b6f604db`;
- document date: 7 December 2026;
- frozen research-source snapshot: `cf3019338266c720037660da2b5e70965ac04706`.

The recovered repository baseline is
`b8b503f677b09b732b8782438d9797366065ca09`, after the merges of PRs #21 and
#22. The PDF's snapshot identifies supporting research sources, not the
latest merge commit; this difference is intentional in the report's existing
provenance scheme.

The supplied `more-notes.md` is preserved byte-for-byte as
[progress-notes.md](progress-notes.md), with SHA-256
`5612d34cae246599b5ac6ee818ac8dd76350b8219bfcbf2a93f3ebcd9995ccb8`.
Its statements are attributed to the preceding session, not asserted as
newly verified results by this recovery.

The recovery inspected main, fetched remote branch tips, the most recently
updated PRs, the report's final research sections and appendices, and the
supporting approximation/phase/carry components. No later proof of the
announced results was located. This does not establish that the earlier
session never produced such a proof locally; its unpublished execution state
was not available for this recovery.

## Boundary between the report and the late notes

| Late statement in the supplied notes | What the report actually establishes | Recovery status |
|---|---|---|
| Every guarded checkpoint for every residual `r>=30` has a shifted numerator with a prime outside `{2,3,19}`, for each of four centers | Section 29.5, p.176, gives at least one simultaneous escape checkpoint in a sufficiently large surviving objective prefix, with an explicitly ineffective cutoff | Stronger theorem statement and proof not recovered |
| Every relevant shifted state retains a large cofactor after removing 2 and 3 | Section 30.2, p.177, proves exact source/cofactor and determinant identities | Quantitative source-specific lower bound not recovered |
| A support-weight bound charges primes even when their support varies | The report proves fixed-dictionary and fixed-support restrictions with explicit dependence on their sizes, and requires proposed extensions to account for any growth; it does not define the announced support weight | Definition, inequality, and proof not recovered |
| The prescribed residual source supports two separated resets without exhausting one source-height budget | Proposition 30.2, p.178, constructs one nonzero reset with two free parameters in a generic family expressly not asserted to be residual | Residual two-reset construction not recovered |
| The next useful estimate must use the moving terminal horizon and exact carry cell | Sections 24--25 and 32.11 already retain this as the outstanding source-specific exclusion problem | Consistent continuation objective; no new carry exclusion established by the notes |

The clearest boundary is Section 32.11, pp.192--193: it proposes the
source-specialized equation (32.9) and a second separated phase change as
the **next candidate** to formulate, prove or refute. The supplied progress
notes describe outcomes of work beyond that proposal.

## Exact mathematical setup to retain

The normalized residual source is

\[
L=2\cdot3^r+1,\quad N=2^L-1,\quad
H=\frac{3^{L+2}+c_r}{64},\quad b=v_2(H),\quad z=H/2^b,
\]

where `c_r=13` for even `r` and `c_r=29` for odd `r`.
Here `N` is the original descent target and `z` is the normalized odd
checkpoint; they must not be identified.

For actual odd states `y_i` starting from `z`, let
`a_(i+1)=v_2(3y_i+1)`, `S_i=sum_(j=1)^i a_j`, and

\[
B_n=\sum_{i=0}^{n-1}3^{n-1-i}2^{S_i},\qquad
2^{S_n}y_n=3^nz+B_n.
\]

The benchmark's four centers are
`C={1,5,7,5/3}`. For reduced `c=u/d`, the integer shifted numerator is
`Z_c(y)=dy+u`. Thus the four quantities are
`y+1`, `y+5`, `y+7`, and `3y+5`.

The reduced chronological completion and its source error are

\[
R_i=\frac{B_i+c_i2^{S_i}}{3^i}=\frac{P_i}{D_i},\qquad
E_i=v_2(z+R_i),\qquad C_i=\frac{P_i+zD_i}{2^{E_i}}.
\]

The established account is

\[
2^{E_i}C_i=P_i+zD_i.
\]

Substituting the residual source gives equation (32.9):

\[
2^{6+b+E_i}C_i=2^{6+b}P_i+(3^{L+2}+c_r)D_i.
\]

Two such equations share the same source. Eliminating it yields the
existing determinant identity; nested congruences must not be charged as
independent precision gains without an additional argument.

The existing original-target barrier equivalence applies to complete actual
words with `r>=4` and `1<=n<=3L-2`. In its notation,

\[
U_i=\lfloor(L+i+2)\log_2 3\rfloor-(L+6+b),
\]

For a complete actual word in this range, survival above the original target
is equivalent to `Gamma_0=3^(L+2)/2^(L+6+b)>1` and every `S_i<=U_i`.
The main moving objective is `n=floor(17L/8)`. These are established report
hypotheses, not a recovered statement of the late `r>=30` theorem.

At total `s=S_n`, complete actualness includes the terminal oddness bit:

\[
B_n\equiv 2^s-3^nz\pmod{2^{s+1}}.
\]

Equivalently, with `F_n=B_n/2^s`, `lambda=3^n/2^s`, and `Y_*` the least
positive odd integer above `lambda*z`, Proposition N.13 (p.279) requires

\[
F_n=(Y_*-\lambda z)+2J,\qquad J\in\mathbb Z_{\ge0}.
\]

With an actual prefix ending at `x` and a candidate backward suffix starting
at `Z`, Section 25.1 asks whether the exact middle numerator
`2^u Z-3^m x` belongs to the ordered attainable set `A_(m,u)(Ubar)`.
Membership in an interval containing that set or approximate real proximity
to a carry does not establish membership in the discrete set.

## Why the older reset does not certify the late claims

The report's Proposition 30.2 takes

\[
z_{j,h}=\frac{2^{6j+5}h-11}{3},\qquad
j\ge0,\quad h>0,\quad h\equiv1\pmod{18}.
\]

Its initial valuation word is `(1)(1,2)^(2j+1)`. With the stated center
labels it has one nonzero reset, followed by a zero-defect run. Its two
completed rationals are `1` and `11/3`, and its exact source cost is
`3z_(j,h)+11=2^(6j+5)h`. The outgoing cofactor is `h`.

Taking `h=19^k` permits an arbitrarily large outgoing cofactor supported
on `{19}` after removing 2 and 3. Consequently a cofactor lower bound alone
cannot establish escape from `{2,3,19}`. The announced stronger result needs
an additional quantitative argument. The existing generic family is not a
counterexample to a correctly restricted residual theorem, and it is not a
proof of the announced residual two-reset construction.

## Proof material needed for the next round

1. State the checkpoint horizon, quantifiers, actualness conditions, and all
   retained original-target guards of the claimed cofactor/prime theorem.
2. Specify the real logarithmic form, prove it is nonzero, identify all
   algebraic heights and exponents, cite the quantitative theorem actually
   used, and certify the constants needed for the cutoff `r=30`. The notes
   do not identify the logarithmic-form theorem by name.
3. Define the support weight and prove its inequality with the full cost of
   changing primes, rather than reusing a fixed-support count unchanged.
4. Give the residual two-reset parameter family, separation, exact valuations,
   source-height accounting, and proof of every relevant guard. Compare its
   source-bit conditions before treating precision increments as independent.
5. Reconcile the results with the exact terminal carry condition at the moving
   objective. Record any new exclusion relative to the existing same-source,
   same-horizon, same-total baseline.

Until that material is recovered or independently reconstructed, preserve
the notes as **reported later claims with missing proofs**. Their absence
from this snapshot proves neither that the claims are true nor that they
are false.

## Checks and scope of this recovery

The PDF was extracted with layout and page breaks retained. Pages 173, 177,
178, and 192 were inspected visually where superscripts were ambiguous.
In particular, the suggested residual progression is `r=4+2^54*j`, not
`r=4+254*j`; the unit-equation bound contains `18^9`, not `189`.

Two separate ordinary reviews agreed on the report/notes boundary. One
review also rederived the determinant/source identities and tested finite
examples of the existing generic reset. Those exploratory checks are not
used to certify any of the missing uniform results, and their transient
test counts are not added to the repository's frozen research receipts.

The [recovery receipt](recovery_receipt.json) records attachment hashes,
repository observations, and the integrity checks actually performed.
No new research theorem, report rebuild, historical research-suite replay,
Lean build, external peer review, or universal convergence claim is made.

For future sessions, use [CONTINUATION.md](../../CONTINUATION.md) and
[AGENTS.md](../../AGENTS.md). Complete arguments belong in repository sources;
chat can then report the outcome and its commit/PR link without reproducing
the recorded material. Existing chat messages are not removed by this process.
