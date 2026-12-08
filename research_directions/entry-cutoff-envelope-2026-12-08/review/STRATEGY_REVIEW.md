# Independent strategy review of the general-cutoff envelope

Date: 8 December 2026. Reviewer: parallel source-strategy workstream.
Parent checkpoint: `d47c63095e608ea2668aef52ec867f17a90574c1`.

**Outcome: accepted with its stated hypotheses.** The complete ordinary
proof in `../CUTOFF_ENVELOPE.md` and its report fragment agree. The
general cutoff, the change of maximizing endpoint at D=9, the common
phase compensation, and the conditional depth-nine contradiction are
valid. Neither source weight premise is proved by these results.

## 1. Scalar endpoints and the retained first-block ledger

The scalar lemma correctly includes all boundary cases. For D>=7,
`-lambda<c_D<=c_7<1/108`. At the closed phase endpoints
`1/2<=f<=1`, the value at ell=1 strictly exceeds the values at ell=0
and ell=2. Positive second differences for ell>=2 then reduce the
maximum on the entire integer interval to ell=1 or ell=delta. This
argument also covers delta=2 and delta=3, where the convex interval
has only one or two points.

The common source contract supplies `delta_p>=65` and a complete first
stop `tau<q`. The new ledger retains `7<=D<delta_p`, so the removed
first block contributes no weight selected by anchor slack at most D.
Its first visit cancels exactly once. Later blocks use
`d-ell_0` visits and at most `V-delta_p+ell_0` downward variation.
The initial carry and this variation credit are optimized together;
the scalar boundary is not asserted as a separate upper bound on the
initial carry. The original coefficient, incoming carry, and partition
remain unchanged. Truncation at q+1 uses no valuation or guard there.

The cutoff transition is checked on both sides. At D=7 the inherited
delta>=54 condition selects the long endpoint. At D=8,
`c_8=401/995328` is positive and
`276c_8-1/9=7/82944>0`, so delta>=277 is sufficient for that
endpoint. At every D>=9, `rho_D<lambda`, and both the decreasing
sequence A_ell for ell>=1 and the negative linear term select ell=1.
Continuing the D=7 long-endpoint formula at D=9 would be invalid;
both the written proof and negative controls identify this explicitly.

## 2. Phase compensation

The exact floor identity is

\[
\mathcal V-\delta_p=(\kappa-1)d+\theta_p-\theta_q.
\]

Its entry phase is the same phase in `f_p=2^(-theta_p)`. For D>=9,
the convex function `rho_D theta+2^(-theta)/9` on [0,1] has endpoint
values `1/9` and `rho_D+1/18<=1/9`. This gives the stated joint
bound without treating the two entry-phase terms independently.
Dropping `-rho_D theta_q<=0` is in the correct direction. Closed
interval endpoints are harmless relaxations of the actual fractional
phases. The argument also applies to positive formal profiles retaining
those original coefficients; it makes no source-residue claim.

The independent checker tests this inequality on algebraic phases
`theta=j/64` using an exact rational equivalence,

\[
2^j\bigl(1-9\rho_Dj/64\bigr)^{64}\ge1.
\]

It uses no floating logarithms and is separate from the canonical
checker's rational logarithm-interval calculations. These controls
calibrate the identity; convexity supplies the uniform proof.

## 3. Conditional contradiction and its scope

The D=9 constants and strict-loss transfer are consistent:

\[
\rho_9=111637/11197440,\qquad
\text{upper slope}=319261/25505280,
\]
\[
\text{boundary}=1234261/11197440,
\quad
G_9(m)=\frac{166643}{15940800000}m
-\frac{48184418389}{6998400000}.
\]

The exact gap is positive at 658614 and negative at 658613. The
comparison `100304/48=6269/3<2100` proves the count implication.
The nonbase size comparison uses monotonicity and the small comparison
index r=12, without constructing a nonbase source trajectory.

The proof and report preserve the complete actual feasibility,
critical-total, and k=9 no-suffix central endpoint hypotheses. They
do not infer those future conditions from a guarded prefix. The
depth-seven and depth-nine source conditions count different anchor
classes, so the larger numerical allowance is correctly not described
as a pointwise weakening of the previous condition. The final source
task explicitly refers to the **actual continuation** satisfying the
retained endpoint, not merely a compatible formal suffix interval.

## 4. The 910-word coarse vocabulary and inverse precision

Positive internal words of length ell<=3 and total at most nine are
counted by `binomial(9,ell)`, including the empty internal word.
The sum is 130. With a guarded crossing, its last valuation is at
most `sigma+(U_b-U_c)<=5+2=7`. Thus 910 is a valid coarse envelope,
and the total valuation is at most 16. It is not asserted to be the
exact number of admissible phase words or actual-source words.

The independent exact phase controls verify containment in that
envelope, including boundary phases. The total sixteen can occur in a
guarded formal block; this observation asserts no source realization.
The final crossing at q+1 retains its separate guard requirement.

At any selected D=9 anchor, the inherited depth bound is
`K>=3^r-38>bit_length(j)` for nonbase parameters; the initial anchor
cannot be selected because its slack is at least 65. The already
proved common-slope theorem applies to every such sixteen-bit word,
since its uniform precision is 55 bits and the full incoming prefix
is retained. These facts give local inverses, not a bound on their
successive zero refinements.

## 5. Validation and the resolved documentation issue

All **36,873** canonical cutoff assertions were replayed without
rewriting the component receipt. A separate independent review driver
passed **12,037** exact controls. The canonical suite uses selected
guarded cuts of the actual base source and labelled formal profiles;
its base cuts are not the declared full q. No frozen suite, nonbase
full trajectory, Lean replay, or external peer review was performed.

The review identified one verification-scope overclaim in the draft:
its text attributed a guarded formal source-count obstruction to the
new checker, which only supplied endpoint-selection negative controls.
The final text now correctly attributes that obstruction to the frozen
first-block component. Its inherited values `L=163`, `m=330`, and
`W_(<=7)=11469312` also imply `W_(<=9)>2100m`; no new trajectory
test is claimed. The promoted checker-scope note also no longer calls
the component scratch work. These corrections do not alter the ledger.

`strategy_review.json` binds the reviewed proof, report fragment,
canonical checker and receipt, the independent review artifacts, and
the relevant frozen dependencies. Hash binding identifies the reviewed
versions; it is not a substitute for the proof review above.
