# From a source carry contradiction to a complete Collatz proof

Date: 8 December 2026. Published baseline:
`e731a87a42f0c29361c10958a13299b836807c8e` (merged PR #34).

## Recovery and status

This is a fresh reconstruction from the preserved conversation and the
published repository after the execution workspace reverted to an older
snapshot. The unpublished local snapshot `61b44857a0f48291e390d610b0877e582c88dbf0`
was unavailable on recovery. This file is not claimed to reproduce its
bytes, and its former finite-check counts are not reused as current
verification. The adjacent checker records a new, reproducible run.

The ultimate goal is a proof for **every positive integer**. This note
proves the exact logical closure statement that would finish such a
proof, identifies its unproved coverage premises, and gives a formal
control showing why a small carry alone does not force coefficient
crossing. It does not prove Collatz or claim that the missing premises
are close to completion.

## 1. The retained source contract

Use the shortcut Collatz map

\[
T(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd}.
\end{cases}
\]

Retain

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,\quad H_r=2z.
\]

The original descent target is `N`. The clock used for the current
source calculation starts at `H_r`; `z` is at time one, and the odd
checkpoint `y_i` is at time `1+S_i`. The certified valuations are

    P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1), p=16, S_p=51.

With `kappa=log_2(3)`, set

\[
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\delta_i=U_i-S_i,\quad f_i=2^{-\{(L+i+2)\kappa\}},
\]
\[
\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}}=\frac{2^{\delta_i}}{f_i},
\quad e_{i+1}-e_i=\frac1{3\Gamma_i},
\quad y_i=\Gamma_i(2^L+e_i).
\]

The horizon and cut remain

\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad d=\lfloor3m/4\rfloor,
\quad q=p+d,\quad \Delta e=e_{q+1}-e_{p+1}.
\]

The inherited actual guard/barrier equivalence is used only in its
proved range `r>=4`, `n<=3L-2`. A guarded actual prefix through `q`
does not provide a future critical total `S_n=U_n`, central-band
membership, or any guard at `q+1`. Terminal oddness must still hold
for a valuation word to be the actual source word.

For a retained feasible strict-loss failure, the necessary lower bound is

\[
\Delta e>\frac{34703m-12194703}{1800000}.
\tag{1}
\]

The [merged terminal-depth proof](../../renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md)
gives upper certificates that would contradict (1) if their prescribed-source
count hypotheses were established. Those hypotheses remain open.

## 2. A precise closure theorem

A *sound smaller-input certificate* for an integer `x>1` consists of
an integer `u` with `1<=u<x`, nonnegative integers `a,b`, and a proved
identity of **actual shortcut iterates**

\[
T^a(x)=T^b(u).
\tag{2}
\]

All integer, positivity, valuation, and branch conditions needed to
verify (2) belong to the certificate. A rational or formal affine path
without those conditions is not such a certificate. Actual strict
descent is the special case `b=0`, with `T^a(x)=u<x`.

### Theorem 1. Relative certificate closure

Let `R` be any subset of the integers greater than one. Suppose:

1. Every `x>1` outside `R` has a sound smaller-input certificate.
2. Every `x` in `R` has a sound smaller-input certificate, possibly
   supplied by a different source-specific argument.

Then every positive integer reaches one under `T`.

**Proof.** Use strong induction on `x`. The assertion is immediate for
`x=1`. For `x>1`, the applicable coverage hypothesis supplies (2),
where `u<x`. By the induction hypothesis, `T^c(u)=1` for some `c`.
Every later point on the trajectory of `u`, including `T^b(u)`, also
reaches one: before its first visit to one this follows by taking the
remaining segment, and after that visit it follows from the cycle
`1 -> 2 -> 1`. Thus `T^a(x)=T^b(u)` reaches one, and so does `x`.
The smaller endpoint need not belong to `R`. QED.

Equivalently, one may require descent certificates in both clauses.
The more general formulation retains the repository's certificate
mechanism connecting an input to a later point of a smaller input's
trajectory. Neither clause is proved universally by this theorem; the
statement identifies the exact coverage obligation.

### Application boundary

To take the present source family as a frontier, one must prove that
every integer outside that frontier has a sound certificate, and that
every integer inside it has the required source reduction. The repository
has not proved that the prescribed progression
`r=4 mod 2^54`, or even the broader collection `N_r=2^(2*3^r+1)-1`,
is a counterexample-complete frontier. Such a coverage premise cannot
be inferred from the existence of finite certificates, many explicit
families, or one conditional central-band exclusion.

For a source reduction of an original `N_r`, the known forward source
prefix must be connected to the current clock at `H_r=2z`, and the
new certificate must reduce below **N_r**. Reducing below `z` alone
would not suffice. The exact source prehistory is treated separately
in the arithmetic contribution to this checkpoint.

## 3. The missing implications are separate

| Gate | What the argument must establish | Present status |
|---|---|---|
| Source carry/count bound | Bound the weighted expensive renewals for every actual candidate satisfying the stated prefix guards and any additionally invoked endpoint hypotheses. | Open. |
| Retained endpoint contradiction | Combine a proved source upper bound with (1) under the full feasibility, critical-total, arithmetic endpoint, and no-suffix central-band assumptions. | Conditional on the source bound; already excluded subclasses retain their stated scope. |
| Other endpoints and totals | Treat other bands, lower cumulative totals, and all remaining endpoint alternatives, or replace that case split by a stronger valid descent argument. | Open. |
| Crossing or direct descent | Force an actual original-target reduction within the transfer theorem's valid budget, or supply an independent sound descent certificate. | Open; a carry estimate by itself is insufficient. |
| Parameter coverage | Cover residual parameter classes outside the certified progression and every exceptional case required by the chosen frontier. | Open beyond the recorded certified cases. |
| Complementary coverage | Supply sound smaller-input certificates for every integer outside the frontier, or an equivalent exhaustive well-founded reduction. | Open. |

Some gates may be bypassed by a stronger theorem, but they cannot be
silently discarded while claiming that this strategy has proved every
integer reaches one. An average or density-one statement would also
need a separate pointwise argument for all remaining integers.

## 4. A small-carry formal continuation with no crossing

This control deliberately drops actual terminal oddness after `P`.
It retains the original source value, prefix, target, coefficients,
and positive affine recurrence. It is not a critical-total completion
or a candidate counterexample to Collatz.

### Proposition 2. The all-one formal continuation

Keep the actual positive checkpoint `y_p` and coefficient `Gamma_p`
at the end of `P`. Set every subsequent formal valuation to one. For
all integers `h>=0`, the resulting real affine continuation has

\[
S_{p+h}=51+h,\qquad
\Gamma_{p+h}=\Gamma_p(3/2)^h,\qquad
 y_{p+h}=(3/2)^h(y_p+1)-1.
\tag{3}
\]

Its slack is nondecreasing and satisfies `delta_(p+h)>=delta_p>=50`.
In particular the real checkpoints stay above `N` and the coefficient
never crosses below one. Nevertheless

\[
\boxed{\Delta e=\frac2{3\Gamma_p}
\left(1-(2/3)^d\right)<\frac1{36}<\frac m{60}.}
\tag{4}
\]

For the unchanged renewal partition through `q`, one has `B_*=0`,
and at most the final truncated block can have four visits or fewer.
Finally,

\[
U_n-S_n\ge50,
\tag{5}
\]

so this control fails the critical total `S_n=U_n`.

**Proof.** A formal valuation one applies `y -> (3y+1)/2` and
multiplies the original coefficient by `3/2`. Solving the affine
recurrence gives (3). Since `1<kappa<2`, every barrier increment
`U_(i+1)-U_i` is one or two. Subtracting the valuation one makes
slack nondecreasing. Also

\[
\delta_p=\lfloor(L+18)\kappa\rfloor-L-58
 >L/2-32\ge49.5
\]

because `kappa>3/2` and `L>=163`. Its integrality gives `delta_p>=50`.
The formal checkpoints increase from the actual guarded `y_p`, and
`Gamma_(p+h)>1` for all `h`. Summing the exact original-scale increments
for `h=1,...,d` gives (4). The bound `Gamma_p>24` is more than enough;
`m>=330` proves `1/36<m/60`.

In a one-valued block anchored at `a`, the internal total equals
`ell`, and its undershoot is `u=delta_a-ell`. Thus
`u+ell=delta_a>=50`, excluding the expensive set
`{ell<=3, u+ell<=4}` even for a final truncated block. A complete
static-barrier block has `delta_a+1>=51` visits, so only a truncated
last block can be short. Nondecreasing slack also gives (5). QED.

The base source `r=4` displays the missing actualness condition
immediately. Its actual valuation after `P` is two. The first formal
one-valued checkpoint is therefore twice the actual next odd checkpoint,
hence even. It violates the odd-checkpoint requirement at index 17.
The fresh verifier checks this directly with exact integers.

The proposition separates a carry estimate from coefficient crossing
in the stated real relaxation. It does not invalidate a theorem that
also assumes the critical total or exact actual source conditions, and
it does not assert that an actual orbit follows the one-valued path.

## 5. Verification and next task

The neighboring verifier checks exact geometric sums, affine recurrences,
integer barriers, renewal bookkeeping, critical-total failure, the base
oddness obstruction, and constants in the report's terminal-depth
transcription. All nonbase-sized phase controls are explicitly formal;
no nonbase source in the huge prescribed progression is materialized.
The ordinary arguments above establish the uniform claims; finite
controls do not establish universal coverage.

The next task remains a quantitative theorem for the prescribed source,
followed by whichever endpoint, crossing, parameter, and coverage gates
that theorem leaves open. PR checkpoints document progress;
they do not change the missing hypotheses.
