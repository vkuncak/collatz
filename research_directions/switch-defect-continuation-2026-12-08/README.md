# Interrupted cumulative envelopes and stronger survivor conditions

Date: 8 December 2026. Baseline:
[`b0234f391236798f318f0de75df55c8f0448aee7`](https://github.com/vkuncak/collatz/commit/b0234f391236798f318f0de75df55c8f0448aee7)
(merged growing-switch report, PR #28).
Branch: `research/switch-defect-continuation-2026-12-08`.

## New outcome

The previously excluded initial `(1,2)/(2,1)` family has been extended
to arbitrary valuation prefixes under cumulative caps, and then to
several separated or adjacent capped intervals. All remaining positive
valuations are allowed, subject to the same barriers and critical total.
The proofs give attained maxima and explicit central-band exclusions.

The occupation route has also advanced: a four-level count and an affine
bound charging every return by its length strengthen the necessary
conditions on a surviving actual word. A formal counterfamily shows why
scattered occurrences of the old pairs cannot replace the new cumulative
conditions.

The prescribed-source membership/coverage problem remains open. None of
these results proves that the actual source has a qualifying interval
partition, bounds its occupation from above, forces a coefficient
crossing, or proves universal Collatz termination.

## Retained contract

All results use the existing progression `r=4+2^54 j`, `j>=0`,
`L=2*3^r+1`, original target `N=2^L-1`, residual source
`z=(3^(L+2)+13)/128`, actual prefix
`P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1)`, `p=16`, `t=51`,
horizon `n=floor(17L/8)`, `m=n-p`, and critical total `s=U_n`.
The depth-nine central band and every feasibility condition remain fixed.
No suffix is fixed. The actual guard equivalence is used only for
`r>=4` and `n<=3L-2`. Definitions and complete statements are in the notes
below; an attained formal maximum never asserts source compatibility.

## Results and reading order

### 1. Arbitrary initial valuations with a source-sized allowance

[ENVELOPE_EXCLUSION.md](family/ENVELOPE_EXCLUSION.md) proves an exact
maximum when every exposed position satisfies

\[
S_{p+h}\le t+D+\lceil3h/2\rceil,\qquad
0\le D\le U_p-t-1.
\]

The allowance can be as large as
`floor((L+18) log_2(3))-L-59 >= (L-65)/2`. Immediate exits from the
old pair language and unrestricted pattern complexity are permitted.
At this maximal allowance the effective exclusion threshold is

\[
q_{\rm env}(m)=\left\lceil
\frac{36341(m-1)+2270000}{108477}\right\rceil,
\]

where `2q_env` counts positions. It fits before the declared cut for
`m>=550`, hence for every nonbase progression member. At `D=0` the
larger envelope family retains the earlier, smaller pair-family threshold.
A clipped optimizer handles larger allowances, without claiming that
the closed threshold extends to them. The formal asymptotic boundary
remains `q=m/3` with the stated near-completion qualification.

### 2. Interrupted or delayed caps, with an explicit restart cost

[INTERRUPTED_ENVELOPES.md](INTERRUPTED_ENVELOPES.md) lets each declared
interval `I_j=(a_j,a_j+2q_j]` use its own cumulative cap

\[
S_{a_j+h}\le U_{a_j}-1+\lceil3h/2\rceil
\quad(1\le h\le2q_j).
\]

The exact normalized residual contribution of that interval is
`10 f_(a_j)(1-(8/9)^q_j)<10`. Its beginning may follow arbitrary
uncapped valuations or a previous capped interval. For `J` intervals,
`K` capped positions, and `G` nonempty complementary intervals, an
explicit sufficient exclusion is

\[
\boxed{
108477K\ge72682(m-1)+1530000J+60000G+2950000.
}
\]

A useful corollary partitions the first `K=2 floor(3m/8)` positions
into at most `floor(m/200)` adjacent even blocks. If every block obeys
its cap, the central band is excluded for `m>=3049`, hence for every
nonbase certified source parameter. The proof allows linear growth of
the number of restarts. A two-block example exits the maximal single
initial cap at position `p+13`, showing additional formal coverage.
For any specified `J=o(m)` schedule, the asymptotic boundary is
`K=2m/3`; its below-threshold examples remain formal near-completions.

### 3. Stronger occupation and sign-change requirements

[OCCUPATION_SPAN_VARIATION.md](occupation/OCCUPATION_SPAN_VARIATION.md)
proves, with `E_v` counting exposed checkpoints having slack at most `v`,

\[
8E_0+4E_1+2E_2+E_3>
\frac{233093}{600000}m-\frac{324055155}{1000000}
\]

for every feasible failure of the strict aggregate-loss test. In
particular,

\[
E_3>\frac{233093}{9000000}m-\frac{21603677}{1000000}.
\]

The shallow-count slope improves from approximately `0.0200752` to
`0.0258992`. Four bits of slack at every exposed coordinate now suffice
for `m>=835`, improving the earlier sufficient cutoff `1098`.
The weighted criterion transfers to actual visits to `[N,3N)`,
`[N,5N)`, `[N,9N)`, and `[N,17N)`.

The universal affine separation

\[
|D\log_2 3-w|\ge\frac1{41}
-\left(\frac{65}{41}-\log_2 3\right)D
\]

holds for every positive integer `D` and integer `w`. Summing it over
every shallow return, including long returns, yields the new necessary
sign-change count

\[
V\ge\max\left\{0,\left\lfloor
\frac{16151369}{196308000000}m-
\frac{3004089041}{21812000000}\right\rfloor\right\}.
\]

The coefficient signs refer to changes of the original multiplicative
coefficient. A contrary prescribed-source occupation or sign-change
upper bound would exclude the band; such an upper bound is not supplied.

### 4. A limitation that rules out a tempting count-only extension

[SCATTERED_SWITCH_LIMITATION.md](review/SCATTERED_SWITCH_LIMITATION.md)
constructs, for `m>=349`, a formal profile `S_i=U_i-1` at every new
nonterminal position. Its real endpoint is inside the central band and
it contains more disjoint `(1,2)/(2,1)` slots than the old initial-block
exclusion threshold. Thus positions and cumulative heights matter.
Endpoint integrality and the full prescribed-source congruence are not
asserted; this is an obstruction to a relaxed formal count-only argument.

## Proof, computation, and review

Each uniform statement has an ordinary proof. The four new finite drivers
test formulas, exact rational premises, small exhaustive classes, and
explicit controls. Their assertion counts are bookkeeping, not counts
of uniformly covered cases. The independent rerun of the interrupted
suite is recorded separately and is not counted a second time.

| Driver | Exact assertions | Principal finite scope |
| --- | ---: | --- |
| [verify_envelope.py](family/verify_envelope.py) | 13,768 | 252 envelope families; 19,305 compositions; clipping; base calibration |
| [verify_interrupted.py](verify_interrupted.py) | 7,528 | 248 schedules; 20,800 compositions; 1,050 interpolation steps |
| [verify_occupation_span.py](occupation/verify_occupation_span.py) | 34,322 | Power certificates; 61 contracting-return comparisons; counts and rounding |
| [verify_review.py](review/verify_review.py) | 1,259 | 78 synthetic phase profiles; scattered-slot and frontloading controls |
| **Total, excluding duplicate reruns** | **56,877** | Finite exact checks supporting the separate written proofs |

The [integration review](REVIEW.md),
[initial-envelope review](review/ENVELOPE_REVIEW.md),
[interrupted-envelope review](family/INTERRUPTED_ENVELOPES_REVIEW.md), and
[occupation review](review/OCCUPATION_SPAN_REVIEW.md) record independent
internal assistant checks. They are not external peer review or Lean
verification. [validation.json](validation.json) records the actual
replays, source bindings, and preservation checks.

Run the complete current-round verification from the repository root:

```sh
python research_directions/switch-defect-continuation-2026-12-08/validate.py
```

Earlier research components and receipts remain frozen. This component
records the original research milestone separately from report integration
and repository reorganization. The [report entry point](../../research_report/README.md)
identifies the current edition and its separate build/validation record.
The component's integrity checks retain the preceding 337-page edition's
research dependencies without replaying historical research suites or
Lean proofs.

## Next decisive task

Prove that every actual candidate in the declared contract either has
an interval cover satisfying the exclusion inequality, fails a barrier,
or violates one of the strengthened occupation/return conditions. An
upper bound on cap violations or on the minimum required restarts for the
prescribed source could provide this bridge. A mere switch count or a final-only
division bound cannot substitute for the all-prefix hypotheses.

The strategic objective remains an actual original-target coefficient
crossing within the proved safe budget. The new exclusions still leave
other interval profiles, carry bands, deficient totals, and residual
parameters. See [CONTINUATION.md](../../CONTINUATION.md) for the full
checkpoint and retained limits.
