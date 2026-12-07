# Residual carry exclusion: reconciliation of four angles

## The objective has not changed

The first task is to exclude every actual surviving deficient word from the
prescribed residual source at `n=floor(17L/8)`. The original target is
`N=2^L-1`, not a later checkpoint. All results retain the complete source
filter when they refer to an actual trajectory. The uniform task, and the
Collatz conjecture, remain open.

This continuation branches in four directions and then continues the
strongest common question: which integers inside the permitted interval
actually belong to the ordered middle-offset set?

## Comparison by what each angle proves

| Angle | Established contribution | What it does not supply |
|---|---|---|
| Parameter cylinders | Explicit inverse of the existing checkpoint isometry; exact normalization cost and identity for the first failed source bit | A small ordinary parameter does not bound the high digits of a candidate inverse representative |
| Exact forward/backward bridges | Complete discrete membership criterion, exact branch cutoffs, short finite exclusion certificates, and an explicit theorem on the broad band retained at bounded suffix depth | A bounded-depth surviving branch is not an actual middle word; complete forward decoding is trajectory replay |
| Barrier slack | Exact weighted occupation coordinates; sharp binary loss optimization; a uniform two-off-barrier-checkpoint restriction at the critical total | Small carry does not imply low factor complexity, and the new constant-size cap need not improve an already conditioned prefix bound |
| Source-conditioned extrema | Exact lower and upper offsets for every censored cylinder; width greater than two with thirteen unknown steps after an exact prefix, or fourteen after a censored cylinder | Even the sharp real hull does not decide its discrete holes |

The source components are separate research branches:

- `research/residual-parameter-cylinders`;
- `research/residual-prefix-suffix`;
- `research/residual-slack-profiles`;
- `research/residual-carry-reconciliation` (this synthesis and report).

The reconciled branch contains the reviewed source components. The other
branches preserve the separate lines of inquiry; they need not be merged
again after the reconciliation PR.

## The common exact object

After a known actual prefix with endpoint `x`, and a proposed exact backward
suffix with predecessor `Z`, define

    m = number of missing odd steps,
    u = missing division total,
    barU_i = U_(p+i)-S_p,
    D = 2^u Z - 3^m x.

The joining condition is exactly

    D in B(m,u;barU),

where

    B(m,u;barU) = {
      sum_(i=0)^(m-1)3^(m-1-i)2^P_i :
      0=P_0<P_1<...<P_m=u, P_i<=barU_i
    }.

Terminal oddness gives the extra bit of the complete source congruence.
Together with the retained barriers, membership supplies every actual
valuation and original-target height guard. Thus it is a complete bridge
criterion, with no omitted parity or integrality condition.

The set has two useful descriptions. Its real hull is explicit and sharp.
Its last-position recurrence is

    D = 3D' + 2^w,

with a monotone admissible interval for `w`, followed by one parity condition.
The first-position recurrence instead reads

    a_1 = v_2(D-3^(m-1)).

For the prescribed-source specialization this returns the actual next
valuation of `x`, independently of the candidate endpoint until the remaining
division precision is exhausted. It therefore explains both completeness
and the limitation of merely recoding trajectory replay as a membership test.

## What was learned by continuing the bridge angle

The finite bridge calculations made only one or two extra exclusions per
tested row after the sharp prefix interval and the elementary terminal
modulo-three obstruction. This led to a theorem, rather than to a larger
unexplained search.

At `s=U_n`, let `m=n-p`, `u=U_n-S_p`,
`Lambda=3^m/2^u`, `Gamma=Gamma_n`, and let `A` be the exact maximum tail
offset. For `m>=7k+1`, every odd endpoint `Y` not divisible by three in

    1+Lambda <= Y-Lambda*x <= A-Gamma*(7k-1)/3

has an explicitly constructed exact backward suffix of length `k` passing
all the bounded-depth bridge tests. The inverse rule chooses valuations
in `{2,3,4,5}` according to the state modulo nine. Its states stay above
the original target and its cumulative totals retain the barriers.

Consequently the depth-`k` test can exclude at most

    1 + ceil(Gamma*(7k-1)/6)

additional odd endpoints beyond its sharp real interval and the modulo-three
filter. If `m>=14k+10`, more than

    (m-14k-45)/18

endpoints explicitly survive. In particular, `k=o(m)` leaves order `m`
candidates. This theorem is about the specified relaxation; it does not
rule out another arithmetic constraint on the middle.

The result resolves an important methodological question. A logarithmic
suffix suffices to identify a carry conditional on integrality, but extending
that suffix by the bounded-depth interval test does not yield a uniform
exclusion. Merely increasing a short search depth is not the strongest next
investment.

## How the other angles reinforce this conclusion

Parameter coordinates retain precisely the same precision deficit. If a
formal word has endpoint `X`, an odd candidate is `Y`, and its full inverse
parameter representative is `U`, then, when the source test fails,

    v_2(U-u) = b+s+v_2(X-Y).

The apparent ordinary smallness of `u=(r-epsilon)/2` does not erase any
unmatched bit. Moreover, a monotone path through feasible cumulative sums
changes the final offset by less than `Gamma_n/6` per unit change. Every
point of a fixed-prefix, fixed-suffix real interval has a formal completion
within that tolerance. At the critical total this is less than one third.

Seven exact controls retain the actual residual source, the fixed objective,
the partial source cylinder, the original formal guards, and an exact
backward suffix, yet fail the full source test. The cross-branch example
`r=4,J=71` has a formal endpoint within `(27321/10^6,27322/10^6)` above
the candidate. It agrees through exactly 52 source bits and fails the next.
The complete actual trajectory at this parameter descends before the
objective. This is a false positive for relaxed tests, not a counterexample
to the residual claim or to Collatz.

Slack coordinates retain information that the scalar hull loses:

    D_i=U_i-S_i,
    F_n=(Gamma_n/3)(eta+sum f_i*2^(-D_i)).

They constrain the weighted occupation for each particular carry. Very
near the maximum they force a sparse defect set, where a finite periodic
approximation does apply. This proves at least two positive interior slacks
for a hypothetical critical-total survivor. Its cap is modest; an observed
prefix with two such positions already supplies the same count premise.

At the opposite end, exponentially many partial-source formal words have
offset below `4/3`, all formal guards, and a fixed suffix. Independent local
slack changes give high finite factor complexity and saturate every fixed
auxiliary modulus coprime to six once sufficiently many changes are
available. These controls do not impose the exact carry phase or the full
source congruence. They show why those additional premises cannot be
silently inferred from small formal offset.

## The next direction, with a precise success criterion

Continue with the discrete middle numerator while retaining both the
prescribed source residue and the ordered slack constraints. A useful new
lemma must rule out the required integer `D` inside the attainable set, or
prove a source-dependent count below one, for **every** permitted carry
and deficient total. A general distribution statement, a real interval,
or a bounded number of terminal congruences does not do this.

Three closely related angles remain within this direction:

1. **Couple middle residues to occupation.** Use the exact weighted
   occupation identity for a particular carry together with residue
   restrictions on several separated interior blocks. The restriction
   must involve the same word; independent bounds on its marginal
   distributions would leave the displayed formal controls intact.
2. **Seek a source-specific relation between distant blocks.** The known
   nested-exponential residual formula may give a correlation that the
   isometry alone does not. A successful statement must constrain high
   digits of the candidate parameter representative from the ordered
   barrier word, with an explicit precision or height gain.
3. **Use longer exact suffixes only with a proved compression.** The
   frontier theorem shows why sublinear suffix depth leaves many
   candidates in this relaxation. A longer suffix is useful if its
   possible middle residues can be represented and excluded uniformly;
   exhaustive replay of each finite trajectory remains a finite control.

The current continuation establishes the exact interfaces and the stated
limitations, but does not establish any of these missing source-dependent
lemmas. The final report therefore ends with them as proof obligations.
All other global orbit-code and chronological-approximation directions
remain separate and were not extended in this pass.
