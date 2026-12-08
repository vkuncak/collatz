# Why a scattered-slot count does not give the initial-block exclusion

Date: 8 December 2026. This is an independent internal mathematical
review and an elementary formal-family limitation. It is not an actual
trajectory counterexample, an external review, or a Lean verification.

## Retained contract and exact statement

Retain the notation and hypotheses of
`../../occupation-and-switch-extensions-2026-12-08/LONG_SWITCH_EXCLUSION.md`:
the prescribed progression `r=4+2^54 j`, original target `N=2^L-1`, actual
sixteen-valuation prefix `P`, `p=16`, `t=51`, horizon
`n=floor(17L/8)`, `m=n-p`, critical total `s=U_n`, and all barriers
`S_i<=U_i`. The unchanged no-suffix central band has

\[
A=\Lambda/3+(\Gamma/3)H,\quad
H=\sum_{i=p+1}^{n-1}f_i,\quad
a=1+\Lambda,\quad c=62\Gamma/3,\quad W=A-c-a>0,
\]
\[
B_-=a+W/3,\qquad B_+=a+2W/3.
\]

An *interior slot* is a pair of consecutive valuation positions, neither
containing the first valuation after `P` nor the final valuation. Distinct
slots below are disjoint. A switch slot has valuations `(1,2)` or `(2,1)`.

**Proposition.** For every retained member with `m>=349`, there is a
positive formal completion at total `s=U_n`, satisfying every barrier,
whose real endpoint offset is strictly between `B_-` and `B_+`, and which
has at least

\[
G\ge\left\lfloor\frac45
       \left\lfloor\frac{m-2}{2}\right\rfloor\right\rfloor
\tag{1}
\]

disjoint switch slots. This lower bound is at least the previously proved
initial-block exclusion threshold

\[
q_*(m)=\left\lceil
\frac{36341(m-1)+1545000}{108477}\right\rceil.
\tag{2}
\]

Every nonbase progression member has `m>=3084`, so the proposition applies
to all of them. The word is a formal completion: endpoint integrality and
the full prescribed-source congruence are not imposed or asserted. The
proposition refutes extending the *formal upper-endpoint* exclusion by
replacing the initial block with the same number of scattered slots. It
does not refute an additional source-arithmetic exclusion of exact words.

## Proof

Keep the known cumulative positions through `p`, and take

\[
S_i=U_i-1\quad(p<i<n),\qquad S_n=U_n.
\tag{3}
\]

The first new increment is
`U_(p+1)-1-t >= U_p-t >=1`. Interior increments are the positive
increments of `U`, and the last increment is `U_n-U_(n-1)+1>=2`.
Thus (3) is a positive composition retaining the fixed prefix, all
barriers, and the declared terminal total. Its offset is exactly

\[
C=\Lambda/3+(\Gamma/6)H.
\tag{4}
\]

Direct subtraction from the unchanged band gives

\[
C-B_-=\frac{\Gamma H}{18}
        +\frac{62\Gamma}{9}-\frac23-\frac{4\Lambda}{9}>0,
\tag{5}
\]

using `Gamma>1`, `Lambda<1/12`, and `H>0`. The upper comparison is

\[
B_+-C=\frac{\Gamma(H-248)}{18}
          +\frac13+\frac{2\Lambda}{9}.
\tag{6}
\]

The frozen rotation bound gives
`H >= (7159/10000)(m-1)-3/5`. At `m=349` the right side is
`621333/2500 > 248`, and it increases with `m`. Equation (6) is therefore
positive. In particular, positivity of `W` alone would not have justified
the upper comparison; the explicit size condition is essential here.

Put `Q=floor((m-2)/2)` and partition the valuation positions

\[
(p+2,p+3),\ (p+4,p+5),\ldots,\ (p+2Q,p+2Q+1)
\]

into `Q` slots. All these positions are strictly interior. Their individual
valuations are `U_i-U_(i-1)` in `{1,2}`. Since `3/2<kappa<2`, each
two-step total is three or four. Thus a slot is either a switch slot or
`(2,2)`.

If `E` is the number of `(2,2)` slots, summation over these `Q` disjoint
slots yields

\[
3Q+E=U_{p+2Q+1}-U_{p+1}<2Q\kappa+1.
\]

The elementary inequality `kappa<8/5` follows from `3^5<2^8`. Hence
`E<Q/5+1`, and the number of switch slots obeys

\[
G=Q-E>4Q/5-1,
\]

which, by integrality, implies (1). Since `Q>=(m-3)/2`, also
`G>2m/5-11/5`.

To compare with (2), put `A_0=36341/108477` and
`B_0=1508659/108477`. Then `q_*(m)<A_0m+B_0+1`. The difference

\[
\left(\frac25-A_0\right)m-\frac{11}{5}-B_0-1
\]

increases with `m`; at `m=349` it is `19758/3545>0`. Thus `G>q_*(m)`,
and in particular the claimed weaker inequality follows. This completes
the proof.

## Consequence for the new envelope theorem

Scattered switch counts carry insufficient information about the height
of their entry positions. In (3), the number of disjoint switch slots
exceeds the initial-block exclusion threshold, but the cumulative profile
stays one bit below the ceiling rather than following the much lower
slope-three-halves envelope after `P`.

An all-prefix constraint such as

\[
S_{p+h}\le t+D+\lceil3h/2\rceil\qquad(1\le h\le2q)
\]

retains precisely the missing cumulative information. A bound only on
the terminal sum at `h=2q` is also insufficient for its claimed maximum:
it permits frontloading divisions, which increases earlier numerator
terms. Thus the quantifier *for every exposed prefix* is part of the
new theorem's mathematical hypothesis, not a removable implementation
detail.

The source congruence, integer endpoint condition, remaining carry bands,
deficient totals, and universal crossing remain separate obligations.

## Verification status

The argument above is a uniform elementary proof using the already proved
phase-uniform rotation bound. Its rational constants and profile formulas
are independently checked in `verify_review.py`; those finite controls
do not assert actual residual trajectories or replace the proof.
