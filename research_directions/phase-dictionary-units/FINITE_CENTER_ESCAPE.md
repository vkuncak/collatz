# A finite dictionary of phase centers

This note continues the center-defect comparison in PR #17. Its main
statement is a finite-dictionary extension of the fixed-center unit
argument. It retains the exact degeneracies that permit long positive
shadows of negative rational cycles. The result concerns actual positive
odd transitions. It is not a proof of Collatz, and it does not assert a
fixed dictionary or prime set for arbitrary actual trajectories.

## 1. Definitions and the equation with changing centers

Let `C` be a nonempty finite set of reduced rational numbers `c=u/d>=1`,
with `u,d` positive odd integers. Write `m=|C|`. These hypotheses include
all positive convergent periodic centers from the report, including 1.
For a positive odd integer `y`, define its integer shifted numerator

    Z_c(y)=d y+u.

It is positive and even. A finite prime set `S` contains 2, and a state
is **covered by C over S** if at least one `Z_c(y)` has all its prime
factors in S. A state that is not covered has a prime outside S in every
one of its shifted numerators. Numerator and denominator primes of c
are not silently added to S.

For an actual transition `2^a y'=3y+1` and centers `c=u/d`,
`c'=u'/d'`, set `Z=Z_c(y)` and `Z'=Z_c'(y')`. Then

    3 d' Z + d u' 2^a - d 2^a Z' = d'(3u-d).              (1)

The right side is positive and nonzero. Its coefficients retain every
factor coming from the two centers; the variable triple is
`(Z,2^a,2^a Z')`.

Define the phase defect

    delta(c,a,c') = 1-3c+2^a c'.                           (2)

For chronological `t_n,Q_n` and `R_n(c)=Q_n+c t_n`, the same transition
has the exact identity

    R_(n+1)(c')-R_n(c) = t_n delta(c,a,c')/3.              (3)

Thus zero phase defect is exactly constancy of the completed rational
approximant after changing the phase center. It is also exactly the
anchor relation `-c -> -c'` under the actual odd rational map.

## 2. Uniformly many nonzero smooth transitions

**Theorem.** Put `s=|S|` and

    A_s = exp(18^9(2s+2)),       E(C,S)=m^2 A_s.            (4)

There are at most `E(C,S)` distinct labeled positive odd transitions
`(y,a,y',c,c')` for which both `Z_c(y)` and `Z_c'(y')` are S-smooth
and `delta(c,a,c') != 0`.

**Proof.** Fix the ordered center pair. Divide (1) by `d'(3u-d)`.
Its three variables belong to

    U_S x <2> x U_S,

a group of rank `2s+1`. All three fixed coefficients are nonzero.
All singleton evaluated terms are nonzero. Before division, the pair
subsum tests are

    3d'Z + du'2^a > 0,
    du'2^a - d2^a Z' = -d d'2^a y' < 0,
    3d'Z - d2^a Z' = d'(3u-d)-du'2^a.

The last subsum vanishes precisely when

    2^a c'=3c-1,                                         (5)

which is `delta=0`. Thus every other solution is nondegenerate.
The Evertse--Schlickewei--Schmidt theorem with dimension 3 and rank
`2s+1` bounds it by `A_s`. For a fixed center pair, the variable triple
uniquely determines `y`, `a`, and `y'`. Summing over at most `m^2`
ordered pairs gives (4). No denominator primes need enter S: all of
them remain in the fixed coefficients of (1). QED.

The external input is Theorem 1.1, p. 808, in Evertse, Schlickewei and
Schmidt, *Linear equations in variables which lie in a multiplicative
group*, Annals of Mathematics 155 (2002), 807--836:
<https://arxiv.org/pdf/math/0409604>. It bounds nondegenerate linear
equations in a finite-rank multiplicative group. The reduction and the
degeneracy classification above are proved here.

The theorem counts distinct labeled transitions. It does not bound their
largest starting value or the final time they can occur in an arbitrary
trajectory. Repeated traversal of a positive cycle would repeat solutions
and must not be counted as new solutions.

## 3. Zero edges form a finite functional graph

Draw an edge `c --a--> c'` inside C exactly when (5) holds. Since c and
c' are odd 2-adic rationals, (5) forces

    a=v_2(3c-1),    c'=(3c-1)/2^a.                        (6)

Every vertex consequently has at most one outgoing edge. A path with
more than m edges has entered one of the graph's cycles after at most
`m-1` transient edges. Its valuation word then follows the fixed periodic
anchor cycle. This does not assert periodicity of arbitrary rational
2-adic numbers: the relevant finite graph explicitly supplies the cycles.

If the actual state follows a zero edge, (1) equivalently gives

    y'+c' = (3/2^a)(y+c).

For `e=v_2(Z_c(y))=v_2(y+c)` and `e'=v_2(Z_c'(y'))`,

    e'=e-a.                                              (7)

Both are positive integers. A consecutive zero-edge run beginning at
state y therefore has total valuation at most `e-1`. If it contains r
states, it has `r-1` edges of valuation at least 1, hence

    r <= e <= floor(log_2 Z_c(y)).                        (8)

No infinite zero-edge path can be followed by a positive integer source,
even if the graph has cycles. A rational anchor itself is the exceptional
zero shifted state; it is negative under the present center assumptions.

## 4. Simultaneous escape from every center

**Corollary.** On a nonrepeating positive odd orbit, infinitely many
states are not covered by C over S. Equivalently, infinitely often every
`Z_c(y_n)`, `c in C`, has a prime outside S.

**Proof.** The finite exceptional set in Theorem 2 supplies an index
after which no nonzero smooth/smooth transition occurs for any ordered
pair of centers. This uses distinctness of the actual starting states.
Suppose that every state from some later index were covered. Choose a
smooth center at each state. Every edge then has zero phase defect, and
(7) subtracts at least one from a positive integer at every step. This is
impossible. QED.

More precisely, after the exceptional transitions have disappeared,
every consecutive interval of covered states follows the anchor graph
and obeys (8). This remains true for arbitrary choices of a smooth center
at each state, because the theorem excludes every nonzero ordered pair.
Long late intervals must therefore shadow one of the dictionary's
explicit periodic anchors after its finite transient.

Taking S to contain all primes below a fixed bound shows

    limsup_n min_(c in C) P^+(Z_c(y_n)) = infinity.         (9)

This is a simultaneous subsequence statement. It is not the stronger
assertion that the minimum tends to infinity along every state, and it
does not assert positive density or a practically useful prime-growth
rate.

## 5. Finite source-height bounds

The following elementary budget works for any finite actual path with
arbitrarily assigned centers from C; it does not require smoothness.
Let its states be `y_0,...,y_n`, let q be the number of edges of nonzero
phase defect, put `U=max_(u/d in C) u`, and set

    H_int=floor(log_2(U(y_0+1))).

Because `d<=u`,

    Z_c(y_i)<=U(y_i+1)<=U(3/2)^i(y_0+1),
    e_i<=H_int+i.                                        (10)

Partition the path into zero-edge runs separated by the q nonzero edges.
If a run starts at index i, it has at most `e_i-1` edges. The next run
therefore starts no later than `2i+H_int`. Induction and the last run give

    n+1 <= H_int(2^(q+1)-1).                             (11)

This bound is exact as an integer inequality, albeit intentionally loose.
Using the real number `H=log_2(U(y_0+1))` and `kappa=log_2 3` instead
gives the sharper form

    n+1 <= H (kappa^(q+1)-1)/(kappa-1).                  (12)

Indeed `e_i<=H+(kappa-1)i`, so the next run starts by `kappa i+H`.
The real H in (12) must not be replaced silently by its floor.

If all states are covered and `y_0,...,y_(n-1)` are distinct, choose a
smooth center at each state. Theorem 2 gives `q<=E(C,S)`, and (11) or
(12) gives an explicit `O_(C,S)(log(y_0+1))` bound for the length of this
entire covered prefix. Its constant is enormous; this is not a bound on
the final exceptional index of an arbitrary, partly uncovered orbit.

More generally, let v_n count the uncovered states among `y_0,...,y_n`.
Choose smooth centers at covered states and any dictionary center at
the others. At most `2v_n` edges meet an uncovered state. The remaining
nonzero edges are distinct smooth/smooth exceptions, hence

    q <= E(C,S)+2v_n.

Combining with (12) yields the explicit lower bound

    v_n >= [log_kappa(1+(kappa-1)(n+1)/H)-E(C,S)-1]/2.     (13)

One may take the ceiling and maximum with zero. This lower bound grows
only logarithmically and has an enormous negative offset. It does not
give positive density. Its hypotheses are actual positive integer
transitions, a fixed finite dictionary and prime set, and distinct
starting states in the finite prefix.

## 6. Conditional consequence for the residual objective

The finite exceptional set also has a largest starting state; denote it
by `M(C,S)` and use zero if the set is empty. The unit theorem's count
does not supply a bound on this largest state. If an actual finite path
stays strictly above `M(C,S)`, every smooth/smooth phase edge is zero,
whether or not the path repeats.

For the residual family put `L=2*3^r+1`, `N=2^L-1`, and

    z=(3^(L+2)+c_r)/2^(6+b),
    c_r in {13,29},  b>=0,  n=floor(17L/8).

Suppose its actual objective prefix `y_0=z,...,y_n` survives above the
original target N. For all sufficiently large r, `N>M(C,S)`. If this
entire prefix were covered by C over S, every phase edge would be zero,
giving

    n+1 <= v_2(Z_(c_0)(z)) <= log_2(U(z+1)).              (14)

But

    z+1 <= (3^(L+2)+93)/64,

so for `L>=3` the right side of (14) is at most
`log_2 U+(L+2)log_2 3-5`. Its slope in L is `log_2 3<17/8`.
Thus, for every fixed dictionary C and fixed S, every sufficiently large
actual surviving objective prefix contains a state not covered by C
over S.

This is a conditional restriction on residual survivors, not their
exclusion: no result says that such a survivor must have a covered
representation. Its threshold in r is not made effective by the
solution count, because it also depends on `M(C,S)`. The elementary
source-height inequality is effective once that threshold is known.
The upper bound on z uses only `b>=0`; it does not presume a bound on
the normalization valuation b. Actual survival is what ensures the
states stay above the original target.

## 7. Relation to the two controls and to the remaining gap

For `C={5,7}`, the graph is `5 --1--> 7 --2--> 5`. The actual family

    y_0(k)=2^(3k+1)-5

follows k cycles. Its shifted numerators along those phases are
`{2,3}`-smooth and its entry precision is `3k+1`; the run consumes
exactly `3k` bits, ending with precision 1. This meets (7)--(8) exactly
at the valuation-budget level. Changing centers therefore genuinely
permits long smooth intervals, but a finite dictionary does not permit
an infinite smooth actual tail.

For the formal J71 word, the claimed seventeenth odd endpoint is even,
and the next wrong branch produces a half-integer. It therefore fails
the hypotheses before any infinite-orbit or unit-equation conclusion
could be invoked. Its frozen 52-bit source precision is still the
relevant diagnostic; nominal word length cannot replace actualness.

The new theorem connects phase-adjusted completions to prime support:
smooth phases can change the approximant only a bounded number of
times on a distinct-state prefix. Between changes it is the same
approximant, and its remaining dyadic agreement is consumed exactly.
The source-height budget prevents disguising an infinite actual path as
one fixed completion or finitely many smooth changes between them.

The missing implication is unchanged in an important respect. The
report does not prove that a residual survivor, or an arbitrary
nonrepeating positive orbit, is covered by any fixed finite center
dictionary over a fixed finite prime set. New prime factors can keep
appearing. These results give a precise obstruction to such a proposed
representation, not an upper bound on unrestricted cofactors or a
power-saving real approximation estimate. They also do not turn a
finite dictionary into a fixed-term sparse expression.

## 8. Verification scope

`verify_finite_centers.py` checks the integer equation, complete subsum
classification, rational phase transport, zero-edge graph, exact dyadic
budgets, finite source-height inequality, and the two controls using
integers and Fractions. It also checks a repeated-cycle countercontrol
to ensure that distinctness is not silently dropped. The deep unit
theorem is a cited mathematical input; no finite experiment verifies
its universal finiteness claim or the infinite Collatz assertions.
