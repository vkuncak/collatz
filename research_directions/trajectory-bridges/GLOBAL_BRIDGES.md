# One candidate, several exact descriptions

Prepared against report snapshot `46d484dc99523c9af2bcb424ccb5f0e3d0482efb`.
This note reorganizes and connects existing identities. It makes no claim of
literature priority and does not prove a universal Collatz exclusion.

## 1. A common affine language

For a finite valuation word W=(a_1,...,a_l), write s=sum a_i and

    C_W = sum_{j=1}^l 3^(l-j) 2^(a_1+...+a_(j-1)),
    F_W(x) = (3^l x+C_W)/2^s,
    I_W(A) = (2^s A-C_W)/3^l.

For a chronological actual prefix ending at the odd state y_n, put

    t_n = 2^(S_n)/3^n,
    Q_n = sum_{i=0}^{n-1} t_i/3,
    R_n(c) = Q_n+c t_n.

The source identity is y_0=t_n y_n-Q_n. Consequently

    I_n(A) = t_n A-Q_n = -R_n(-A).

This is the precise overlap of inverse certificates, rational coverage, and
chronological completions. The fixed point used in Paper 173's phase-anchor
notation is -c, while the chronological completion uses the center c.
The sign difference is essential.

For the shortcut binary map, the report's target score is exactly

    D_N(W) = I_W(N)/N.

It is not a new dynamical estimate: since I_W is increasing and I_W(Y)=N
for the actual endpoint Y, D_N(W)>1 is equivalent to Y<N.

Completing a finite actual prefix by the odd fixed orbit 1 gives
I_n(1)=-R_n(-1). If I_n(1) is a positive integer, it is the seed of
that prefix followed by 1; it belongs to the rational generator's integer
image. Equality I_n(1)=y_0 holds exactly when y_n=1. A different positive
integer I_n(1) is not, by itself, a smaller-source merger with y_0: the
two displayed words end at different endpoints unless y_n=1.

Under the report's hypothetical nonrepeating positive-orbit hypotheses,
t_n tends to zero and Q_n tends to alpha>0. Thus, for each fixed real
anchor A, I_n(A) tends to -alpha and is eventually negative. This only
rules out positive fixed-anchor completions of the *same growing prefix*.
It does not rule out a different inverse word to an actual endpoint, a
moving anchor, or the entire inverse tree. The finite-source versus
infinite-prefix distinction prevents a circular contradiction.

Dependencies: `rational_coverage.tex`, `rational_constraints.tex`,
`forward_two_completions.tex`, `paper173_geometry.tex`.

## 2. The center defect

Fix c=u/d in reduced form, d>0. Define the integer

    K_c(W) = d C_W+u(2^s-3^l).

For any actual block x -> y with word W,

    2^s(dy+u) = 3^l(dx+u)+K_c(W).                 (1)

If this block occurs after chronological prefix n, then

    R_(n+l)(c)-R_n(c) = t_n K_c(W)/(d 3^l).       (2)

Both statements are finite algebraic identities; neither requires a
nonrepeating orbit or a real limit. Equation (1) follows by adding
u 2^s to d 2^s y=d 3^l x+d C_W. Equation (2) follows from
Q_(n+l)=Q_n+t_n C_W/3^l and t_(n+l)=t_n 2^s/3^l.

The zero-defect case has three equivalent descriptions:

* c=C_W/(3^l-2^s), so -c is the rational periodic anchor of W;
* the shifted states multiply exactly by 3^l/2^s;
* the chronological rational approximant R_n(c) is unchanged.

The same zero defect identifies the multiplicative degeneracy that has to
be removed in an appropriate unit-equation argument. This observation is
not a blanket application of the unit theorem to arbitrary blocks:
their coefficients and possible vanishing subsums still need control.
For one step, K_c(a)=d+u(2^a-3). At c=1 it vanishes exactly for a=1;
for c>1 it is negative at a=1 and positive at a>=2. The latter fact is
one of the nondegeneracy checks in the report's fixed-positive-center
unit theorem. Long blocks can have zero defect even when c>1.

### All zero-defect blocks have one primitive period

If any nonempty valuation word has center c, there is a unique primitive
valuation word U such that

    K_c(W)=0  if and only if  W=U^m for some m>=1.              (3)

Proof. A zero-defect word has inverse map

    I_W(z)=-c+(2^s/3^l)(z+c).

Two such inverse maps commute. Encode a valuation word by
E(W)=1 0^(a_1-1) ... 1 0^(a_l-1). The words E(VW) and E(WV) have
the same length and odd count and identical affine maps. Finite parity
cylinder injectivity therefore gives E(VW)=E(WV), hence VW=WV:
this encoding parses uniquely at its 1s, including the terminal zero
run. The elementary word-commutation lemma already proved in the report
makes V and W powers of one primitive word. Its root also has center c,
since an affine map of slope unequal to 1 and each nonzero iterate have
the same unique fixed point. Fixing one W identifies the primitive root
for every other zero-defect word.

There is no assumption that every rational 2-adic seed is periodic. For
the anchors used here, periodicity is explicit. C_W and 3^l-2^s are odd,
so -c is an odd 2-adic number. Each inverse valuation branch
(2^a z-1)/3 maps odd 2-adics to odd 2-adics and forces the *exact*
valuation a. Its return to -c therefore realizes W periodically.

Thus an indefinite plateau cannot hide arbitrary switching among
different blocks of the same center. The plateau words are powers of
one primitive word. It also follows directly that any two such words
fall into the commuting, rational-seed case of the report's binary
Thue--Morse classification.

There is an exact source budget as well. If dy+u is nonzero, a sequence
of consecutive zero-defect blocks starting at y has total valuation at
most v_2(dy+u)-1: each such block subtracts its total valuation from
v_2(dy+u), while the terminal odd state still has an even shifted
numerator. In particular, a positive center and a positive integer
source always have a finite budget. Switching among differently sized
zero-defect blocks cannot extend it. The exception dy+u=0 is the
periodic anchor itself, not a positive source when c>0.

Dependencies: `background_words.tex` (commutation), finite parity-cylinder
injectivity, `chronological_approximants.tex`, `positive_center_units.tex`.

### An exact signed expression for the real error

Suppose now that the actual positive orbit is nonrepeating, so Q_n tends
to alpha and t_n tends to zero as proved in the report. For any partition
n=n_0<n_1<... into finite actual blocks W_j of length l_j,

    alpha-R_n(c) = sum_{j>=0} t_(n_j) K_c(W_j)/(d 3^(l_j)).   (4)

This series is absolutely convergent. Indeed sum_i t_i=3 alpha, and

    R_(i+1)(c)-R_i(c) = t_i/3+c(t_(i+1)-t_i).

The sum of absolute values is bounded by
sum_i t_i/3+|c| sum_i(t_i+t_(i+1)), which is finite. Grouping it
into finite blocks is therefore legitimate.

At c=1, (4) has positive terms exactly at exits a>=2. It is the positive
real error behind the plateau construction. For c>1, its valuation-one
terms are negative and exit terms positive. Strong approximation at
such a center requires a quantitative signed cancellation between the
actual weighted defects. Equation (4) exhibits that cancellation target
but does not bound it relative to the reduced rational height.

## 3. An explicit positive family shadowing the negative cycle

Let V=(1,2), whose center is c=5 because C_V=5 and 3^2-2^3=1.
The negative odd cycle is -5 -> -7 -> -5; its phase centers are 5 and 7.
For every integer k>=1, take the positive odd seed

    x_0(k) = 2^(3k+1)-5.

Its binary digit pattern is `1^(3k-2)011`: a run of 3k-2 ones followed
by `011`. Thus the source itself is a compact, arbitrarily long patterned
digit string, not just a proposed parity code.

Its actual valuation itinerary starts with **exactly** k copies of V.
For 0<=j<=k its block-boundary states satisfy

    x_(2j)+5 = 2^(3(k-j)+1) 3^(2j),                           (5)

and for 0<=j<k its intermediate states satisfy

    x_(2j+1)+7 = 2^(3(k-j)) 3^(2j+1).                        (6)

For j<k, direct substitution into 3x+1 gives valuations 1 and then 2.
At the final state x_(2k)=2*9^k-5,

    3x_(2k)+1 = 2(3*9^k-7),

and 3*9^k-7 is 4 modulo 8. The next valuation is therefore exactly 3,
so it breaks the periodic word. This does **not** assert that this next
step is already below x_0(k), or prove termination of the whole family.
For example k=9 has source 268435451, whereas its odd state immediately
after this valuation-three exit is 290565365, still larger than the source.

Every state during these first 2k odd steps is at least x_0(k).
Indeed the block boundary's shifted value is multiplied by 9/8>1,
and each intervening valuation-one step increases the state. The
intermediate even shortcut states in valuation-two steps are twice
their final odd state and are also above the original seed. These are
therefore arbitrarily long *finite* first-passage survivors, with fully
verified positive-integer source admissibility.

Several approaches describe this same family as follows.

| Description | Exact value | What it says |
|---|---|---|
| Source cylinder | x_0+5=2^(3k+1) | Agreement with V^infinity lasts exactly k complete valuation blocks. |
| Periodic rational approximation | v_2(x_0-(-5))=3k+1 | The approximation precision is of the same order as log_2 x_0, not an impossible gain over height. |
| Chronological fixed center | R_(2j)(5)=5 | All block boundaries give the same approximant. |
| Phase completion | R_(2j+1)(7)=5 | Switching to the correct periodic phase still gives that same approximant. |
| Fixed-center cofactor at boundaries | (x_(2j)+5)/(2^e 3^v)=1 | A block-boundary cofactor can remain perfectly smooth through an arbitrarily long finite shadow. |
| Fixed center between boundaries | x_(2j+1)+5=(x_(2j+1)+7)-2 | The fixed-center unit equation has an additive defect, even though the moving-phase value is smooth. |
| Exit | next valuation =3 | The rational periodic anchor is not this positive source; the finite dyadic agreement must end. |

For k=1 the actual trajectory begins 11 -> 17 -> 13 -> 5 -> 1.
The first two valuations are 1,2. The fixed-center shifted values at
c=5 are 16,22,18, so the prime 11 occurs in the middle. The phase-aligned
shifted values are instead 16,24,18, all {2,3}-smooth. The two single-step
defects for c=5 are -4 and +6, and their weighted contributions cancel:

    (-4)/3+(2/3)(6/3)=0.

This illustrates why the fixed-center prime-escape theorem cannot simply
be applied after changing the center at each step. It also explains why
Paper 173 keeps track of entry and exit phase anchors rather than treating
a periodic block as an arbitrary new independent approximant.

## 4. From phase centers to the fixed-coordinate interface

For a concatenation of blocks W_1...W_q with individual centers c_i,
write lambda_i=2^(s_i)/3^(l_i), and T_i=lambda_1...lambda_i, T_0=1.
Each positive inverse offset is g_i=c_i(1-lambda_i), so the total is

    g(W_1...W_q)
      = c_1 + sum_{i=1}^{q-1}(c_(i+1)-c_i)T_i-c_q T_q.       (7)

For an actual source y_0 and final state y_q this becomes

    y_0+c_1+sum_{i=1}^{q-1}(c_(i+1)-c_i)T_i
      = T_q(y_q+c_q).                                       (8)

These are elementary telescoping identities. A fixed-size catalogue of
phase coordinates, with the height, real-gap and long-group assumptions
in `p173int:interface`, supplies precisely the type of arithmetic data
that its unit/Subspace-Theorem argument uses. The full Paper 173
construction uses pairs of entry/exit coordinates, which is more general
than the diagonal common-center presentation in (7).

There are two distinct missing compression requirements. A fixed-size
coordinate dictionary can allow arbitrarily many terms in a truncation;
that is the interface proposition. The separate sparse-unit target asks
for a fixed number of terms in one expression, which is stronger in that
respect. A finite list of centers alone does not automatically yield
fixed-term sparse compression, and arbitrary actual words do not
automatically supply a fixed-size center/phase dictionary of the required
heights and block lengths. These requirements must not be conflated.

## 5. Symbolic anatomy of a least counterexample

If a nonterminating positive integer exists, let N be the least. It is
odd; every actual forward state is at least N. More strongly, no actual
endpoint Y on its orbit has a smaller positive integer predecessor under
*any* finite inverse word. For a binary word W of length h, odd count e,
and affine numerator beta_W, all such predecessors have the exact form

    m=(2^h Y-beta_W)/3^e.

The least-counterexample assumption forbids the simultaneous conditions

    2^h Y ≡ beta_W (mod 3^e),
    3^e <= 2^h Y-beta_W <= 3^e(N-1).                        (9)

Integral positive inverse endpoints give actual integer paths, as proved
in the report. Thus (9) is the common arithmetic statement behind the
guarded-merger certificate and the inverse-tree picture. Forward
non-descent alone is weaker: a finite surviving prefix need not have this
global no-smaller-merger property.

The least counterexample is absent from the rational generator's integer
image, and all its forward states are absent too. This restates the
coverage gap, without furnishing a bounded inverse search.

There are two cases that should stay separate.

* If the orbit eventually repeats, the limiting real chronological sum
  does not exist finitely: the correction product gains a factor greater
  than 1 on each circuit. Periodic parity is compatible with rationality.
  The unit theorem counts distinct transitions, so repeated traversal of
  one cycle cannot contradict its finiteness. The minimum on a cycle may
  have a smaller preperiodic source and is not necessarily the global
  least nonterminating integer.
* If it never repeats, it must tend to infinity as a sequence of positive
  integers. The report's orbit sparsity gives a finite alpha and reciprocal
  tail bounds; Paper 173's reconstructed consequence gives superlinear
  factor complexity; fixed-center unit equations force new prime factors
  in sufficiently late adjacent shifted states (or adjacent plateau
  cofactors for c=1). These constraints apply simultaneously to the same
  candidate, but none currently supplies the quantitative relation among
  return-block length, source height, reduced approximation height,
  signed defect sum and unrestricted cofactor size needed to contradict it.

The orbit-sparsity estimate is a statement about one orbit's value set.
Tao's theorem is an almost-all-starts statement in logarithmic density.
Neither substitutes for a source-specific exclusion. A formally assembled
word that fails the exact source cylinder cannot inherit the actual-orbit
complexity, distinctness, positivity, sparsity or unit-equation conclusions.

## 6. Suggested next bridge to pursue

Use return blocks to a *fixed or rigorously bounded phase dictionary* and
retain all three quantities: their center defect, source-conditioned
dyadic precision, and the reduced height/cofactor of the resulting
completion. Seek a lemma in which failure of descent forces either the
existing fixed-coordinate interface or a power-saving approximation bound
with its algebraicity hypotheses separately justified. The current exact
identities identify the common variables, but they do not establish that
lemma. The explicit shadowing family shows what any such claim must allow
at finite logarithmic height and why mere long repetition or smooth
block-boundary cofactors cannot be the missing contradiction.

## Controls

`verify_global_bridges.py` uses exact integer/Fraction arithmetic only.
It verifies word centers/primitive roots, affine faithfulness in a finite
catalogue, the general block defect identities on actual trajectories,
the finite telescoping identity, and the positive shadowing family.
`global_bridges_receipt.json` records its assertions, driver SHA-256, finite
scope and exact example values. These are
regression controls for the displayed proofs, not evidence for a universal
Collatz conclusion.
