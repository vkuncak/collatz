# Endpoint-filtered source task and the height of a charged prefix

Date: 8 December 2026. Parent checkpoint:
`d47c63095e608ea2668aef52ec867f17a90574c1` (PR #36).

**Status.** This note specializes the proved source inverse to cutoff
nine, states the weaker endpoint-filtered source obligation that would
suffice for the current strategy, and proves a lower bound on the
evolving source cofactor after many charges. The endpoint extrema are
applications of inherited affine completion arguments. The height lemma
is a diagnostic for the next arithmetic step: it prevents a late prefix
from being treated as having the fixed small cofactor of the initial
prefix. No source charge upper bound or general high-bit forcing theorem
is proved.

Retain exactly the source, original target, clock, certified prefix,
guards, horizon and original charged blocks in
[CUTOFF_ENVELOPE.md](../CUTOFF_ENVELOPE.md). In particular

\[
r=4+2^{54}j,\quad L=2\cdot3^r+1,\quad N=2^L-1,\quad
z_j=(3^{L+2}+13)/128,
\]

`p=16`, `S_p=51`, `n=floor(17L/8)`, `m=n-p`,
`d=floor(3m/4)`, and `q=p+d`. The shortcut clock starts at `2z_j`;
the odd checkpoint y_i is at time `1+S_i`. Set

\[
U_i=\lfloor(L+i+2)\log_2 3\rfloor-L-7,
\quad\delta_i=U_i-S_i,\quad
f_i=2^{-\{(L+i+2)\log_2 3\}},\quad
\Gamma_i=2^{\delta_i}/f_i.
\]

The original charged class still has internal length at most three,
`u+ell<=4`, terminal slack sigma in 0,...,5, and weights
`(100304,79648,58048,44592,20652,12821)`. The cutoff in this note
selects those blocks whose **entry** slack is at most nine.

## 1. The exact cutoff-nine source data

### Proposition 1. Vocabulary, precision and short inverse

For a complete original charged block entered at slack at most nine,
whose crossing index is guarded, there are at most 130 internal words
and 910 complete words. Its complete valuation total is at most 16.

At any bounded-entry anchor a in the retained prescribed family,
`a>=17`, and its inverse depth satisfies

\[
K_a=S_a-51\ge3^r-38\ge r>\operatorname{bitlength}(j)
\qquad(j\ge1).                                      \tag{1}
\]

For any complete incoming prefix W extending the certified P, of length a and total `S_a`,
choose its canonical inverse parameter J and put `K=S_a-51`.
If G is a nonempty proposed following word of length k and total
`1<=V<=16`, with ordered numerator B(G), its unique inverse lift is

\[
\boxed{v_G\equiv8443^{-1}3^{-(a+k)}
\frac{2^V-B(G)-3^k y_a(J)}2\pmod{2^V}.}              \tag{2}
\]

Here `J+2^K v_G` is the refined canonical source residue. Formula (2)
retains the full incoming word and the terminal oddness bit.

**Proof.** An internal word has length ell<=3 and total at most nine,
so its envelope has

\[
\sum_{\ell=0}^3\binom9\ell=1+9+36+84=130
\]

members. At the terminal c, the crossing valuation is at most
`U_(c+1)-S_c=sigma+(U_(c+1)-U_c)<=5+2=7` when that next
index is guarded. This bound is independent of the entry cutoff.
Appending one of 1,...,7 gives at most `7*130=910` complete words
and total at most `9+7=16`.

The certified initial slack is at least 65, so an anchor of slack
at most nine cannot be p. Since `a>=17` and `log_2 3>3/2`,

\[
S_a\ge U_a-9
>L/2+3a/2-14\ge3^r+12.
\]

Integral rounding gives `S_a>=3^r+13`, hence (1). The remaining
inequalities follow from `3^r-38>=r` for r>=4 and
`bit_length(j)<=j<r` for ordinary j>=1.

Finally apply the parent's
[exact source inverse](../../source-bit-forcing-2026-12-08/arithmetic/SOURCE_CURVATURE_AND_EXACT_LIFTS.md),
Corollary 3.1, which is valid through V=55. Its common slope obeys
`d_* mod 2^16=8443`, as follows by reduction of the parent's exact
55-bit constant `23644743928389883`. QED.

The envelope counts are upper bounds, not a claim that all its members
are charged blocks at one phase. Nor does finite source-cylinder
realizability make any of those words shallow at its own growing source
parameter. The last block, truncated at q+1, has no assumed crossing
guard, so its unseen crossing is not put into this 910-word dictionary.

## 2. The source obligation only needs the full endpoint case

The root cutoff theorem gives the following **conditional** sufficient
criterion: a retained actual feasible strict-loss failure with
`m>=658614` cannot also satisfy

\[
\mathcal W_{\le9}\le2100m.
\]

The stronger count condition `48 B_(<=9)<=m` suffices because
`100304/48=6269/3<2100`. Every nonbase prescribed parameter exceeds
the size threshold. These implications do not prove either source
premise.

Accordingly the needed source task may be restricted to actual
prescribed-source prefixes through q **whose actual continuation to n
satisfies the full retained feasible critical-total and central-endpoint
contract**. That contract includes the original guards, `S_n=U_n`,
the strict-loss case being compared, the central band, and its arithmetic
endpoint conditions. A proposed proof is allowed to use that future
information. It need not first prove the weight bound for every guarded
q-prefix, still less for every earlier guarded prefix that might lose
its guard before q.

Write `mathfrak C_t^(9)` for completed charged weight through t:
only original blocks whose crossing has occurred by t are included.
For the unique final block in the partition of visits p,...,q,
let `w_tail^(9)` be its original terminal weight if it is charged and
entered at slack at most nine, and zero otherwise. The parent's
[exact final-charge audit](../../source-bit-forcing-2026-12-08/strategy/EARLY_RAMP_SOURCE_EXCLUSION.md),
Section 5, applies verbatim:

\[
\mathcal W_{\le9}=\mathfrak C_q^{(9)}+w_{\rm tail}^{(9)}.
                                                               \tag{3}
\]

Thus the exact failure condition for this weight budget is

\[
\boxed{\mathfrak C_q^{(9)}>2100m-w_{\rm tail}^{(9)}.}     \tag{4}
\]

No fixed reserve of 100304 is required in this q-prefix formulation,
and no guard at q+1 is used. A first-overweight target with reserve
`2100m-100304` remains sufficient but stronger than needed. If a
first-overweight prefix is used, keep its membership in an eventual
full feasible endpoint case among the hypotheses; dropping that filter
asks for a stronger theorem.

This is a scope correction and task formulation, not a new bound.
Changing the source dictionary into inverse-bit coordinates is exact,
so it cannot by itself supply the missing inequality.

## 3. A computable necessary endpoint filter, inherited from affine extrema

The fixed-prefix upper completion is already explicit in
`research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md`,
Section 1. Coordinatewise endpoint monotonicity and the all-one lower
profile are used in
`research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md`,
Sections 2 and 4. The following formulas merely specialize those
arguments at the current q-prefix; they are not a new extremal theorem.

For its full actual incoming state y_q and total S_q, put

\[
t=n-q,\quad M=U_n-S_q,\quad \lambda_q=3^t/2^M,
\quad H_{\rm tail}=\sum_{i=q+1}^{n-1}f_i,
\quad\Gamma=3^{L+n+2}/2^{L+7+U_n}.
\]

Among all **formal** positive suffixes of length t, total M and
every remaining barrier, the attained extrema are

\[
Y_{\min}=\lambda_q(y_q+1)-2^{t-M},\qquad
Y_{\max}=\lambda_q y_q+\lambda_q/3+
\frac\Gamma3 H_{\rm tail}.                            \tag{5}
\]

Indeed every free cumulative sum contributes the positive increasing
term `3^(n-1-i)2^(S_i-U_n)`. The minimum uses
`S_(q+h)=S_q+h` for `1<=h<t`, and the maximum uses
`S_i=U_i` for q<i<n. Both join the original prefix, have positive
increments, and end at `U_n`, since all barrier increments are at least
one. Summing the geometric lower profile gives the first formula in
(5), while the upper profile gives the second. The incoming y_q,
source scale and cofactor are never restarted.

Let x be the actual checkpoint after P, and retain the root contract's
Lambda and central offsets `B_-,B_+`. Every actual feasible endpoint
must lie in

\[
I_q=[\max(Y_{\min},\Lambda x+B_-,N),\,
       \min(Y_{\max},\Lambda x+B_+)]                    \tag{6}
\]

and be congruent to 1 or 5 modulo six. If this intersection has no such
integer, the q-prefix is excluded from the endpoint case without any
source-count argument. This is a necessary filter; nonempty intersection
does not mean that a formal suffix, or the actual suffix, attains an
integer in it.

For an explicit finite negative control, take incoming odd value 23,
suffix length **two**, total five, and relative cumulative barriers
`(2,4,5)` at positions 0,1,2. The four permitted words
`(1,4),(2,3),(3,2),(4,1)` have endpoints

\[
53/8,\quad107/16,\quad109/16,\quad113/16.
\]

Their extremal interval contains 7, which is odd and not divisible by
three, but no word attains 7. The relative barrier increments are 2,1,
a permitted mechanical phase pattern. This small example is not a
prescribed-source trajectory; it tests the distinction between an
interval test and exact suffix feasibility.

Conversely, if an exact positive suffix from an actual odd incoming
state has an **odd integer** affine endpoint, the complete-word
congruence already makes that suffix actual. Thus an exact arithmetic
endpoint-existence predicate is not an independent cheap substitute
for the full source problem. The interval filter (6) is useful precisely
as a necessary relaxation; it must not be promoted to actualness.

## 4. Charged prefixes force a large evolving source cofactor

Retain the full source cofactor and normalized carry

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
e_i=\frac{2^L C_i}{3^{L+i+2}},\quad
y_i=\frac{3^{L+i+2}+C_i}{2^{S_i+7}},\quad
e_{i+1}-e_i=\frac1{3\Gamma_i}.
\]

Every C_i is a positive odd integer, including for a positive formal
valuation profile. The notation C_i here is the **source cofactor**;
`mathfrak C_i^(9)` continues to mean completed terminal weight.

### Lemma 2. Completed charge gives a lower bound on incoming carry

At any index a>=p on a guarded prefix,

\[
\boxed{e_a>\frac{\mathfrak C_a^{(9)}}{192\cdot100304}
=\frac{\mathfrak C_a^{(9)}}{19258368}.}                 \tag{7}
\]

**Proof.** Each completed charged block has a distinct terminal c<a
with sigma<=5. Its terminal visit contributes

\[
e_{c+1}-e_c=f_c2^{-\sigma}/3>1/192,
\]

because `f_c>1/2`. If B such blocks have completed, their distinct
terminal contributions belong to `e_a-e_p`, so `e_a>B/192`, using
`e_p>0`. Each weight is at most 100304; hence
`mathfrak C_a^(9)<=100304 B`. This proves (7), including B=0.
QED.

### Theorem 3. Height of the direct late-word rational target

Suppose the current prefix is guarded at a and `e_a>=2^16`. For any
nonempty positive word G of length k and total `1<=V<=16`, define

\[
D_{a,G}=3^k C_a+2^{S_a+7}\bigl(B(G)-2^V\bigr).
\]

Then D is an odd positive integer and

\[
\boxed{D_{a,G}>2^{S_a+8}e_a\ge2^{S_a+24},\qquad
h(-1/D_{a,G})>(S_a+24)\ln2.}                           \tag{8}
\]

Here h is the ordinary logarithmic height of a reduced rational number.
For an actual odd incoming checkpoint, G is the complete following
word exactly when

\[
3^{L+a+k+2}+D_{a,G}\equiv0
                \pmod{2^{S_a+V+8}}.                    \tag{9}
\]

**Proof.** The first term in D is odd and the second even. Since
`C_a/2^(S_a+7)=Gamma_a e_a`, the guard gives `Gamma_a>=1`, and
`k>=1`, `B(G)>=1`, `2^V<=2^16`,

\[
\frac{D_{a,G}}{2^{S_a+7}}
=3^k\Gamma_a e_a+B(G)-2^V
\ge3e_a+1-2^{16}>2e_a.
\]

This proves its sign and size. The rational `-1/D` is already reduced,
so its logarithmic height is exactly `ln D`; no cancellation can lower
that height. The full terminal-odd word condition is
`3^k y_a+B(G)-2^V=0 mod 2^(V+1)`. Substitution of the full source
formula for y_a gives (9). QED.

In particular, the two-logarithm expression
`3^(L+a+k+2)*(-1/D_(a,G))-1` has valuation at least
`S_a+V+8` when (9) holds. It is nonzero because D is positive, but
its second rational base has height at least linear in S_a. The inherited
early-ramp estimate used a fixed cofactor after the length-16 prefix.
It cannot be reapplied here with a height bound depending only on that
old prefix. The exact lower bound (8) identifies the lost hypothesis;
it is not a source occupation upper bound.

### Corollary 3.1. The height obstruction is present in a heavy nonbase case

If a guarded completed-charge prefix satisfies

\[
\mathfrak C_a^{(9)}>2100m-100304,
\qquad m\ge601007860,
\]

then `e_a>2^16`, so Theorem 3 applies to every candidate G of total
at most 16. Every nonbase prescribed parameter satisfies the displayed
size condition; at the comparison parameter r=18 already
`m=1646537064`.

**Proof.** The exact product is

\[
2^{16}\cdot192\cdot100304=1262116405248,
\]

whereas
`2100*601007860-100304=1262116405696`, larger by 448.
Use (7). The size comparison follows from the monotonicity of
`floor(17(2*3^r+1)/8)-16`. QED.

Any failure of the budget in (4) has completed weight greater than
`2100m-100304`, because the final weight is at most 100304. Thus the
height diagnostic applies within every nonbase heavy candidate that the
new arithmetic task needs to exclude. It does not itself exclude one.

## 5. Concrete next arithmetic task and limits

The missing result is a source-dependent restriction on charge for the
actual full endpoint cases in Section 2. The exact inverse (2), the
true final charge (3), and the necessary endpoint filter (6) may all be
used. None supplies a count of zero refinements by itself.

The direct logarithmic target (9) retains the entire incoming cofactor,
as it must, but Theorem 3 shows why it is not a small-height target
after substantial charge. A proposed multi-entry elimination must now
exhibit its exact integer identity and a proved bound on the height
**after reduction**. In particular it must explain how the large C_a
contribution is eliminated without also eliminating the source condition
or silently replacing the original y_a by an unrelated odd state.
Only then could the inherited logarithmic-form estimate give an
additional arithmetic exclusion. No such elimination or height-saving
identity has been proved in this checkpoint.

The checker separates finite full-word source cylinders, elementary
precision/vocabulary arithmetic, the small suffix negative control,
and formal carry/cofactor identities. It records source hashes and does
not construct any full nonbase source or trajectory. The uniform height
claim rests on the ordinary proof above, not on sampling.
