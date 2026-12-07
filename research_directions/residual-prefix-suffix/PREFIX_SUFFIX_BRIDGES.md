# Exact residual bridges and the frontier of bounded suffix pruning

## Result and scope

The main result is a quantitative limitation of a natural continuation of the
carry-lifting method. At the final noncrossing total `s=U_n`, retain an exact
surviving forward prefix of length `p`, and put `m=n-p`. If `m>=7k+1`, the
depth-`k` backward test developed below can discard at most

\[
 1+\left\lceil\frac{\Gamma_n(7k-1)}6\right\rceil
\]

additional odd endpoints beyond the exact two-sided prefix interval and the
elementary condition `Y!=0 mod3`. Every interior endpoint has an explicitly
constructed exact backward suffix with valuations in `{2,3,4,5}` that passes
every test in this relaxation. Since `1<Gamma_n<2`, the extra exclusions are
`O(k)`. When `m` is proportional to `L` and `k=O(log L)`, order `L` candidates
remain. This is a limitation of the specified interval/residue bridge test;
it is not a limitation of every possible use of the exact middle source.

There are also two constructive results: a complete, exact arithmetic bridge
criterion, and a backward branch-and-prune procedure whose individual branch
range is obtained from a monotone scalar inequality. The procedure makes a
few finite exclusions beyond the elementary residue test, without following
the unknown forward trajectory. Its complete version is not claimed to be
faster than trajectory replay. Indeed a forward decoder makes the replay
equivalence precise.

All statements preserve the original target `N`, the prescribed residual
source, positive odd endpoints, and the original coefficient barriers. No
all-index residual descent, complete carry exclusion, or new `4L` balance
bound is proved.

## 1. Baseline and notation

Baseline: repository commit `c4fe56e` and the already established results in

- `research_directions/residual-carry-lifting/BEATTY_CARRY_PRUNING.md`;
- `research_directions/residual-carry-lifting/CARRY_PRECISION_AND_FINITE_LIFTING.md`;
- `research_report/sections/carry_lifting.tex`, especially its necessary
  missing-prefix offset test;
- `research_directions/first-passage-offsets/SOURCE_FILTER.md`.

Let

\[
\begin{gathered}
r\ge4,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
c_r=29\ (r\text{ odd}),\quad c_r=13\ (r\text{ even}),\\
H=(3^{L+2}+c_r)/64,\quad b=v_2(H),\quad z=H/2^b,\\
T_0=L+6+b,\quad \kappa=\log_2 3,\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-T_0.
\end{gathered}
\]

Work within `n<=3L-2` and screen `Gamma_0>1`. The baseline theorem says that
an exact word survives above the original `N` if and only if its cumulative
valuations satisfy `S_i<=U_i` at every checkpoint. The odd-state guards are
equivalent to the guards on every intervening shortcut state. No censored
restart target is substituted for `N`.

Fix an actual surviving prefix of length `p`, total `t=S_p`, and endpoint
`x=y_p`. Set

\[
 \bar U_i=U_{p+i}-t.
\]

Then `barU_0>=0`, every increment of `barU` is one or two, and
`barU_i-i` is nondecreasing. In particular `barU_i>=i`.

For a positive word `a=(a_1,...,a_m)` with total `u`, let

\[
 P_i=\sum_{j=1}^i a_j,\quad P_0=0,\qquad
 B_m(a)=\sum_{i=0}^{m-1}3^{m-1-i}2^{P_i}.
\]

## 2. A complete bridge criterion

Suppose a fixed suffix of length `k`, total `v`, and numerator `C_k` is
proposed for an odd endpoint `Y`. The established suffix congruence is

\[
 2^vY\equiv C_k\pmod{3^k},\qquad
 Z=\frac{2^vY-C_k}{3^k}.
\]

When `Z>0`, this makes `Z` odd and makes the entire suffix exact. Retain the
suffix's original coefficient barriers and lower-height guards. Put

\[
 m=n-p-k,\qquad u=s-t-v,\qquad D=2^uZ-3^m x. \tag{1}
\]

**Exact bridge criterion.** The known prefix and suffix join to an actual
surviving word of the prescribed source with total `s` if and only if

\[
 D=B_m(a)
\]

for a positive `m`-part word of total `u` satisfying
`P_i<=barU_i` for all `i`.

For `m=0`, this means `u=0` and `Z=x`. For `m>=1`, terminal oddness is
essential: equation (1), together with odd `Z`, is the full source filter

\[
 3^m x+B_m=2^uZ,
\]

including the extra oddness bit. The exact source theorem therefore gives
every middle valuation and every intermediate odd state. The barriers give
every original-target guard. Conversely an actual joining word supplies
the same identity and every displayed constraint. Thus the criterion is
complete; membership in its extremal interval alone is not complete.

This is stronger than retaining only `0<E<=M` for a wholly unknown prefix:
the actual checkpoint `x`, both sharp extrema, the exact remaining total,
and all intermediate modular constraints remain present.

## 3. Exact extrema and a fast upper formula

For `1<=m<=u<=barU_m`, the exact extremal numerators are

\[
 \ell_m=3^m-2^m,\qquad
 \mathcal B(m,u)=3^{m-1}+
 \sum_{i=1}^{m-1}3^{m-1-i}2^{\min(\bar U_i,u-m+i)}. \tag{2}
\]

The minimum uses `P_i=i` for `i<m` and places all excess divisions in the
last valuation. This is feasible because `barU_i>=i`. The maximum uses
`V_i=min(barU_i,u-m+i)`, `V_0=0`, and `V_m=u`. Each of the two sequences in
the minimum increases by at least one, so their minimum does too; hence it
defines a positive composition. Every feasible `P_i` is at most `V_i`, and
the numerator is increasing in each coordinate. This proves both sharpness
and attainment. It does not make the maximizing word actual from `x`.

For efficient evaluation put `c=u-m` and

\[
 h=\max\bigl(\{i:1\le i<m,\ \bar U_i-i\le c\}\cup\{0\}\bigr),
 \quad q=m-h-1,
\]

and precompute

\[
 A_h=3^h+\sum_{i=1}^{h}3^{h-i}2^{\bar U_i}.
\]

Because `barU_i-i` is nondecreasing, the maximum first follows `barU_i`
and then follows `c+i`. Summing the second portion as a geometric sum gives

\[
 \mathcal B(m,u)=3^qA_h+2^{c+h+1}(3^q-2^q). \tag{3}
\]

The formula includes `h=0` and `q=0`; the fixed coordinate `P_0=0` is
never replaced by `barU_0`.

## 4. An exact backward branching interval

Assume `m>=2`, `m<=u<=barU_m`, and
`ell_m<=D<=B(m,u)`. Write `w=P_{m-1}`. The final numerator recurrence is

\[
 D=3D'+2^w,\qquad D'=\frac{D-2^w}{3}. \tag{4}
\]

Define

\[
 G(w)=3\mathcal B(m-1,w)+2^w.
\]

On `m-1<=w<=barU_{m-1}`, `G` is strictly increasing: the extremal
numerator is nondecreasing with its total, and `2^w` is strictly
increasing. Thus all last sums for which the child passes its two extrema
form one interval before a parity restriction. Explicitly,

\[
\begin{gathered}
 m-1\le w\le\min\{u-1,\bar U_{m-1},
          \lfloor\log_2(D-3\ell_{m-1})\rfloor\},\\
 G(w)\ge D,\qquad 2^w\equiv D\pmod3. \tag{5}
\end{gathered}
\]

If `D-3 ell_(m-1)<=0`, the interval is empty. If `D=0 mod3`, there
are no children. Otherwise the last congruence fixes the parity of `w`:
even for `D=1 mod3`, odd for `D=2 mod3`. The lower cutoff from `G(w)>=D`
is found by binary search, and the upper logarithm is an integer bit length.
There are no numerical logarithms in the driver.

**Proof of exactness of (5).** The lower child bound
`D'>=ell_(m-1)` is equivalent to `2^w<=D-3 ell_(m-1)`. The upper child
bound is equivalent to `D<=G(w)`. The other bounds express positivity of
the last valuation and the preceding barrier. Finally the congruence is
exactly the condition that `D'` is integral. These implications reverse.

Recursing on every allowed `w` gives a complete test for the discrete set
in Section 2. The base is `B_1=1`; the final valuation equals the remaining
total. A depth cutoff leaves an explicitly unresolved middle. An exhausted
tree is a valid exclusion; a surviving leaf only certifies the necessary
relaxation. A resource limit also means unresolved, never excluded.

For an odd candidate endpoint, the same congruence reconstructs the last
odd predecessor as `(2^(u-w)Z-1)/3`. The numerator is odd. Positivity and
the original coefficient barrier are retained at each node. An exact
positive prefix plus a positive middle numerator also yields the original
height lower bound. The controls independently check the reconstructed
states and their original-target guards.

## 5. Forward decoding and the precise replay frontier

For `m>=2`,

\[
 B_m=3^{m-1}+2^{a_1}B_{m-1}(a_2,\ldots,a_m).
\]

The latter numerator is odd. Therefore, if a representation exists,

\[
 a_1=v_2(D-3^{m-1}),\qquad
 D_1=(D-3^{m-1})/2^{a_1}. \tag{6}
\]

Continue with `(m-1,u-a_1,D_1)`, and at the last step require numerator
one and use the remaining positive total. This proves that the numerator
representation at fixed length and total is unique, even before imposing
barriers. Invalid signs, exhausted total, or a nonunit last numerator reject
it. Barriers are then checked on its partial sums.

The prescribed-source specialization explains exactly why the complete
decoder is not a new route around trajectory replay. Equation (1) gives

\[
 D-3^{m-1}=2^uZ-3^{m-1}(3x+1). \tag{7}
\]

If `a=v_2(3x+1)<u`, the valuation in (7) is exactly `a`, independently
of `Z`. If `a>=u`, no positive representation with `m>=2` can fit: the
first valuation returned by (6) is at least `u`, leaving no room. After
peeling a valid step, the same equation holds for the next actual state and
the unused total. Thus every odd endpoint candidate shares the actual
valuation prefix of `x` for as long as the cumulative divisions are
strictly below the available `u`. At the final state the exact endpoint
equality decides the remaining candidate.

Equivalently all odd candidates satisfy the same full initial congruence

\[
 D\equiv2^u-3^m x\pmod{2^{u+1}}.
\]

A fixed backward suffix replaces `u` by `u-v` and the remaining length by
`m-k`. Within a fixed suffix-total class, these same candidate-independent
forward digits remain forced. Merely alternating the two complete decoders
does not supply new source precision or a uniform descent theorem.

## 6. Main theorem: an explicit unresolved bulk at bounded suffix depth

Now specialize to `s=U_n` and start before any suffix is fixed. Put

\[
\begin{gathered}
 m=n-p,\quad u=U_n-t,\quad
 \Lambda=3^m/2^u=\Gamma_n/\Gamma_p,\quad \Gamma=\Gamma_n,\\
 A=\mathcal B(m,u)/2^u,\quad
 \ell=(3^m-2^m)/2^u.
\end{gathered}
\]

Here `1<Gamma<2`, `Gamma_p>1`, and hence `0<Lambda<2`. Because
`u=barU_m`, the maximum in (2) uses every `barU_i` for `1<=i<m`.

**Bounded-suffix frontier theorem.** Let `k>=1` and `m>=7k+1`.
Every odd `Y>=N` with `3` not dividing `Y` and

\[
 1+\Lambda\ \le\ F:=Y-\Lambda x\ \le\
 A-\frac{\Gamma(7k-1)}3 \tag{8}
\]

has an exact positive odd backward suffix of length `k` for which every
original coefficient barrier, every lower-height guard, every remaining
total constraint, both middle extrema, and all the recursive congruences
in (5) pass. In particular the depth-`k` test cannot exclude `Y`.

### Proof

**A bounded exact inverse.** Use this rule for the current odd state:

| Current state modulo 9 | 1 | 2 | 4 | 5 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| Chosen inverse valuation | 2 | 3 | 2 | 3 | 4 | 5 |

For every entry, `2^aY=1 mod3` but `2^aY!=1 mod9`. Hence
`Z=(2^aY-1)/3` is positive odd and not divisible by three. Since `a>=2`,
`Z>=Y`, with strict inequality for `Y>1`. Repeat the rule `k` times.
If `v_j` is the cumulative reverse total, then

\[
 2j\le v_j\le5j. \tag{9}
\]

The actual backward states stay above `N`. Also
`U_n-U_(n-j)<=2j`, so

\[
 S_{n-j}=U_n-v_j\le U_{n-j}.
\]

All suffix coefficient barriers therefore hold.

**There is room for the middle.** Since
`U_n-U_p>=floor(m kappa)` and `t<=U_p`,

\[
 u-m\ge\lfloor m\kappa\rfloor-m\ge4k. \tag{10}
\]

The last inequality follows from `m>=7k` and `3^7>2^11`; the integer
sequence `floor(j kappa)-j` is nondecreasing. Writing `v=v_k`, (9)--(10)
give `u-v>=m-k`. The terminal barrier for that middle follows from the
already checked suffix barrier.

**The lower endpoint costs less than one.** Every valuation in the suffix
is at least two, so its affine offset satisfies

\[
 F_k\le1-(3/4)^k<1.
\]

The minimum total offset with this suffix is

\[
 A_{\min}^{\rm suffix}
 =F_k+\frac{3^k}{2^v}
       \frac{3^{m-k}-2^{m-k}}{2^{u-v}}
 <1+\Lambda. \tag{11}
\]

**Only the last `7k-1` offset terms can be lost from the maximum.** For
`1<=i<=m-7k`,

\[
 \bar U_m-\bar U_i-(m-i)
 \ge\lfloor(m-i)\kappa\rfloor-(m-i)\ge4k\ge v-k.
\]

Consequently the maximum middle partial sum
`min(barU_i,u-v-(m-k)+i)` still equals `barU_i` through `i=m-7k`.
Its initial coordinate is still zero. Completing this maximum middle by
the fixed suffix gives a feasible full formal word. Relative to the
unrestricted maximum `A`, only indices
`i=m-7k+1,...,m-1` can have decreased. Each original term is strictly less
than `Gamma/3`, because

\[
 \frac{3^{m-1-i}2^{\bar U_i}}{2^u}
 =\frac{\Gamma}{3}\,2^{-\{(L+p+i+2)\kappa\}}
 <\frac{\Gamma}{3}.
\]

Thus its maximum total offset obeys

\[
 A_{\max}^{\rm suffix}>A-\frac{\Gamma(7k-1)}3. \tag{12}
\]

By (8), (11), and (12), the required offset lies strictly between the
two extrema for this fixed suffix. Its actual backward lift is odd, so
the required middle numerator is an integer. It passes the middle
interval, and the final lifted state is not divisible by three. The same
argument applies after each shorter reverse prefix, or follows by mapping
the middle interval forward through the remaining fixed suffix. Hence
every ancestor passes (5), and the branch is retained. This proves the
theorem. No exact attainability of the middle numerator is asserted.

### Corollary: at most order `k` additional carry exclusions

Start with odd endpoints in `[Lambda x+ell,Lambda x+A]` and delete those
divisible by three. Any further exclusion by the depth-`k` test must lie
outside (8). The lower band has width

\[
 1+\Lambda-\ell=1+2^{m-u}\le1+2^{-4k}<2,
\]

so it contains at most one odd endpoint. The upper band is half-open and
has length `Gamma(7k-1)/3`, hence contains at most
`ceil(Gamma(7k-1)/6)` odd endpoints. This proves the bound stated at the
start. It remains valid if the two bands overlap or the displayed bulk is
empty.

All these endpoint candidates are above the original target: the actual
prefix has `x>=Gamma_p N`, so `Lambda x>=Gamma_n N>N`.

For `m` proportional to `L` and `k=O(log L)`, the bulk is nonempty and has
length of order `m`: indeed

\[
 A>\Lambda/3+\Gamma(m-1)/6,
\]

because every noninitial rounding factor is greater than `1/2`. Odd
integers not divisible by three have density `1/3` on the real line with
bounded gaps. Thus order `L` candidates explicitly survive this
relaxation. This statement uses the exact residual barriers and an actual
forward prefix, not an ensemble approximation.

More quantitatively, let `m>=14k+10`. The bulk length `W` obeys

\[
 W>\frac{\Gamma(m-14k+1)}6-1-\frac{2\Lambda}3
   >\frac{m-14k-9}{6}>0,
\]

using `Lambda<Gamma` and `Gamma>1`. Every real interval of length `W`
contains at least `2 floor(W/6)` odd integers not divisible by three:
partition it into disjoint half-open subintervals of length six, each of
which contains exactly two such integers. Therefore the retained count is
strictly greater than

\[
 \frac{m-14k-45}{18}. \tag{13}
\]

In particular, for `m` tending to infinity and `k=o(m)`, the relaxation
retains `Omega(m)` endpoints. Logarithmic carry decoding consequently does
not become carry exclusion merely by adding these exact middle intervals.

## 7. Exact finite findings

The driver uses `n=floor(17L/8)`, the exact source, and exact integer
arithmetic throughout. The following table uses `s=U_n` and reverse depth
nine. “After interval” uses the actual forward checkpoint; “after mod3”
also removes only terminal multiples of three. The final column counts
genuine further exclusions by the backward bridge.

| r | Known prefix p | Original carry window | After interval | After mod3 | Retained relaxed carries | Additional exclusions |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 16 | 79 | 75 | 50 | 48 | 2 |
| 5 | 16 | 231 | 228 | 152 | 150 | 2 |
| 6 | 16 | 376 | 374 | 249 | 248 | 1 |
| 7 | 16 | 1277 | 1274 | 849 | 848 | 1 |
| 4 | 173 | 79 | 40 | 26 | 24 | 2 |
| 5 | 517 | 231 | 115 | 76 | 75 | 1 |
| 6 | 1550 | 376 | 188 | 125 | 124 | 1 |
| 7 | 4648 | 1277 | 638 | 425 | 424 | 1 |

The half-length prefixes are still before the known first descents. No
trajectory information beyond the selected prefix is used in these
candidate tests. The receipt separately records the minimal depths with
`3^k` at least the original carry-window cardinality and the adjacent
total `s=U_n-1`. No tested candidate search reached its resource limit.

**A short genuine exclusion.** At `r=4,p=16,n=346,s=639`, candidate `J=73`
passes both the two-sided interval and `Y!=0 mod3`. Its reverse tree has
nine nodes. Its only initial inverse valuations are `1,3,5`. The terminal
branches `(1)`, `(3,2,2)`, and `(5,1)` have a remaining endpoint divisible
by three; `(3,4,1)` has an empty next last-sum interval. The exact tree,
source, endpoint, and numerator are in `r4_J73_rejection_certificate.json`.
This certificate does not run the remaining 330-step forward trajectory.

**An explicitly unresolved bridge.** In the same class, `J=71` passes
depth nine with chronological suffix `(2,2,4,1,1,2,3,2,2)`, total 19. The
remaining middle has length 321 and total 569. Its required numerator is
strictly between the extrema, but no middle representation is asserted.
Exact data are in `r4_J71_bridge_witness.json`. It is a candidate endpoint,
not an actual survivor at the fixed objective.

The sibling parameter-cylinder component turns this same retained bridge
into a full formal near-completion: it preserves the actual 16-step prefix,
the nine-step suffix and every barrier, but has
`0.027321<=X-Y<0.027322` and fails the full source filter after exactly 52
normalized source bits. Its complete word is the witness
`r4_J71_depth9_cross_branch` in that component's receipt. The independent
reconstruction and scope review are recorded in
`PARAMETER_PATH_CROSS_REVIEW.md` and
`parameter_path_cross_review_receipt.json`. This is a concrete defect in
attainability at a retained bridge, not an actual orbit at the fixed target.

**Actual-survivor controls.** The test retains genuine zero-carry prefixes
at `(r,n,s)=(4,214,429),(5,660,1327),(6,2241,4400),(7,6391,12684)`.
Their respective terminal barrier depths are `1,0,2,1`; only the second
lies in the last noncrossing total itself. Every original-target guard and
every backward lifted valuation is checked. The `r=5,n=660` zero-carry
case is the existing near-crossing obstruction. Closed eight-step bridges
recover each actual suffix exactly and reject neighboring wrong odd
endpoints. The known finite descents occur later; they are controls, not
inputs to the carry pruning.

## 8. Verification and reconciliation recommendation

`verify_prefix_suffix.py` writes `prefix_suffix_receipt.json` and the
short rejection certificate. The current receipt records **802,773 exact
assertions**, 113 exhaustive formal classes, 404 feasible formal words,
and 2,945 tested odd numerator values. It compares the complete reverse
search and forward decoder against direct composition enumeration, checks
the sharp extrema and branch cutoffs, reconstructs all selected actual
suffixes, and independently constructs the bounded inverse rule for every
tested endpoint in the theorem's bulk. The receipt also contains all
candidate counts, precise categories of exclusions, unresolved suffix
witnesses, hashes, and the driver hash. The original proof range is checked
through the retained barriers; the theorem does not rely on floating-point
output. Decimal coefficient values in the receipt are display-only.

The recommended reconciliation is to keep the small finite bridge
certificates as exact diagnostics, and make the symbolic bulk theorem the
main conclusion of this angle. Combining a known prefix, the original
barriers, the sharp missing-middle interval, and a logarithmic exact suffix
does not remove the required linear-size carry family. The obstruction is
the discrete attainability of the middle numerator, not an omitted
off-by-one guard or lack of endpoint oddness.

A continuation needs a source-specific restriction on that middle
attainability which is not implied by these local intervals and suffix
congruences. Extra dyadic/parameter-cylinder information could matter only
if it supplies a relation beyond the forced forward prefix and the old
CRT precision budget. The forward decoder shows exactly when merely
restating full attainability becomes the original trajectory calculation.
The present theorem does not rule out a stronger relation, an additional
middle residue, or a nonlocal constraint; none is proved here.
