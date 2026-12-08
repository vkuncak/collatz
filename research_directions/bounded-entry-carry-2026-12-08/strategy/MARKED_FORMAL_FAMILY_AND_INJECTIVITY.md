# A marked formal family with injective long past words

Date: 8 December 2026. Frozen recovered parent research:
`29954f07112df5041d64955940ec773968b32b8e`.

This is a fresh reconstruction of the complete ordinary argument
preserved in the conversation during the workspace outage. It is not
a byte-for-byte recovery of the missing next-stage files. The stronger
collision proof had not been written to a file before that outage;
its prior chat derivation is now supplied in full, with a new checker
and receipt. No former announced finite count is reused.

## 1. Result and exact scope

For `L>=3500`, the frozen changing-slack completion admits exponentially
many positive **formal valuation completions** preserving its original
coefficient scale, barriers, critical total, strict real central band,
and linear number of expensive one-visit renewals. Their constant-slack
episodes have at most three visits, and every mechanical valuation
interval after the fixed prefix has at most **191 visits**.

For `L>=6000`, an exponential subfamily also has every length

\[
k=\left\lceil\frac{12(L+5)}{19}\right\rceil
\tag{1}
\]

past word ending at an index `p,...,q` distinct. This is stronger than
the selected level-zero-through-five dictionary injection required by
the frozen source-window theorem.

No completion is asserted to be an actual prescribed-source trajectory.
The theorem supplies no integer checkpoints, endpoint oddness or
nondivisibility by three, actual source congruence, or simultaneous
realization of full two-sided CRT cells and interval locations. It does
not show survival of every arithmetic filter. It shows that the specific
formal band, residence, bounded local vocabulary, and long-word
injectivity conditions alone do not force a small renewal count.

## 2. Frozen source and the unmarked completion

Retain the prescribed source contract

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]

with the actual prefix

    P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1), p=16, S_p=51.

The shortcut clock begins at `2z`; `z` is at time one and odd
checkpoint `y_i` at time `1+S_i`. The original target remains `N`.
Set

\[
\kappa=\log_2 3,\quad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad w_i=U_i-U_{i-1},\quad\delta_i=U_i-S_i,
\]
\[
f_i=2^{-\{(L+i+2)\kappa\}},\quad
\Gamma_i=2^{\delta_i}/f_i,
\quad e_{i+1}-e_i=1/(3\Gamma_i),
\]
\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad d=\lfloor3m/4\rfloor,
\quad q=p+d,\quad \Delta e=e_{q+1}-e_{p+1}.
\]

Use the complete ordinary construction in the frozen
[changing-slack proof](../../changing-slack-renewals-2026-12-08/renewal/CHANGING_SLACK_MECHANICAL_TAILS.md).
Starting after P, set

\[
S^0_{p+h}=\min(51+3h,U_{p+h}-1)
\]

until the first slack-one hit, at relative index a and absolute index
`A=p+a`. The unmarked tail is

\[
\delta^0_i=w_i-1\quad(A<i<n),\qquad \delta^0_n=0.
\tag{2}
\]

The parent proof gives

\[
L/4-33/2<a<3L/7,
\tag{3}
\]

positive valuations, all barriers, the critical total `S^0_n=U_n`,
and the strict real band. Ramp valuations before the hit are three,
the hit valuation is two or three, the first tail valuation is two,
and the interior tail valuations are `a^0_i=w_(i-1)`.

For later use define the tail length and number of complete 96-blocks:

\[
T=n-A-1=m-a-1,\qquad F=\lfloor T/96\rfloor.
\tag{4}
\]

From (3) and `n>17L/8-1`,

\[
T>95L/56-18,\qquad
\boxed{F>95L/5376-19/16.}
\tag{5}
\]

Also `F<T/96+1` and, more simply for our upper estimate,
`F<=T/96<m/96<17L/768<L/20`.

## 3. One of two mandatory marks in each 96-block

The complete block numbered j, for `0<=j<F`, consists of indices

\[
A+96j+1,\ldots,A+96j+96.
\]

A mark must be at the end of an adjacent pair `22` in the barrier
increments. Choose two deterministic candidate positions in each block:

- `c_j^0` is the least end of a pair `w_(c-1)=w_c=2` whose two
  increments both lie in slots 1 through 12. Its offset is 2 through 12.
- `c_j^1` is the corresponding least end in slots 49 through 60.
  Its offset is 50 through 60.

### Lemma 1. Both candidates always exist

Every twelve consecutive barrier increments contain an adjacent `22`.
There are no adjacent `11` and no three adjacent `222`.

**Proof.** The exact comparisons `3^2>2^3`, `3^3<2^5`, and
`3^12>2^19` give respectively a minimum two-increment sum of three,
a maximum three-increment sum of five, and a minimum twelve-increment
sum of nineteen. The first two conclusions follow directly. If a
twelve-increment word had no adjacent twos, it would contain at most
six twos and have sum at most eighteen, a contradiction. QED.

Choose exactly one of `c_j^0,c_j^1` in each complete block, independently.
Let `b_i=1` at the chosen positions and zero elsewhere on `A<i<n`.
No mark is placed in the last incomplete block. Define

\[
\boxed{\delta_i=w_i-1-b_i\quad(A<i<n),\qquad\delta_n=0,}
\tag{6}
\]

and leave the entire prefix through A unchanged. Equivalently,

\[
\boxed{S_i=U_{i-1}+1+b_i\quad(A<i<n).}
\tag{7}
\]

There are exactly `2^F` distinct formal valuation completions. Their
cumulative totals differ at a chosen candidate whenever the mark choice
differs, so distinct choices give distinct words, whether or not their
real endpoints happen to coincide.

### Lemma 2. Positive valuations and isolated valuation-three marks

Every marked completion has positive integer valuations and all the
original barriers. The initial tail valuation remains two, the terminal
valuation remains `w_n+w_(n-1)-1` in `{2,3}`, and each mark at i
changes the two adjacent tail valuations from `2,2` to `3,1`.
All other interior tail valuations remain one or two. Marked threes
are isolated, with distances between consecutive marks from 38 to 154.

**Proof.** At a candidate both `w_(i-1)` and `w_i` are two.
Lowering its slack by one raises `S_i` by one, thus raises valuation
`a_i` from two to three and lowers `a_(i+1)` from two to one.
Different marks are separated: the smallest possible adjacent-block
gap is `96+2-60=38`, and the largest is `96+60-2=154`.
Thus these changes do not overlap. All other totals are unchanged.
Each marked slack is zero, and every unmarked tail slack is zero or
one, so barriers hold. No candidate is at A+1 or n-1; the first join
and final valuation therefore retain their parent values. QED.

## 4. Complete real band and expensive renewals survive

### Theorem 3. The fallback formal-family theorem

For `L>=3500`, all `2^F` marked completions have positive formal
states above N, preserve the original prefix and coefficient/carry
normalization, satisfy `S_n=U_n`, and lie strictly inside the original
**real** central band. Every tail visit `A+1,...,q` remains a complete
one-visit expensive renewal in the original partition, so

\[
B_*\ge d-a>261L/224-55/4,
\tag{8}
\]

and

\[
\Delta e>m/60+7L/48-361/180.
\tag{9}
\]

The six-level terminal charge also obeys
`W>=79648(d-a)`, since each such block ends at level zero or one.
These are lower bounds on formal completions, not actual source counts.

**Proof.** Positivity and barriers follow from Lemma 2 and the parent
prefix. The original coefficient is greater than one, and positive
carry gives `y_i=Gamma_i(2^L+e_i)>N` for every formal checkpoint.
The unchanged final slack zero gives the critical total and preserves
the endpoint coefficient `Gamma=Gamma_n` in `(1,2)`.

For the band, retain

\[
H=\sum_{p<i<n}f_i,\quad
G^0=\sum_{p<i<n}f_i2^{-\delta_i^0},\quad
G=\sum_{p<i<n}f_i2^{-\delta_i}.
\]

Each mark lowers a level-one slack to zero and adds exactly `f_i/2`
to G. Since `1/2<f_i<1`,

\[
0<G-G^0<F/2<L/40.
\tag{10}
\]

Use the unchanged parent constants

\[
\begin{gathered}
\Lambda=\Gamma/\Gamma_p,\quad
A_0=\Lambda/3+(\Gamma/3)H,\quad c_0=62\Gamma/3,\\
a_0=1+\Lambda,\quad W_{\rm band}=A_0-c_0-a_0,
\quad B_-=a_0+W_{\rm band}/3,\quad B_+=a_0+2W_{\rm band}/3.
\end{gathered}
\]

The real offset is `C=Y-Lambda*y_p=Lambda/3+(Gamma/3)G`.
The lower-band margin increases. The parent upper-band bound, explicitly
scaled by `3/Gamma`, yields

\[
\begin{split}
\frac3\Gamma(B_+-C)
&>\frac{5L-4286}{96}-\frac L{40}\\
&=\frac{13L-21430}{480}>0 \qquad(L\ge3500).
\end{split}
\tag{11}
\]

All auxiliary feasibility inequalities and positive band width retain
their parent meanings. Endpoint arithmetic is not asserted.

For every `A<i<n`, (7) gives `S_i>U_(i-1)`. Hence each such i
is a renewal anchor: the block containing its preceding visit must
end by i. The next crossing after i is i+1, since
`S_(i+1)>U_i`. As `q+1<n`, all tail visits through q are complete
one-visit blocks, including the final block ending at q+1. Their
undershoot is `delta_i` in `{0,1}`, so they belong to the original
expensive set. The lower count (8) follows exactly as in the parent.
Lowering slack can only increase the original carry increments
`f_i2^(-delta_i)/3`, so the parent's strict bound (9) is preserved.
The corresponding charge is either100304 or79648 at each tail visit.
QED.

The parent interrupted-cap score still fails: its deletion argument
uses only tail slack at most one, which (6) preserves. Alternatively,
marked cumulative totals are never smaller than the unmarked totals,
so the upper-cap admissible set can only shrink. The unchanged ramp
remains available. This observation does not assert failure of every
possible cover or arithmetic test.

## 5. Every mechanical interval is short

### Proposition 4. Residence controls survive numerically

On the completed formal word beginning at p, every constant-slack
episode has at most three visits. Every interval of mechanical valuations
of slope kappa has at most **191 visits**.

**Proof.** The ramp strictly decreases slack. In the unmarked tail,
zero levels are isolated and runs of ones have length at most two by
Lemma 1. A mark changes the pattern at the end of a `22` pair:
the preceding level remains one, the marked level becomes zero, and
the next level is zero because no `222` occurs. Thus marked zeros
form at most a two-visit run; separated marks cannot merge such runs.
The join at A can add one visit to a level-one episode. The terminal
zero can add one to the unmarked last tail level; no mark occurs near
that endpoint. The resulting bound is three.

A mechanical valuation word of slope `1<kappa<2` contains only the
symbols one and two. The ramp threes and the isolated marked threes
therefore split every such interval. Between consecutive marks there
are at most153 non-three transitions. Before the first mark, the last
ramp three ends at `J` in `{A-1,A}`; the first mark has offset at
most60, so the initial non-three run has at most60 transitions.

For the final run, write `T=96F+R`, `0<=R<=95`. If the last mark
has offset c in `[2,60]`, the number of subsequent transitions through
n is at most

\[
n-(A+96(F-1)+c)=96+R+1-c\le190.
\]

Counting this final run as if every transition were non-three is
conservative, even when the terminal valuation is three. Thus every
non-three run has at most190 transitions, corresponding to at most191
visits in a mechanical interval. QED.

For `L>=3500`, these lengths are smaller than the inherited
constant-level and two-level mechanical residence cutoffs. Their
shared-dictionary inequalities also hold numerically when such episodes
are used: every summand `(v_j-k)_+` is zero. This is compatibility
with these stated necessary inequalities, not an assertion of actualness.

## 6. An exponential family with every long past word distinct

For this section assume `L>=6000` and **fix block zero to its late
candidate**. This leaves `F-1` free bits and `2^(F-1)` assignments.
For `j=1,...,F-1`, set

\[
X_j=b_{c_j^0},\qquad b_{c_j^1}=1-X_j.
\tag{12}
\]

All positions and their roles as early, late, or unmarked are determined
by the fixed barrier sequence before any bits are chosen.

Use the exact symbolic source prehistory
`Q=(1^(L-1),2,3,3)` before P. Its actual validity for the prescribed
parameters is proved in the frozen
[source-window theorem](../../changing-slack-renewals-2026-12-08/arithmetic/SOURCE_WINDOWS_AND_RENEWAL_CAPACITY.md).
The post-P part here is still only formal. With k from (1), `k<=L+2`,
so every k-past word ending at an index in `p,...,q` is defined.
Negative indices name prehistory only; the formulas for S and U will
be used below only at positive indices near or after A.

### Lemma 5. Only late windows can collide

Any repeated k-past word ending at indices in `p,...,q` must have
entry-state indices `s<t` with

\[
s,t\ge J-1\ge A-2,\qquad 0\le\delta_s,\delta_t\le5,
\tag{13}
\]

where the fixed last adjacent `33` ends at `J=A-1` or `J=A`.

**Proof.** The symbol six occurs uniquely at prefix valuation index12.
Every window ending at `i<=k+11` contains it; its relative position
determines i. Such windows are distinct from one another and from all
later windows, which omit it.

The ramp has consecutive threes through A-1. Its final hit is two or
three, and the first tail valuation is two. All later marked threes are
isolated. Thus the last adjacent `33` ends at the fixed J just stated.
For remaining endpoints `i>=k+12`, one has `i>A`, because
`k+12>A` follows from (3) and `27L>112`. Every such window that
contains `33` contains the last occurrence ending at J. Its relative
position uniquely identifies i. A window without `33` therefore has
entry index `i-k>=J-1>=A-2`.

At A, slack is one. The preceding ramp drops by at most two per
transition, so `delta_(A-1)<=3` and `delta_(A-2)<=5`; all later
levels are zero or one. This proves (13). QED.

### Lemma 6. Collision equations determine distinct bits downward

Fix two windows with entries `s<t` as in (13), length k, and shift
`h=t-s`. Let K be the number of complete 96-blocks contained in
`[s+1,s+k]`, excluding block zero. For each fixed value

\[
e\in\{-5,-4,\ldots,5\},
\]

at most `2^(F-1-K)` bit assignments can give equal valuation words
and entry-slack difference `delta_s-delta_t=e`.

**Proof.** Equal valuation words imply

\[
S_{u+h}-S_u=S_t-S_s=U_t-U_s+e\qquad(s\le u\le s+k).
\]

For the early candidate `c=c_j^0` of any selected contained block,
both c and c+h are in the nonterminal tail. Formula (7) yields

\[
\boxed{
b_{c+h}-X_j
=U_t-U_s+e-(U_{c+h-1}-U_{c-1}).}
\tag{14}
\]

For a fixed pair and e, the right-hand side is a fixed integer; this
retains the complete moving-phase contribution. The site c+h is fixed
as well. It is either unmarked, an early or late candidate in a later
block, or the late candidate in the same block. It cannot be the same
block's early candidate because h is positive.

Accordingly, (14) either pins `X_j`, determines at most one `X_j`
from a later bit `X_l` with `l>j`, or has the form
`1-2X_j=constant`, which also pins the bit or is impossible. Select
exactly one equation for each contained left block. Their K source
variables are distinct. Choose the other `F-1-K` bits arbitrarily,
then solve the K constrained bits in descending block order. At each
step all later bits are fixed, so there is at most one solution.
This gives the stated bound. Dropping any other collision conditions,
including the actual equality of e with the entry-slack difference,
can only enlarge that count. No independence of overlapping windows
is assumed. QED.

The proof uses one constraint per distinct source bit, as well as the
forward direction of its dependency. Mere acyclicity without that
counting condition would not justify subtracting K degrees of freedom.

### Lemma 7. Uniformly many constrained blocks

For every pair in Lemma 6,

\[
\boxed{K\ge\left\lfloor\frac{k-2}{96}\right\rfloor-2
\ge\left\lfloor\frac{L+5}{152}\right\rfloor-3.}
\tag{15}
\]

**Proof.** Since s is at least A-2, at least k-2 of the positions in
`[s+1,s+k]` lie in the nonterminal tail. Any interval of u positions
in the fixed 96-grid contains at least `floor(u/96)-1` complete
blocks. Excluding fixed block zero costs at most one more. This gives
the first bound. Since

\[
\frac{k-2}{96}\ge\frac{L+5}{152}-\frac1{48},
\]

taking integer floors loses at most one, proving the second bound. QED.

### Theorem 8. Injective long windows in an exponential subfamily

For `L>=6000`, at least

\[
\boxed{2^{F-2}}
\tag{16}
\]

of the marked formal completions have **all** k-past words ending at
indices `p,...,q` pairwise distinct. They retain every conclusion of
Theorem 3 and Proposition 4.

**Proof.** Give the `F-1` free bits their uniform counting measure.
For a fixed pair of late windows, Lemma 6 and the eleven possible
values of e bound its collision proportion by `11*2^(-K)`. There
are fewer than n squared endpoint pairs. With
`Q_0=floor((L+5)/152)`, the union bound is

\[
\Pr(\text{some collision})
\le11n^2 2^{-(Q_0-3)}.
\tag{17}
\]

This is a finite combinatorial counting argument, not a probability
law for source parameters. For `L>=6000`, `Q_0>=39` and
`n<323(Q_0+1)`. At `Q_0=39`,

\[
11\cdot323^2\cdot40^2=1836190400<2^{35}.
\]

The denominator of the upper bound at that value is `2^36`, so the
bound is below one half. Increasing Q_0 multiplies the bounding
expression by
`((Q_0+2)/(Q_0+1))^2/2<1`. Thus (17) is below one half
throughout the claimed range. More than half the `2^(F-1)` assignments
are collision-free, which implies (16). Lemma 5 handles all earlier
windows, and the remaining conclusions hold for every assignment.
QED.

The theorem concerns distinct symbolic windows of formal completions.
It does not locate integer endpoints in the corresponding CRT cells
or prove that the actual ordinary source parameter realizes any word
in this family. The required prescribed-source upper bound remains
open. A successful proof must add an arithmetic restriction beyond the
specific combinatorial tests verified here.

## 7. Fresh verification

The neighboring verifier supplies exact finite controls for candidate
existence and indexing, positive valuations and barriers, both original
real band edges, affine endpoint identities, renewal bookkeeping,
carry, the191-visit boundary, exact long-window encodings, grid losses,
and the descending-variable counting argument. The sampled L values
are formal phase controls, not nonbase prescribed-source trajectories.
The receipt records the actual fresh counts and source bindings.
The complete uniform proofs are the ordinary arguments above.
