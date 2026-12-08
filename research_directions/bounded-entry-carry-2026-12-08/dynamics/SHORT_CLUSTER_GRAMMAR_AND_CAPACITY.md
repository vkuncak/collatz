# Short renewal clusters and the scale of a full-strip capacity bound

Date: 8 December 2026. Recovered parent milestone:
29954f07112df5041d64955940ec773968b32b8e.
This is a fresh recovery of ordinary arguments
preserved in the conversation before the workspace outage. The
unpublished pre-outage dynamics file was never successfully written.
No former file, checker receipt, or finite assertion count is claimed
to have been restored.

## Result and limitation

After the first completed guarded renewal block of at most four visits,
a consecutive cluster of such blocks has entry slack at most six and
internal slack at most eight. Its subsequent complete words lie in an
explicit vocabulary of **297** words. This is an exact envelope when
entry slack and mechanical phase are free; it is an upper vocabulary
for the prescribed source, with no claim that every word is realized
there.

The finite vocabulary does not supply a bound on long concatenations.
A specified source-blind two-sided CRT capacity calculation also needs
windows on the scale of L to reach the sufficient m/29 target. This is
a lower bound on the **capacity expression used as an upper bound**,
not a lower bound on actual orbit occupancy. Source-specific locations,
residue inconsistency, or smaller sets can improve that calculation.

## 1. Retained source and renewal convention

Retain the prescribed source and original target
\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]
the actual prefix P of length p=16 and total S_p=51, and
\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d.
\]
The shortcut clock starts at 2z; the odd state y_i is at time 1+S_i.
No coefficient or incoming carry is reset. Put
\[
\kappa=\log_2 3,\quad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\delta_i=U_i-S_i,\quad w_i=U_i-U_{i-1}\in\{1,2\}.
\]
Actual guards through the declared horizon give nonnegative slack,
using the inherited guard/barrier equivalence only in its proved range.

At anchor a, the static-barrier block has next boundary
\[
b=\min\bigl(\min\{i>a:S_i>U_a\},q+1\bigr).
\]
Its visits are a,...,b-1. Write t=b-a for its number of visits and
ell=t-1 for its internal transition count. It is *complete* if
S_b>U_a. A complete crossing at b=q+1 need not be guarded: guards
through q alone do not imply S_b<=U_b.

A *guarded short cluster* means consecutive complete blocks with
1<=t<=4 whose boundaries, including the terminal boundary of every
block under discussion, are guarded. The vocabulary theorem applies
after the first block of such a cluster. The first anchor can have
arbitrarily high slack and is not assigned the bounded-entry vocabulary.

Inputs are the published original-scale renewal definitions and the
recovered two-sided CRT modulus/capacity theorem:

- [ORIGINAL_SCALE_RENEWAL_BUDGETS.md](../../post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md).
- [SOURCE_WINDOWS_AND_RENEWAL_CAPACITY.md](../../changing-slack-renewals-2026-12-08/arithmetic/SOURCE_WINDOWS_AND_RENEWAL_CAPACITY.md).

No new deep external result is used.

## 2. The next anchor is bounded independently of the previous one

### Lemma 1. A completed short block resets the entry-depth bound

For a complete guarded block of t visits, let
Omega=S_b-U_a>=1. Then
\[
\delta_b=(U_b-U_a)-\Omega\le\lceil t\kappa\rceil-1.
\tag{1}
\]
For t=1,2,3,4 the resulting upper bounds are respectively
\[
1,\quad3,\quad4,\quad6.
\tag{2}
\]

**Proof.** The identity follows by adding and subtracting U_a.
A mechanical barrier rises by at most ceil(t*kappa) in t steps,
and completeness gives positive integer overshoot Omega>=1.
The exact ceilings are 2,4,5,7, from the integer comparisons for
3,9,27,81 with neighboring powers of two. QED.

Consequently every anchor after the first short block in a guarded
short cluster has slack x in {0,...,6}.

### Lemma 2. Internal slack and complete-word totals

Consider a subsequent block with entry slack 0<=x<=6 and t<=4.
Its internal valuation total is at most six. Every internal visit has
slack at most eight. Its full word has total at most
\[
6+\lceil t\kappa\rceil=
\begin{cases}
8,&t=1,\\10,&t=2,\\11,&t=3,\\13,&t=4.
\end{cases}
\tag{3}
\]
The crossing valuation is at most ten.

**Proof.** Before the crossing, S_(a+h)<=U_a, so the internal total
S_(b-1)-S_a is at most x<=6. For 0<=h<=t-1<=3, positivity gives
S_(a+h)-S_a>=h; hence
\[
\delta_{a+h}\le x+\lceil h\kappa\rceil-h\le8.
\tag{4}
\]
The final guarded boundary gives
S_b-S_a<=x+U_b-U_a<=6+ceil(t*kappa), proving (3).
At the final transition the terminal internal slack is at most eight
and the barrier rises by at most two, so its valuation is at most ten.
QED.

The final guarded-boundary premise in (3) is essential. With only the
visits through b-1 guarded, the crossing valuation can be arbitrarily
large. This remains true when a complete final block happens to end at
the exposed cut q+1. The internal estimates remain valid there; the
full-word and crossing bounds do not automatically extend to that step.

## 3. An exact free-phase envelope of 297 words

For t in {1,2,3,4}, let a positive word be
(v_1,...,v_t), let
\[
s=v_1+\cdots+v_{t-1},\qquad H_t=\lceil t\kappa\rceil,
\]
and use s=0 for t=1.

### Theorem 3. Exact bounded-entry word envelope

A positive word can be a complete guarded static-barrier block for
some entry x in {0,...,6} and some real mechanical intercept if and
only if
\[
\boxed{s\le6,\qquad 1\le v_t\le6+H_t-s.}
\tag{5}
\]
The numbers of words at lengths 1,2,3,4 are respectively
\[
8,\quad39,\quad95,\quad155,
\]
for a total of 297.

**Proof.** Necessity follows from the internal no-crossing condition
s<=x<=6 and the final guarded total
s+v_t<=x+H_t<=6+H_t.

Conversely assume (5), put V=s+v_t, and choose
x=min(6,V-1). Positivity gives s<=x, and V>x. Thus every proper
prefix total is at most x, whereas the last total crosses the static
barrier. Moreover V-x<=H_t: it is one if x=V-1, and otherwise
it is at most H_t by (5). Choose a mechanical intercept whose
t-step rise is H_t, which exists since t*kappa is nonintegral.
Then the final slack x+H_t-V is nonnegative. Every internal guard
also holds, since its total is at most x and the barrier only rises.
This realizes the word in the stated free-phase formal envelope.

For t>=2 and fixed internal total s, the first t-1 positive
valuations have binomial(s-1,t-2) compositions. Therefore the count is
\[
\sum_{s=t-1}^{6}\binom{s-1}{t-2}(6+H_t-s).
\tag{6}
\]
For t=1 there are H_1+6=8 possibilities. Substitution in (6)
gives 39,95,155. QED.

The intercept in this proof is free. The prescribed phase at an actual
source anchor is fixed by L and that anchor's index, and the incoming
state must satisfy the full actual source congruence. No source
realization of all 297 words is claimed. Nor does a finite local
vocabulary imply polynomially many long concatenations or a small
selected past-word dictionary.

## 4. A limited obstruction to short two-sided capacity windows

A two-sided word cell has a fixed past word of length k, a fixed
future word of length h and total valuation v, and odd center Y.
The recovered source-window theorem places its possible integer centers
in one CRT class modulo
\[
M=3^k2^{v+1}.
\tag{7}
\]
Here the future terminal-oddness bit is retained. An open interval of
width V contributes the uniform ceiling capacity ceil(V/M).

Suppose both the starting and ending states of that future word lie
in the bounded part of the guarded short cluster. Their slacks are in
{0,...,8}; in particular
\[
v=S_{c+h}-S_c
 =U_{c+h}-U_c+\delta_c-\delta_{c+h}
 \le\lceil h\kappa\rceil+8.
\tag{8}
\]
It is enough that the endpoints have these bounds; the following
modulus estimate does not independently require an arbitrary word to
be realizable inside the cluster.

### Proposition 4. Capacity requires windows on the height scale

For a cell satisfying (8),
\[
\boxed{M<1024\cdot3^{k+h}.}
\tag{9}
\]
Consider a nonempty collection of such cells, each assigned a full
strip of width at least 2^L, with k+h<=s for every cell. Its sum
of uniform ceiling capacities satisfies
\[
\boxed{\sum_{\rm cells}\left\lceil\frac{V_{\rm cell}}
 {M_{\rm cell}}\right\rceil
 >\frac{2^L}{1024\cdot3^s}.}
\tag{10}
\]
For this expression to be at most m/29, it is necessary that
\[
\boxed{3^s>\frac{29\cdot2^L}{1024m},}
\qquad
s>\frac L\kappa-\log_3\!\left(\frac{1024m}{29}\right).
\tag{11}
\]
In particular, using at most one short past block and one short future
block, so s<=8, cannot achieve this target when L>=163 and m<3L.

**Proof.** For h>=1,
2^(ceil(h*kappa))<2*3^h. Combine this with (8) and (7) to obtain
M<=3^k*2^(ceil(h*kappa)+9)<1024*3^(k+h).
When h=0, v=0 and M=2*3^k, so (9) still holds.

Each ceiling capacity is at least its unrounded ratio V/M. By (9),
V>=2^L, and k+h<=s, every term exceeds the right side of (10).
The collection is nonempty, so its sum does too. Comparison with
m/29 and logarithms give (11).

At L=163 the exact integer inequality
29*2^L>3072*3^8*L holds. The ratio 2^L/L strictly increases for
integer L>=2, so this inequality persists for all larger L. Since
m<3L, (10) with s<=8 is then larger than m/29. QED.

This proposition only concerns a cover that assigns each cell the
entire strip and uses the specified ceiling bound. It does **not**
prove that the actual orbit has many centers in any cell, that all
cells are source-compatible, or that a sharper location-sensitive or
source-sensitive count fails. Discarding cells by exact source
arithmetic, or using smaller verified sets or intervals, changes the
premises. Long windows are a necessary scale for this particular
full-strip calculation, not a sufficient source-count theorem.

## Verification

The fresh verifier enumerates the bounded-entry words in two independent
ways: directly from (5), and by complete-block stopping conditions at
exact rational mechanical phases and all entries 0,...,6. It checks
the counts, internal and terminal guards, next-entry bounds, and the
unguarded-crossing negative control. Separate exact arithmetic controls
check the modulus and short-window capacity inequalities.

These are formal local controls and rational comparisons. No nonbase
prescribed source or universal source-count theorem is claimed.
The accompanying receipt records the current source hashes and fresh
assertion counts; no lost receipt is reused.
