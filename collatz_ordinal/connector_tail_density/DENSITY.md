# Exact densities of named direct post-connector tails

## 1. The broad named subset

Let P_a=1^a0, T_q=(10)^q, and A=P_5T_1 0=111110100.
The main counted family is

\[
\left(\prod_{i=1}^{m}P_{a_i}\right)A T_q,
\qquad a_i\ge2,\quad q\ge1,
\]

subject to contracting full slope and the exact original-target affine
cutoff. The independent arithmetic proof gives frozen minimum tier m+1.
For m>=3 every class member lies outside the entire cycle-11 public
selector and is certified by the new direct-tail grammar.

The bridge A and all earlier phases expand. Its connector endpoint
therefore exceeds the original input, and the following tail starts
at a nonterminal odd value congruent to 1 modulo 4. The connector has
length one, so its original-input bit-length cap is automatic.
The first tail bit supplies the full connector's odd endpoint guard.

This is a named subset of the new gain. No natural density for the
full new selector or its whole gain is asserted. The variable-length
bridge theorem concerns classes already admitted by cycle 11 and is
not counted as a new cycle-12 gain here.

### Composition count and canonical tail

Write S=sum a_i. For m>=1, S>=2m, the number of preliminary lists is

\[
N(S,m)=\binom{S-m-1}{m-1}.
\]

The empty list is the separate case N(0,0)=1; all other m=0 counts
vanish. The prefix has length S+m+9 and S+6 odd steps. Define

\[
q_0(S,m)=\min\{q\ge1:
3^{S+6+q}<2^{S+m+9+2q}\}.
\]

The independent upper bound q_0<=2S+2 follows because that tail has
multiplier

\[
\frac{6561}{8192}\,2^{-m}(27/32)^S<1.
\]

At a fixed preliminary list, increasing q extends its parity word.
The cylinders are nested; smaller q cannot descend. The admitted
exact-cutoff sets need not be literally nested, but their union differs
from the canonical cylinder only in finitely many inputs below its
canonical cutoff.

Distinct lists have prefix-incomparable words. At the first different
odd-run length their parity tests disagree. If one list ends before
the other, the shorter list begins A, which has a five-odd run followed
by a one-odd run and a double zero. An unfinished list either differs
from its first run or must follow a preliminary P_5 by a run of at
least two, again giving different parity tests. Thus the canonical
cylinders for distinct lists are disjoint.

For an omitted group S>L, its preliminary phase list has length S+m>L,
so its first L bits avoid 00. With p=floor(L/2), the union of all
such prefix cylinders has density at most (3/4)^p: every disjoint bit
pair has at most three options. This tends to zero. There are only
finitely many groups with S<=L and only finitely many cutoff exceptions
in each. The prefix bound controls all remaining groups and exceptions,
proving that the actual named accepted set has natural density

\[
D_{m_0}=
\sum_{S\ge0}\sum_{m=m_0}^{\lfloor S/2\rfloor}
N(S,m)\,2^{-S-m-9-2q_0(S,m)}.
\]

Zero counts are omitted. This handles the infinite union of finite
cutoff exceptions instead of merely adding formal word weights.

### Rigorous infinite-tail bounds

The integer comparison 3^12>2^19 and contraction imply

\[
5q>7S-12m+6\ge S+6.
\]

For omitted S>L, every tail therefore has at least

\[
Q_L=\max(1,\lfloor(L+7)/5\rfloor+1)
\]

pairs. The phase generating function is

\[
P(z)=\sum_{a\ge2}2^{-a-1}z^a
=\frac{z^2}{8(1-z/2)},\qquad P(4/3)=2/3.
\]

Including the fixed length-nine bridge gives prefix moment

\[
J_{m_0}=\frac1{512}\sum_{m\ge m_0}(2/3)^m
=\frac3{512}(2/3)^{m_0}.
\]

In particular J_3=1/576. Positivity of coefficients yields

\[
0\le D_{m_0}-D_{m_0}^{S\le L}
\le J_{m_0}(3/4)^{L+1}4^{-Q_L}.
\]

The finite sum uses common denominator 2^(6L+13), justified by
q_0<=2S+2 and m<=S/2. Every interval endpoint is rational.

For the strict new subset m>=3, the exact computation through S=256 gives

\[
D_3=
9.27940813569053382473075217894136205\ldots\times10^{-8}.
\]

The interval's exact width is approximately 1.66e-67. This is a rigorous
subset density and hence a lower bound for the lower natural density
of the whole new public gain. It is not a trajectory sample.

## 2. The P_2-only subfamily

The remaining sections isolate the simpler P_2-only family for a
sharper one-parameter tail estimate and a closed-form subunion.
Its densities are contained in the broad D_3 above and must not be
added to it. Here k=m and S=2k:

\[
P_2^k A T_q,\qquad k\ge0,\quad q\ge1.
\]

### Canonical tail and finite bound

The prefix P_2^k A has 3k+9 bits and 2k+6 odd bits. Define

\[
q_0(k)=\min\{q\ge1:
3^{2k+6+q}<2^{3k+9+2q}\}.
\]

This finite search has the independent upper bound q_0(k)<=k+2:
at q=k+2 the full multiplier is

\[
\frac{6561}{8192}\left(\frac{27}{32}\right)^k<1.
\]

The multiplier strictly decreases as q increases. It strictly
increases by 9/8 when k increases at fixed q, so q_0 is nondecreasing.
The canonical cylinder depth is

\[
L_k=3k+9+2q_0(k)\le5k+13.
\]

The implementation finds q_0 by bounded exact integer comparisons.
No orbit, logarithmic approximation, or successful hierarchy search
enters this calculation.

## 3. Nested tails, distinct groups, and cutoff exceptions

For fixed k, increasing q extends the same chronological parity word.
Thus its residue cylinder is nested in the q_0 cylinder. A smaller q
has noncontracting slope and positive offset and cannot descend.

The admitted exact-cutoff classes need not be literally nested:
a longer tail may descend at a small input below the canonical tail's
cutoff. All such additional points lie in the finite portion below
that fixed canonical cutoff. Conversely every sufficiently large
member of the canonical cylinder is admitted at q_0. Consequently
the complete fixed-k accepted union differs from its canonical
cylinder by a finite set.

Distinct k give prefix-incomparable words. At the end of the common
P_2 prefix, one word starts A with five odd bits; the other continues
with P_2 and hence takes an even step after two odd bits. Their parity
cylinders are disjoint.

To justify the infinite union, let K be a cutoff on k. Every group
with k>K begins with P_2^(K+1). Their entire union is contained in
one cylinder of density

\[
2^{-3(K+1)}.
\]

This bound tends to zero. The k<=K groups form a finite union with
only finitely many cutoff exceptions; all remaining groups and their
exceptions lie in the small common-prefix cylinder. It follows that
the actual accepted named union has natural density

\[
D_{k_0}=\sum_{k\ge k_0}2^{-L_k}.
\]

This establishes density existence and handles all infinitely many
cutoff exceptions. It does not merely sum formal word weights.

## 4. Exact infinite-tail bound

For k>K, monotonicity gives q_0(k)>=q_0(K+1). Summing the remaining
powers of 2^-3 gives

\[
0\le D_{k_0}-\sum_{k=k_0}^{K}2^{-L_k}
\le \frac87\,2^{-L_{K+1}}\qquad(K\ge k_0).
\]

All finite sums use the common denominator 2^(5K+13); all interval
endpoints are exact rational numbers. Displayed decimals are rounded
outwards. This bound is sharper than the common-prefix bound above,
which supplies the separate density-existence argument.

The new-public subset has k_0=3. At k=3, q_0=3 and L_3=24.
Its first canonical class is

\[
n\equiv7{,}571{,}451\pmod{2^{24}},\qquad n\ge17.
\]

The residue already exceeds the cutoff, so every positive member of
this cylinder is included. Its 24-step endpoint map is

\[
\frac{3^{15}n+40{,}690{,}711}{2^{24}},
\]

which takes the least member to 6,475,573. Its class alone contributes
2^-24 to D_3.

The exact computation through K=256 gives

\[
D^{P_2}_3=
6.73181977403992528990251699277243034\ldots\times10^{-8}.
\]

The stored exact rational interval has width below 10^-280. Such
precision applies to this proved subset, not to an empirical estimate
or the full selector's accepted set.

## 5. A closed-form subunion

Taking q=k+2 produces a simpler disjoint subunion with depths 5k+13.
For k>=3 its exact density is

\[
\sum_{k\ge3}2^{-5k-13}
=\frac1{31\cdot2^{23}}.
\]

This subunion is contained in the broader accepted named set.
Its density must not be added to either the P_2-only or broad D_3. Additional variable-connector
classes from the arithmetic component are also not part of this
new-public density calculation.

## 6. Verification and scope

Nine test groups independently compare tail cutoffs with flat affine
words, count literal small phase compositions, check distinct-group
cylinder incompatibility and same-group nesting, verify the geometric
subunion, compare exact sums with finite enumerations, bound omitted
terms, and check exact interval refinement and invalid inputs.

The experiment records exact bounds for both broad and P_2-only families
at cutoffs 16,64,256 and the first thirteen P_2 canonical new classes. Reproduce with:

~~~sh
python3 -m unittest -v collatz_ordinal.connector_tail_density.test_density
python3 -m collatz_ordinal.connector_tail_density.experiments
~~~

The parameter-wide claims rely on the proofs above and on the separate
[original-target and frozen-tier proof](../connector_tail_arithmetic/RESULTS.md).
The [generic parser](../connector_tails/REPORT.md) has its own complete
bound and full endpoint/terminal guards. These density proofs are not
claimed to have been checked by the Lean kernel.
