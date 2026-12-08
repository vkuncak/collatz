# The next source bound using the full declared endpoint

Date: 8 December 2026. Parent: merged [PR #39](https://github.com/vkuncak/collatz/pull/39),
published at `e4ab65c2c398290a80af00d5bc20d95e92cc721f`.

The new carry theorem uses every guarded visit up to the already declared
endpoint. It gives a different sufficient source budget, without changing
the source, the endpoint band, the horizon or the earlier exposed-cut
results. The budget remains unproved. This note shows that a violation of
the new budget has many usable shallow terminal anchors, including late
ones at which the full-precision short-vector expression is nonzero.

## 1. A separate charge interval, with the original endpoint contract

Retain the source family, original target, shortcut clock and full
cofactor from [the arithmetic note](arithmetic/ENDPOINT_PRECISION_AND_HEIGHT.md):

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
z=(3^{L+2}+13)/128,\quad N=2^L-1,\quad C_0=13,
\]
\[
C_{i+1}=3C_i+2^{S_i+7},\quad
y_i=\frac{3^{L+i+2}+C_i}{2^{S_i+7}},\quad
e_i=\frac{2^L C_i}{3^{L+i+2}},\quad
M_i=C_i-2^{S_i+7}.
\]

The clock starts at \(2z\), and \(y_i\) has shortcut time \(1+S_i\).
The certified prefix has \(p=16\), \(S_p=51\). Keep

\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
U_i=\lfloor(L+i+2)\log_2 3\rfloor-L-7,\quad
\delta_i=U_i-S_i,\quad P_i=S_i+8.
\]

The old cut \(q=p+\lfloor3m/4\rfloor\), its original weights and its
\(2100m\) target remain unchanged in their frozen statements. The new
cut is separately named \(Q=n-1\). Partition visits \(p,\ldots,Q\)
by the same original static-barrier stopping rule, with the last block
truncated at \(Q+1=n\). Let \(\mathcal W^\star\) be the sum of **all**
six original terminal charges on this new interval, and let
\(\mathcal B^\star\) count those charged blocks. There is no entry cutoff
in these two quantities. Their six weights remain

\[
(w_0,\ldots,w_5)=(100304,79648,58048,44592,20652,12821).
\]

Extending the interval can change the old last block's terminal,
length and charge. Thus neither new quantity is defined by simply
adding a tail to its old-\(q\) counterpart.

The actual trajectory must satisfy the full retained survivor case:
the original-target guards through the declared endpoint, critical
total \(S_n=U_n\), and the unchanged \(k=9\) central band, with the odd
endpoint not divisible by three. A guard only through \(q\) does not
assert this case. The inherited guard/barrier equivalence supplies
\(S_i\le U_i\) through \(n\) for a survivor; if a required barrier fails,
the original-target descent has already occurred.

The [full-exposure proof](dynamics/FULL_EXPOSURE_BUDGET.md) gives the
following sufficient conditions for excluding that retained case:

\[
\boxed{\mathcal W^\star\le21000m\quad(m\ge5704),}
\qquad
\boxed{5\mathcal B^\star\le m\quad(m\ge1598).}       \tag{1}
\]

All nonbase prescribed parameters exceed these size thresholds; the
base retains its separately established actual descent. The source
inequalities in (1) have **not** been proved. These are conditional
contradiction criteria on the longer interval, not a bound inferred
from the earlier ledger or from a computation at the base.

## 2. Heavy full-interval weight supplies shallow terminal anchors

Every charged block has a distinct terminal \(a\in[p,n-1]\) with
\(0\le\delta_a\le5\). This remains true for the last truncated block.
Use the terminal as an arithmetic anchor; its block's incoming slack
need not be small.

### Lemma 1. Fifteen guarded steps contain a valuation one

If a charged terminal satisfies \(a\le n-15\), then its next fifteen
actual positive valuations contain a one.

**Proof.** The exact integer comparison \(3^{15}<2^{24}\) implies

\[
U_{a+15}-U_a\le24.
\]

The guards at \(a+15\) and the terminal slack give

\[
S_{a+15}-S_a
\le U_{a+15}-U_a+\delta_a\le29.
\]

Fifteen positive integers all at least two would sum to at least thirty.
Thus at least one is one. The last index used is at most \(n\);
no guard at \(n+1\) is required. QED.

### Proposition 2. Counts of usable and late usable anchors

If \(\mathcal W^\star>21000m\), then there are at least

\[
\boxed{\max\!\left(0,
 \left\lfloor\frac{21000m}{100304}\right\rfloor+1-14\right)}
                                                               \tag{2}
\]

distinct charged terminals satisfying \(a\le n-15\). At least

\[
\boxed{\left\lfloor\frac{21000m}{100304}\right\rfloor
                 +3-\left\lceil\frac L3\right\rceil>0}          \tag{3}
\]

of them satisfy the additional lower bound \(a\ge\lceil L/3\rceil\).

**Proof.** Each weight is at most 100304, so a strict weight violation
requires at least \(\lfloor21000m/100304\rfloor+1\) charged blocks.
Their terminal indices are distinct. Only fourteen permitted terminals,
\(n-14,\ldots,n-1\), lie after \(n-15\), proving (2).

Because \(L\ge163\), \(\lceil L/3\rceil>p=16\). At most
\(\lceil L/3\rceil-p\) terminal indices lie before \(\lceil L/3\rceil\).
Removing these and the fourteen final indices gives (3). To verify
its positivity uniformly, use \(m\ge2L-16\) and
\(\lceil L/3\rceil\le(L+2)/3\). Then

\[
\frac{21000m}{100304}
 -\left(\left\lceil\frac L3\right\rceil-2\right)
\ge\frac{25696L-606784}{300912}>0
\]

for \(L\ge163\). Therefore the strict required block count exceeds
the entire possible excluded count. This counts the true last
truncated block once and assumes no later crossing. QED.

## 3. The enlarged precision and the exact sufficient height target

At any anchor from Lemma 1, choose a valuation-one witness at
\(a+l+1\), \(0\le l<15\). Put \(E_a=3^{L+a+2}\). The new arithmetic
note extends the previous lattice theorem to every precision

\[
P_{a+l}\le B\le P_n=U_n+8.
\]

The four weighted rows at \(a,a+l,a+l+1,n\) give exactly the integer
congruence lattice

\[
\{(u,v)\in\mathbb Z^2:v+E_a u\equiv0\pmod{2^B}\}.                \tag{4}
\]

Every primitive odd pair in (4) can also be obtained after odd-gcd
reduction from a combination of just \(a+l,a+l+1,n\).
Neither statement bounds coefficients or produces a small pair.

With
\[
\mathcal K=1672036692832000,\qquad
h_B=\left\lfloor\frac{B}{\mathcal K(r+2)}\right\rfloor,
\]
the arithmetic theorem still requires \(B<\mathcal K H(r+2)\)
for every odd reduced pair of bit height \(H\), even in the exact-zero
case. Thus a sufficient **unproved** implication is:

> Any actual retained full-endpoint survivor with
> \(\mathcal W^\star>21000m\) has a terminal anchor from (2), and a
> precision in the displayed range with \(h_B\ge2\), at which there
> are coprime odd \(u,v\) satisfying
> \[
> |u|<2^{h_B},\quad |v|<2^{h_B},\quad
> v+E_a u\equiv0\pmod{2^B}.                                  \tag{5}
> \]

If this implication were established, (5) would contradict the
arithmetic theorem, excluding a weight violation. The resulting
source budget would then contradict the full-endpoint case by (1).
This is a precise sufficient construction task, not a proof that such
a pair exists. The anchor and precision are existential choices;
the largest available precision is not automatically optimal.

The many anchors in (2) and (3) carry dependent powers of the same
source. Their number does not license multiplication of independent
probabilities or replacement by free odd residues.

## 4. Full-precision generic vectors can be kept nonzero

### Lemma 3. Late-anchor nonvanishing

At any anchor from (3), for every integer \(2\le B\le P_n\), the
ordinary residue-pigeonhole construction supplies integers \(u,v\)
such that

\[
1\le u\le2^{\lfloor B/2\rfloor},\quad
0<|v|<2^{\lceil B/2\rceil},\quad
v+E_a u\equiv0\pmod{2^B},\quad uE_a+v\ne0.                    \tag{6}
\]

**Proof.** Apply the inherited pigeonhole construction in
[the odd-pair geometry](../precision-constrained-lattice-2026-12-08/geometry/ODD_COEFFICIENT_SELECTION.md)
to the odd residue \(E_a\bmod2^B\). For nonvanishing use
\(P_n<4L\), so \(\lceil B/2\rceil\le2L\). The late anchor gives
\(L+a+2>4L/3\), and \(\log_2 3>3/2\); hence

\[
|v|<2^{2L}<3^{L+a+2}=E_a.
\]

Since \(u\ge1\), \(uE_a+v>0\). QED.

If \(u\) is even, the inherited normalization divides a common power
of two and loses precisely the corresponding number of precision
bits. Nonvanishing survives division. The resulting odd pair still
has the generic height scale from the preceding checkpoint, not the
tiny height \(h_B\) in (5). The direct arithmetic certificate can be
applied with its explicit precision cap; using a coefficient
representation at a lowered precision additionally requires that
precision to remain in the witness's range.

This proves that the new terminal precision does not force us to
assume nonvanishing or to use unrelated ordinary starts. It does not
make the generic vector a contradiction certificate.

## 5. The next positive research task

The main new target is the uniform source bound in (1), or a direct
construction implying it. A proof of the count \(5\mathcal B^\star\le m\)
would suffice, but a weighted proof can allow substantially more blocks
at the smaller terminal prices. The full word, original cofactor 13,
actual source inverse, exact last truncation and actual terminal band
must all refer to the same trajectory.

The alternative endpoint ratios and accurately recentered single rows
have proved large reduced heights. The endpoint label enters the
terminal-row lattice through an integer lift. These diagnoses narrow
the useful arithmetic task: a new implication must use the ordered
word or prescribed parameter, rather than interval width alone.
Coupling long backward words with the source inverse, or proving a
direct occupation estimate for charged terminals, remains open.

The full-exposure ledger does not handle other endpoint bands, other
totals, the remaining source classes, or universal coverage by itself.
Even a successful proof of (1) would complete this retained endpoint
case, not the Collatz conjecture.

