# A correction list for all deadlines

[Guide](../guide/recovery_rows.md) ·
[Chapter 24](../lean/book/Chapter24.html) ·
[Uniform source bound](rival_ranges.md) ·
[The old strip](corner_records.md)

Use the shortcut map $T$. Let $a_n(y)$ be the least
nonnegative start reaching $y$ in at most $n$ steps.
The empty path is allowed. Write $P_n(y)$ for the largest
multiplier by the deadline times $2^n$. Define
$$
 D_n(y)=\left\lfloor\frac{2^ny}{P_n(y)}\right\rfloor .
$$
The inverse test predicts $y$ in the first $N$ rows by
time $n$ just when $D_n(y)<N$. The actual condition is
$a_n(y)<N$. Every maximizing start $v$ satisfies
$a_n(y)\le v\le D_n(y)$. The day of first arrival from
the whole table can be earlier than the visit from the
least start.

## Uniform approximation of the least start

**Theorem (Lean).** For each positive integer $q$ there
is $L$ such that for **all** $y,n$ with $a_n(y)\ge L$,
$$
       0\le q(D_n(y)-a_n(y))\le a_n(y).
$$
Moreover for all sufficiently large $N$, simultaneously
for every deadline $n$, every start $x<N$ reaching a missed
height by $n$ satisfies $q(N-x)\le N$.

**Proof.** Set $A=3\cdot32^m$ and $B=3712\cdot29^m$.
For $2X\ge A$ choose the [first arrival](rival_ranges.md#the-first-arrival-gives-a-uniform-bound)
from $[0,X]$ at $y$ by time $n$, whenever one exists.
It has distinct inputs at least $32^m$. The
[sum of the corrections](../lean/Collatz/ArcBudget.lean)
on this path of length $i$ from $z$ satisfies
$$
  A(2^i y-3^{h_i(z)}z)\le B\,2^iy .
$$
The best multiplier by time $n$ is at least that of
this path. Consequently
$$
    (A-B)D_n(y)\le A X .
$$
Choose $(q+1)B<A$ and use $X=a_n(y)$ for the first assertion.

For a miss with $N>A$ take $X=\max(x,\lfloor N/2\rfloor)$.
Then $2X\ge A$ and $D_n(y)\ge N$. Thus
$AX\ge (A-B)N> AN/2$, so $X=x$. In particular
$$
                   A(N-x)\le BN .
$$
This proves the second assertion. See
[RelativeCost](../lean/Collatz/RelativeCost.lean),
`LeastBy.sandwich`, `relative_approx`, `missed_row` and
`uniform_strip`. At short times the earlier
$\lfloor n/3\rfloor$ bound may give a much smaller list.
The present one applies even if no deadline has been chosen.

## A sparse correction in a binary table

**Theorem (Lean).** For every $k\ge1$ there is one
computable list $C_k$ of $k$-bit starts with
$$
   |C_k|^{800}\le 2^{741k+9158}.
$$
For **every** $n,y$, the target $y$ is seen from
$[0,2^k)$ by time $n$ if and only if
$$
 D_n(y)<2^k\quad\text{or}\quad
 \exists x\in C_k,\ \exists i\le n,\ T^i(x)=y .
$$
This gives all first dates and the maximum **through**
each deadline on the $k$-bit band. For a maximum **at**
time $n$ the height might have been seen before.

**Construction.** Use
$$
 r=\lfloor\max(0,k-2)/40\rfloor,\qquad
 d=\min(k-1,k+11-r).
$$
Generate all residues $0\le u<2^d$ whose nonempty prefixes
through length $d$ have multiplier above one. When $d=0$
use the residue zero. Set
$$
            C_k=\{2^k-2^d+u:\ u\text{ passes}\}.
$$
For $d>0$ use the [previously proved binary tree](../lean/Collatz/RecordTree.lean)
with both parameters $d$. Its node test prunes failed prefixes.
See also [the earlier list for late records](fall_clock.md#a-list-for-all-later-records).

**Proof.** Consider the first visit to any missed height at
its actual time $i$. The profile still misses it then since
predictions persist. We have $i>k$, since up to time $k$ the
cutoff is an integer number of binary periods and the test
is exact. The start is in the upper half, since at step one it
has to leave the table.

If $r\le12$, $d=k-1$ and the upper half suffices. Otherwise
take $m=8r$. Then $A<2^k$ and $2^r B<2^{11}A$ by
$2\cdot29^8<32^8$. Therefore $2B<A$ and the miss bound
forces $2^k-x\le2^{k+11-r}$. In either case $x$ lies in
the last $2^d$ rows. Every step from one through $d$
has value at least $2^k$, or we could have started there.
The [prefix lemma](../lean/Collatz/BandFilter.lean)
forces growth of each prefix multiplier. The low $d$ bits
determine these tests, so $x\in C_k$. Conversely predictions
and visits from $C_k$ are sound.

The tree gives $|C_k|^{20}\le2^{19d}$. Since
$40d\le39k+482$ we get the stated bound. Equivalently
$|C_k|=O(N^{741/800})$ for $N=2^k$. This counts the forward
rows needed **in addition to** the inverse profile. It does
not improve the running time guarantee of the forward-only
search for records. The result covers all heights and arbitrarily
late visits. See [RecoveryRows](../lean/Collatz/RecoveryRows.lean),
`unpredicted_first`, `recovery_power`, `recovered_iff`,
`recovery_date` and `recovery_maximum`.

## Why the last four rows do not suffice

For five bits the list is $23,27,31$. At time 9 the last
row supplies the missed 137. It also supplies 350 at time 14,
a missed strict running record (`missing_record`).
The [direct checks](../research_directions/rival-ranges-2026-12-14/miss.txt)
through 13 bits found misses only from the very last row.

**Theorem (Lean).** For $N=2^{46}$ the height
$y=659595565270016$ has exactly one visit in the table
by time 57. It is from $N-5$ at time 57. The inverse estimate
is $D_{57}(y)=N$, so even adding every visit from the last
four rows still misses it. We make no record claim for $y$.

**Proof.** The given path has 38 rises. For a matching upper
bound on $P_{57}(y)$, test $P_j(z)\le b$ by the inverse
recursion. Cut off a subtree as soon as $3^j\le b$. Otherwise
require $2^j\le b$, check the even predecessor against $b$,
and check the odd one when present against $\lfloor b/3\rfloor$.
This proves $P_{57}(y)=3^{38}$ and
$2^{11}y=3^{38}+679$. Thus the proposed estimate follows.
The old strip confines every visit to the last 19 rows,
which can be checked directly. See [ProfileCheck](../lean/Collatz/ProfileCheck.lean),
`profileLe_iff`, `profile46`, `only46` and `least46`.
The independent [Python check](../research_directions/rival-ranges-2026-12-14/miss.py)
uses 38045 recursive calls.

## Comparison and later answer

The profile and winning-word tests are discussed in
[the comparison with the literature](multiplier_order.md#relation-to-earlier-work).
For the prefix growth test compare [Terras](https://doi.org/10.4064/aa-30-3-241-252)
and [the earlier discussion](fall_clock.md#a-list-for-all-later-records).
We combine them with a uniform correction along a first
arrival to locate and then repair misses at all horizons.
We claim no priority for the ingredients.

**Later answer [NoLean].** There is no absolute bound
on $D_n(y)-a_n(y)$ independent of $n$ and $y$. The
[written existence proof](bounded_winners.md) gives
at least linear growth of the worst error. This is
compatible with relative accuracy. [Chapter 34](escape_windows.md)
uses the relative estimate to place two permanent
winners near one another without assuming that their
starting rows coincide.
