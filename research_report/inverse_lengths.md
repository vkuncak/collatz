# The set of exact inverse costs

[Guide](../guide/inverse_lengths.md) · [Chapter 18](../lean/book/Chapter18.html) ·
[Gap theorem](../lean/Collatz/ArrivalGaps.lean) ·
[Odd clock](../lean/Collatz/SyracuseCost.lean)

## Two missing times or none

Fix $h\ge2$ and a positive target $y$ with $3\nmid y$.
Let $\mathcal A_h(y)$ be the set of lengths of shortcut
paths from a positive odd source to $y$ with exactly $h$
odd inputs. Each occurrence of the target counts, including
a return. The source is free to depend on the length.
Write $m=\min\mathcal A_h(y)$.

**Theorem.** Every integer $t\ge m$ belongs to
$\mathcal A_h(y)$ with the following complete list of gaps.

| Condition | Minimum | Missing lengths after the minimum |
| --- | ---: | --- |
| $3^h\mid y+1$ | $h$ | $m+1,m+3$ |
| $3^h\mid 2y+1$ | $h+1$ | $m+1,m+3$ |
| Otherwise | $m$ | None |

In all cases $h\le m\le4h$. If $3\mid y$, no positive
rise count works. At $h=1$, the times are the positive
evens for $y\equiv1\bmod3$ and the positive odds for
$y\equiv2\bmod3$. See `InverseTime.odd_times`,
`InverseTime.odd_spectrum` and `InverseTime.one_rise`.

## From a deadline to an exact length

Unrestricted initial parity makes hitting $y$ at time
$t$ equivalent to an odd source hitting it by that time,
with the same positive number of rises. Prepend enough
falls, or erase all leading falls.
See [InverseLengths](../lean/Collatz/InverseLengths.lean).

Put $d=t-h$. By the [digit classification](six_exceptions.md)
an attainable height lacks an odd witness **with this rise
count** only for $d=1,2,3,4$. In each case the precise missing
residue of $y$ modulo $3^h$ is $-1$ for odd $d$ and $-1/2$
for even $d$. This uses the equivalence test for a particular
rise count, so it remains valid even if the actual target
admits a representation with some other rise count.

The first class admits an all-rise path, with
$x+1=2^h(y+1)/3^h$. The second admits $h$ rises followed by
one fall, with $x+1=2^h(2y+1)/3^h$. The classes are disjoint
and an all-rise path is possible only in the first class.
Subtract the respective minima to obtain the table.
No assumption about typical orbits or the Collatz conjecture
is needed.

## Odd-to-odd steps and divisions

For odd $x$ set $a(x)=\nu_2(3x+1)$ and
$S(x)=(3x+1)/2^{a(x)}$. Let
$A_h(x)=\sum_{i=0}^{h-1}a(S^i(x))$.
For odd $x,y$,
$$
 (T^t(x)=y,\ \mathrm{oddCount}(t,x)=h)
 \quad\Longleftrightarrow\quad
 (S^h(x)=y,\ A_h(x)=t).
$$
A jump of $S$ comprises one rise and the remaining halvings
before the next odd input. At time $A_h(x)$ we are odd with
$h$ rises already used. There cannot be two such times because
one further step adds a rise. Thus the same table answers the
inverse problem for exact total divisions at fixed Syracuse
depth. See `InverseTime.cost_iff` and `InverseTime.syracuse_spectrum`.

## Comparison to minimum costs

[Alhawarat and Schimmelpfennig, v1, equations (1)–(3) and Theorem 3.1](https://doi.org/10.5281/zenodo.24998185)
give the congruence for legal inverse words and minimize
total cost **requiring the ancestor to be prime to three**.
Their $E_h$ depends on a class modulo $3^{h+1}$. Their
$4h$ bound follows by taking the least legal inverse
exponent, one or two, and increasing it by two if its
predecessor is divisible by three. We formalize this
argument in [FirstTime](../lean/Collatz/FirstTime.lean).
The same change at the initial rise replaces $x$ by
$4x+1$ and shows $m\le E_h\le m+2$.

[Frosio Roncalli, Theorem 6.1 and Corollary 6.4](https://doi.org/10.5281/zenodo.25063798)
compares the actual cost along a trajectory with the
minimum at each fixed odd depth. The deficit cannot
decrease. At a numerical component minimum a product
of correction factors bounds the deficit. For the
different problem of comparing **across** depths see
[the multiplier order](multiplier_order.md).

Our $m$ corresponds to the unrestricted-source minimum
called $F_h$ in the [earlier rate calculation](../research_directions/inverse-competition-2026-12-13/ODD_RATE.md).
The new step here describes **every** length at that depth
for each target class. The minimum alone gives no such
description. The proof of the two gaps uses the special
residues in the first-letter comparison. It does not
apply unchanged with the extra condition on the ancestor.
Nor does filling a longer time imply a smaller ancestor,
as would be needed in an improvement argument along a
given orbit (compare their §6.5). No priority claim is made.

[Direct inverse enumeration](../research_directions/isolated-peaks-2026-12-14/arrivals.py)
checks all 240 prime-to-three representatives at depths
two through five, through time $3h+4$ in each case.
The [output](../research_directions/isolated-peaks-2026-12-14/arrivals.txt) includes every
witness for $y=17$, $h=2$ through time 12.

## Exact costs with a coprime odd source

Write $\mathcal U_h(y)$ for costs of odd ancestors prime to
three. Keep $m=\min\mathcal A_h(y)$, allowing any odd source
in this minimum. Here $3\nmid y$ and $h\ge2$.

**Theorem.** For $h\ge3$ every integer at least $m+6$ is in
$\mathcal U_h(y)$. For $h=2$ replace six by ten. Both bounds
are sharp, even relative to $E_h=\min\mathcal U_h(y)$ and
with the target restricted to odd numbers.

[ExactCosts](../lean/Collatz/ExactCosts.lean) gives the
following constructive decision procedure for all times.

1. At positive time, the test for $h$ rises depends only
   on $y\bmod 3^{h+1}$. Recurse from $y$ to $2y$ with the
   same rise count or, for $y\equiv2\bmod3$, to $(2y-1)/3$
   with one fewer rise. Division by three uses up one
   ternary digit. The extra digit determines whether the
   odd ancestor is prime to three. At time zero test the
   actual source, including its parity.
2. Find $m$ with at most $4h$ applications of the odd-source
   test. Below $m$ there is no solution. From $m$ test just
   the next six costs including $m$ (ten for $h=2$).
   All larger costs succeed.
3. To prove the last assertion at depths two and three,
   observe that $x\mapsto64x+21$ adds six steps and
   preserves $x\bmod3$. So it suffices to find six
   consecutive successes. The kernel checks $m+6$ through
   $m+11$ at all 54 eligible residues modulo 81 for $h=3$
   and $m+10$ through $m+15$ at all 18 modulo 27 for $h=2$.
4. A delay guaranteed for every path through three rises
   works at any higher depth. Replace the prefix up to
   the third rise and keep the entire suffix. The source
   can change. The time grows by the required amount
   with no change to the total rise count.

The Lean statements are `possible_iff`, `possible_period`,
`scan_correct`, `depth_two`, `depth_three`, `change_prefix`,
`every_cost`, `every_cost_two` and `cost_list`, all in
`Collatz.InverseTime`. In particular the positive-time
periodicity needed here is proved for the **exact** test.

## The last possible gap

**Theorem.** Suppose $h\ge3$ and $t\in\mathcal U_h(y)$.
Then $t+5\notin\mathcal U_h(y)$ exactly in the following cases.

| Time | Condition |
| ---: | --- |
| $h$ | $3^{h+1}\mid y+1$ |
| $h+1$ | $3^{h+1}\mid 2y+1$ |

In either case $m=t=E_h$. Thus $E_h+5$ fails at precisely
two classes out of $2\cdot3^h$. The higher power of three
matters. For example $y=2\cdot3^{h+1}-1$ realizes the first
case at every depth. At $h=2$ take $y=17$, where $m=E_2=2$
and the only odd source at time 11 is $3861$.

**Proof.** For the first class, assume an arrival after
$h+5$ steps. A final fall would leave $h$ rises and four
falls reaching $2y$. For $h\ge3$ retain only the last
three rises and the falls among and after them. This would
give an odd source reaching $-2\bmod81$ with three rises
in at most seven steps, excluded by eight evaluations of
the recurrence. A final rise reduces the question to the
same one with $h-1$ rises. The base $h=2$, $y\equiv26\bmod27$
fails the coprimality test at time seven. In the second
class the endpoint forces a final fall, reducing to the
first class. A source at the claimed minimum comes from
an uninterrupted climb, possibly followed by a fall.

Conversely, a failed delay of five forces $t=m$, by the
six-step theorem. It forces failure for every prefix as
well, since the suffix can be retained. At depth three,
checking the recurrence up to time 12 gives the two rows.
Appending a rise to the first row keeps that row, and a
fall gives the second. Appending either step to the second
row would produce a target satisfying $3^{h+1}\mid4y+1$
at the new depth $h$. Such a target has sources at $h+1$
and $h+6$, by taking a fall just before the last rise or
by taking two final falls after spending four extra steps
reaching $4y$. A final fall from the second row therefore
contradicts minimality, and a rise contradicts the failed
delay. This proves necessity.

See [LastGap](../lean/Collatz/LastGap.lean), in particular
`no_final_fall`, `quarter_costs`, `last_gap`, `sharp_every_depth`
and `sharp_two`. All finite tests use kernel reduction. The
[direct check](../research_directions/isolated-peaks-2026-12-14/arrivals.txt)
also covers all 720 eligible residue and depth pairs for
$2\le h\le5$ in the coprime version.
