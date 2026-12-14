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
