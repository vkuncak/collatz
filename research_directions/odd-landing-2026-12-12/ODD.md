# Reaching every section point from an odd first-return source

Write $T$ for the shortcut map, $S=20+27\mathbb N$ with index zero
included, and $L$ for the first positive visit to $S$ or 1.

**Theorem.** For every $z\in S$ there is an odd $y\in S$ such that
$L(y)=z$. One can always achieve this with at most four odd inputs
and 25 shortcut steps, with

$$
 27y\le 2^{25}z-1129 .
$$

Each of the two clock bounds is optimal even if the other is dropped.
Under either clock bound the affine estimate is sharp, first in slope
and then in intercept. This is a bound in the **target** $z$.
It can be expensive when replacing an even source $x$ by an odd
source with the same landing, since $L(x)/x$ is unbounded.
The endpoint 1 itself is outside $S$ and has only the even sources
20 and 128 in the section, as shown by the
[terminal fiber](../landing-dynamics-2026-12-12/INVERSE.md).

## Thirteen progressions

Start at $z=27k+20$ and reverse by $E(v)=2v$ or
$O(v)=(2v-1)/3$. A list $(g_1,\ldots,g_h)$ stands for
$E^{g_1}O\cdots E^{g_h}O$ in that order, with
$d=h+\sum g_i$. Read the row with $k=k_0+3^h m$. Its odd source is

$$
 y=y_0+27\cdot 2^d m .
$$

| $h$ | $k_0$ | Gaps $g_i$ | $d$ | $y_0$ |
|---:|---:|---|---:|---:|
| 1 | 2 | 8 | 9 | 12629 |
| 2 | 0 | 2, 6 | 10 | 2261 |
| 2 | 3 | 0, 7 | 9 | 5717 |
| 2 | 6 | 8, 2 | 12 | 82829 |
| 2 | 7 | 2, 0 | 4 | 371 |
| 3 | 1 | 14, 4, 4 | 25 | 58409525 |
| 3 | 4 | 2, 6, 4 | 15 | 155189 |
| 3 | 10 | 14, 2, 3 | 22 | 45049925 |
| 3 | 13 | 2, 4, 3 | 12 | 56261 |
| 3 | 22 | 2, 0, 2 | 7 | 2909 |
| 4 | 19 | 8, 0, 1, 3 | 16 | 431237 |
| 4 | 46 | 0, 1, 4, 4 | 13 | 127541 |
| 4 | 73 | 0, 1, 2, 3 | 10 | 25157 |

**Verification.** The first indices in the table give disjoint
classes covering all 81 residues of $k$ modulo 81. The
[checker](check_odd.py) tracks both coefficients of the reverse
state as a linear function of $m$. The initial step of the
progression is $27\cdot3^h$. It doubles under $E$ and is multiplied
by $2/3$ under $O$, so it stays divisible by 27. The constant
term therefore determines every inverse guard and every test
for a visit to $S$. The checker verifies that all proper interior
states exceed one and miss $S$, and that the final value is odd
in $S$. It checks the size inequality separately on both coefficients.
The inverse letters recover actual shortcut steps by definition.

## Optimality

A reverse path ending at an odd input must end in $O$. All its
states must be units modulo 3 because the corresponding forward
path starts at a unit. Thus $O$ is available only at residues
2 and 8 modulo 9. Between successive odd inversions, including
before the first, at most 17 doublings are possible. Indeed the
order of 2 modulo 27 is 18 and its powers run through all units.
An earlier encounter with $S$ would violate first return.
The checker branches over precisely these choices. A path ending
at $z\in S$ cannot pass through 1 by the trivial cycle.

For a word with $h$ odd inversions, the terminal residue test and
all interior tests are determined by $z\bmod 3^{h+3}$. Thus
enumerating representatives gives an exhaustive coverage count.
The fractions of indices with an odd first preimage using at most
one, two, three or four odd inputs are respectively
$1/3,7/9,26/27,81/81$. The sole missing class at three inputs has
$z\equiv533\pmod{729}$. This also shows that thirteen is the fewest
fixed inverse words in a cover. Each word occupies at most one
class modulo $3^h$ in $k$, since the coefficient of $z$ in its
numerator is a power of two. In the ternary tree, a class still
uncovered at depth $h$ needs all three children covered separately.
Keeping every available class at the earliest depth minimizes the
number of leaves. The numbers of new leaves are $1,4,5,3$.

At target $z=107210$, there is exactly one odd first preimage
through 25 steps, namely $133235950133$, with gaps $(14,4,4)$.
At $z=47$ the least such source through four odd inputs is
$58409525$ with the same gaps. These witnesses give equality in
the affine estimate. In each bounded search there are only finitely
many words. Every competing word with smaller slope would already
be cheaper at the corresponding target. Indeed the slopes are
$2^d/3^h$, and under $d\le25$ or $h\le4$ the next smaller possible
slope than $2^{25}/27$ is at most $3/4$ of it. Each inverse offset
is negative. A word of equal slope and smaller intercept would
also have been cheaper. All valid words under each clock bound
remain the same on arbitrary positive lifts of the target modulo
$3^{28}$ or $3^7$, respectively. This proves the sharpness claims.

Run `python3 -B check_odd.py` for the finite checks.
