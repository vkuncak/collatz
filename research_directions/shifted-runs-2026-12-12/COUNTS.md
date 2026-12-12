# Exact first passages from every arithmetic progression

**Choose a positive target $y$ prime to 3 and any positive arithmetic
progression. For every sufficiently large fixed number of odd steps,
every sufficiently late time occurs as a first arrival at $y$ from
that progression.** All earlier values can be required to exceed $y$.
For $y=1$ this gives convergent starts. For a multiple of 3 as target
even one odd input is impossible, since its output and all subsequent
values are prime to 3.

The quantifier order matters. The time threshold depends on the odd
count. The starts vary. Any compatible finite parity prefix can be
included by intersecting the progression with its binary cylinder.
The theorem also permits prescribed large counts of odd inputs and
then all sufficiently large counts of even inputs. For the ordinary
map the arrival time is the shortcut time plus the odd count, with
the same strict passage property.

## Exact bound and number of starts

Write the progression as $x+M\mathbb N_0$, $x>0$, where
$M=2^k3^d q$ and $\gcd(q,6)=1$. Let $z=T^k(x)$, let $o$ count
the odd inputs up to that time and put $D=d+o$. Set
$f=\operatorname{ord}_q(2)$ with $f=1$ if $q=1$ and put
$s=1+v_3(f)$. Fix $r\ge1$, the **additional** odd count.
Define $P=2\cdot3^{D+r-1}$, $H=\operatorname{lcm}(P,f)$.

Let $A(t)$ count starts in the progression arriving strictly from
above at time $k+t$ with exactly $o+r$ odd steps. It is eventually
a quasipolynomial in $t$ of period dividing $H$. More precisely,

$$
 A(t)=\frac{C(t)}{H^r}\frac{t^r}{r!}+O(t^{r-1}).
 \tag{1}
$$

Here $C(t)$ is the number of vectors $(p_1,\ldots,p_r)$ modulo $H$
solving

$$
 \sum_{i=1}^r 3^{r-i}2^{p_i}
 \equiv 2^t y-3^r z\pmod{q3^{D+r}}. \tag{2}
$$

The residues need not be ordered or distinct. The actual positions
will be strictly increasing. In particular,

* For $q=1$, $C(t)/H^r=1/P$ for every $t$.
* For $r\ge s+q-1$, $C(t)>0$ for **every** time class.
* For $q>1$, $a=\lceil\log_2 q\rceil$ and $r\ge s$,

$$
 \left|Pq\frac{C(t)}{H^r}-1\right|
 \le (q-1)\exp\left(-\frac{r-s}{4a}\right).
 \tag{3}
$$

Thus $r\ge s+\min(q-1,\lceil 4a\ln q\rceil)$ suffices for
$q>1$. The bound quadratic in $\log q$ controls the number of odd moves,
not the size of the starting integer or the time threshold.

For an example take all seven classes modulo 7, $y=5$, $k=d=0$,
$r=2$ and $t\equiv3\bmod6$. The phase counts in order of starting
residue $0,\ldots,6$ are $(1,0,1,1,2,0,1)$. The two missing classes
are impossible at these times. The coefficient for residue 4 is twice
that for residue 0. Formula (3) explains how this bias disappears as
$r$ grows. It estimates the leading coefficient only.

## Proof by positions of ones

**Affine reduction.** The initial $k$ steps take $x+Mm$ to
$z+3^Dqm$ by [the lifting formula](../../lean/Collatz/Lift.lean).
List the odd input positions $0\le p_1<\cdots<p_r<t$ in the
remaining word, counting from zero. The exact equation is

$$
 2^t y=3^r(z+3^Dqm)+\sum_i3^{r-i}2^{p_i}.
$$

Thus (2) is necessary and sufficient for integral $m$. Integrality
of both endpoints forces every parity. The first wrong branch
introduces a denominator two which increases at every following
step. Equivalently one can peel off low bits of the equation.
Different valid position lists give different starts.

**Counting ordered positions.** Fix the entire vector of residues
modulo $H$. Choose the least allowed first position, then the least
allowed position strictly after each preceding one. Increasing the
first position or any successive gap by a multiple of $H$ gives all
solutions uniquely. If the least last position is $b$, their count
for $t>b$ is

$$
 \binom{\lfloor(t-1-b)/H\rfloor+r}{r}.
$$

Only a bounded terminal strip can affect positivity and strict first
passage. Go backwards from $y$. An even
inverse doubles and an odd inverse sends $v$ to $(2v-1)/3$.
If $v\ge1$ the latter is at least $v/3$. To make the argument
independent of a tentative negative predecessor, first require a
terminal run of $J$ even inputs with $2^J y>3^{o+r}\max(x,y)$.
Then all inverse values before that run exceed $\max(x,y)$.
The run itself has all prior values above $y$. Excluding lists
with a one in the last $J$ positions costs $O(t^{r-1})$,
proving (1).

For eventual quasipolynomiality partition instead by the exact last
$J'$ bits with $2^{J'}>6^{o+r}\max(x,y)$ and at most $r$ ones. Reject any suffix
whose inverse values up to its beginning fail strict passage.
If it succeeds, its starting value is at least
$2^{J'-j}y/3^j$ with $j$ odd inverses. The remaining at most
$o+r-j$ odd inverses still leave values above $\max(x,y)$.
So this finite test suffices even for the progression cutoff.
The same binomial count applies to the remaining free positions,
with fixed residues for the suffix depending only on $t\bmod H$.
A suffix with no free positions contributes a constant on each
time class. This proves the stronger assertion.

**The last position solves the ternary constraint.** Sample the
$r$ residues independently and uniformly modulo $H$. Given the
first $r-1$, the right side of (2) less their terms is prime to
3. It fixes the last exponent uniquely modulo $P$ by the cubing
identity in [the exact-time lemma](PASSAGE.md). The ternary
condition therefore costs exactly $1/P$, leaving the first $r-1$
residues independent and uniform. This proves the first claim.

**A sequence of independent choices.** Suppose $r\ge s$. The
last exponent modulo $g=\gcd(P,f)$ depends on the solution modulo
$3^s$ alone, because $g$ divides $2\cdot3^{s-1}$. Only the last
$s-1$ earlier positions can affect it. By the Chinese remainder
theorem we can first expose those positions and the last exponent
modulo $f$ (uniform among its admissible classes). The first $r-s$
positions are still independent uniform residues. Each changes the
sum modulo $q$ by a unit when its exponent changes from 0 to 1.
A list of $q-1$ such units has all subset sums. Indeed, adjoining
a generator adds a translate, enlarging every nonempty proper set.
This proves positivity, and includes $q=1$ with no free positions.

**Mixing.** For any nontrivial additive character modulo $q$, each
free summand has character value $V$ uniformly distributed along a
doubling orbit of nontrivial roots of unity. Multiplying by a power
of three preserves nontriviality. The random variables $V$ and
$V^2$ have the same law. Every $a$ consecutive orbit positions
include a point whose argument in turns has distance at least
$1/4$ from an integer. Otherwise the distance, initially at least
$1/q$, would double on each step. Consequently
$1-\Re\mathbb E V\ge1/a$. With $\mu=\mathbb E V$,

$$
 2(1-\Re\mu)=\mathbb E|V-V^2|^2
 \le 2\mathbb E(|V-\mu|^2+|V^2-\mu|^2)=4(1-|\mu|^2).
$$

Hence $|\mu|\le\exp(-1/(4a))$. Multiply the independent Fourier
coefficients and sum over the $q-1$ nontrivial characters using
Fourier inversion. Averaging over the exposed suffix proves (3).

## What it permits and what it costs

A backwards construction now realizes **any finite list of compatible
residue and parity observations at successively lower selected
states**, ending at 1. Each intermediate class must admit values
prime to 3. Refine to one such class modulo the least common
multiple with 3, and intersect with the binary cylinder first.
Build from the end, taking the current target as fixed. On each
leg choose the two step counts in any prescribed congruence classes
by taking the odd count sufficiently large and then the time
sufficiently late. Every selected endpoint is strictly below all
earlier states on the assembled path. Other record lows may intervene.
This also constructs an infinite **backward** ray by adding one leg
at a time. Each of its vertices reaches 1 in finitely many forward
steps. The direction is essential.

**Literature and proof status.** Compare [Monks et al., Theorem
4.1](https://arxiv.org/pdf/1204.3904v2#page=7), which gives a
progression hit with at most $2(q-1)\operatorname{ord}_q(3/2)+k+1$
odd inverse steps for $q>1$. Compare also [Stérin](https://arxiv.org/pdf/1907.00775v4)
on fixed-odd-count languages and Wirsching on predecessor sets
([Lagarias bibliography, entries 184 and 186](https://arxiv.org/pdf/math/0309224#page=69)).
See [the first checkpoint](PASSAGE.md) for related primary sources.
The modular addition argument revisits the
[separated block calculation](../separated-block-arithmetic/SEPARATED_BLOCK_ARITHMETIC.md)
at `b90f53d`. Here the independently movable quantities are odd
positions modulo a period, with one exponent reserved for the
ternary equation. We obtain a joint refinement of the results
examined. This is no claim of publication priority.

The general proof above is written mathematics. Lean verifies
`Ternary.prescribed` for $q=1,r=1$, the discrete logarithm existence,
the initial lifting formula and `subset_sum_mod` for arbitrary $q$.
[exact_counts.py](exact_counts.py) compares 36 small word and inverse
counts, checks four leading differences and constructs 296 examples
of simultaneous phases. Run `python3 exact_counts.py`. The checks
are independent of the general proof.

**After this checkpoint.** The class of a starting point, the two
clocks and a finite list of decreasing observations have considerable
freedom even among terminating paths. Their joint specification
does not track a *given* integer. For fixed odd count the families
have only polynomial size in time. The next question is which
features of a single integer can support a decrease, including
ordered strings and ordinal measures.
