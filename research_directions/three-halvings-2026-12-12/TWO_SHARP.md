# Sharp cost after two halvings

Let $L$ be the first positive-time shortcut visit to
$S=20+27\mathbb N$ or 1. Take $x=4u\in S$ with
$u=5+27i$, and suppose

$$
 u+1=2^r w,\qquad r\ge4,\qquad w\text{ odd},\qquad
 E=3^r w\equiv3\pmod4.
$$

**Theorem.** The minimum of $y\in S$ with $4\nmid y$ and
$L(y)=L(x)$ is at most $24x+53$. For **each** fixed $r\ge4$
it equals $24x+53$ on a relative fraction $10112/177147$ of
these inputs. This holds in particular throughout $i\equiv16\pmod{27}$.
The exact test for a cheaper source requires eleven ternary digits of $i$.

An explicit infinite progression with equality and $L(x)>x$ is

$$
 u=19391+256\cdot729m,\qquad (x-20)/27=2872+27648m,
 \qquad m\ge0.
$$

Indeed $r=6$ here, $i\equiv16\pmod{27}$ and
$L(x)=(3^7w-1)/4>4u$. Consequently the slope 24 and then
the intercept 53 are sharp for exchanging the input for a member
of this same first-return fiber, even if direct descent is allowed
whenever available.

## Proof

The first two halvings from $x$ lead through residues 10 and 5
modulo 27. Then $r$ odd steps lead through 8 to 26 and stay
at 26. The final parities $01$ give the first return

$$
 z=L(x)=(3^{r+1}w-1)/4.
$$

The source $96u+53=24x+53$ lies in $S$ and is odd. Its prefix
$1000000$ ends at $(9u+5)/4=T^2u$ without any intervening
visit to $S$. This proves the upper bound.

We use the [first-return fiber argument](FIBERS.md) with the
change $v_3(w)=1$. Both possible immediate predecessors of $z$
are 13 modulo 27 and must come from 26. At the first visit $n$
to residue 26 on the path from $y$, write $n+1=2^\ell q$ with
$q$ odd. If $b$ is the last parity, the remaining word is
$1^\ell 0b$, so $4z+1=3^{\ell+b}q$. As $27\mid q$, this gives

$$
 q=3^k w,\qquad k\ge2,\qquad
 \ell=r+1-b-k,\qquad n+1=2^{1-b}(3/2)^k(u+1).
$$

Here $u\ge815$ by checking the smaller candidates. Thus $z>500$
and all inputs through the meeting are at least 20, since every
smaller positive integer reaches 1 below 500. For $j$ odd and $e$
even steps through first arrival at $n$, the residue heights
give $j\le e+2$ throughout the prefix. Each even step multiplies
the shifted value by at most $11/21$, each odd step by $3/2$.
Hence if $y\le96(u+1)-43$,

$$
 9/4\le2^{1-b}(3/2)^k\le(9/4)(11/14)^e
 \frac{y+1}{u+1}<216(11/14)^e.
$$

It follows that $k\le13$ and $e\le18$.

The [checker](check_two_sharp.py) enumerates prefixes from
residue 20 through first arrival at 26 before returning to 20.
Omit those starting with 00. Track the shifted offset $D$ in

$$
 2^{j+e}(n+1)=3^j(y+1)+D.
$$

Start with $D=0$, multiply by 3 for an odd step and add $2^{j+e}$
for an even step, using the counts before the step. Put
$p/q'=2^{j+e+1-b-k}3^k$ with $q'$ a power of two. Then

$$
 y+1=\frac{p(u+1)-q'D}{3^j q'},\qquad
 27pi\equiv q'(D+21\cdot3^j)-6p\pmod{3^{j+3}}.
$$

The congruence enforces $y\equiv20\pmod{27}$. Discard formulas
whose slope is at least 96 and whose value already exceeds the
cutoff at $u=815$. Solve the congruence for the remaining formulas.
Every survivor has $k=2$, hence $\ell\ge0$. The expression for
$n$ is integral, so the only possible denominator of $y$ before
the congruence test is a power of 3. The test therefore implies
integrality, which forces the actual prefix as in the fiber proof.
The positive values with $b=0$ are strictly cheaper throughout
$u\ge815$, verified at 815 and by comparing slopes. The only
$b=1$ formula is the stated universal source.

The 95 cheaper formulas cover 33 disjoint classes after dropping
contained classes. Their total relative mass is $167035/3^{11}$
and none meets $i\equiv16\pmod{27}$. The checker prints the
classes. The binary conditions for fixed $r$ specify a single
class of $i$ modulo $2^{r+2}$, so these ternary masses are actual
relative natural densities by the Chinese remainder theorem.
The numerator is prime to 3, proving that no smaller ternary
depth can suffice. Run `python3 -B check_two_sharp.py` to reproduce
the calculation.
