# One stopping time in every residue class

Use the shortcut map $T$, which halves an even input and sends an
odd input $x$ to $(3x+1)/2$. Write $\tau(n)$ for the first time
at 1, allowing infinity. We give a simultaneous transfer of long
stopping times to every residue class of a chosen modulus. The
time and size bounds are primitive recursive (PR) even when the
modulus varies.

## A uniform construction

Take $n,M\ge1$. Factor $M=2^k3^d q$ with $\gcd(q,6)=1$. Put
$f=\operatorname{ord}_q(2)$, using $f=1$ for $q=1$, and
$s=1+v_3(f)$. Choose

$$
 H=k+s+q,\qquad R=\operatorname{lcm}(2\cdot3^{d+H-1},f).
$$

Let $J$ be the least nonnegative integer with $2^J>3^H M$.
Define $A=k+HR+J$, $L=v_2(n)+A$ and $C(M)=4^{A+1}$.

**Claim.** If $\tau(n)>L+1$, there are representatives $u_a$
for all $1\le a\le M$ with

$$
 u_a\equiv a\pmod M,\qquad u_a\le C(M)n,\qquad
 \tau(u_a)=\tau(n).
$$

They all first reach $y=T^{L+1}(n)$ at time $L+1$, with
exactly $H$ odd inputs apiece. The original path from $n$ may
have a different odd count. The equality of stopping times uses
the shortcut clock.

Indeed $b=v_2(n)+1$ steps from $n$ include an odd step, so $y$
is coprime to 3. For each $a$, let $z=T^k(a)$ and let $o$ count
the odd inputs of those $k$ steps. The progression $a+Mm$ lands
at $z+3^{d+o}qm$ after those steps. Put $r=H-o$ and $t=L+1-k$.
By [the progression calculation, equation (2)](../shifted-runs-2026-12-12/COUNTS.md),
since $r\ge s+q-1$, there exist positions modulo $R$ satisfying

$$
 \sum_{i=1}^r3^{r-i}2^{p_i}
 \equiv 2^t y-3^r z\pmod{q3^{d+H}}.
$$

Take the first nonnegative representative of the first position
and then the least strictly increasing representatives. The last
is below $rR\le HR$. The exact affine equation determines an
integral $m$ by subtracting the left side from the right and
dividing by $q3^{d+H}$. As proved in the linked calculation, this enforces
the chosen parity word.

At least $J$ final inputs are even. Undoing them reaches $2^J y$.
Each inverse odd step from $v\ge1$ gives $(2v-1)/3\ge v/3$.
Thus all values before that final run exceed $\max(M,y)$, and
the run itself stays strictly above $y$ until arrival. In
particular $u_a=a+Mm$ is positive and $m\ge0$. Since $y>1$,
no representative has already visited 1. Equality of the
remaining paths proves the claim about $\tau$.

Every inverse step enlarges a value by at most two. Since
$2^b T^b(n)=3n+2^{v_2(n)}\le4n$ and $T(v)\le2v$,

$$
 u_a\le2^{L+1}y\le4^A 2^b T^b(n)\le C(M)n.
$$

All choices use bounded searches, including the order $f\le q$
and at most $R^r$ vectors. Computing the representatives needs no
test of eventual termination. The hypothesis on $\tau$ itself
uses only $L+1$ steps.

## Consequences for runtime bounds

For fixed $M$, a PR upper bound on $\tau$ on any one class
gives a global PR bound. Take its running maximum through
$C(M)n$ and also allow $L+1$ for early termination. Likewise,
a nonterminating input gives a nonterminating representative
in every class.

Suppose instead that every input terminates and no PR function
bounds $\tau$. For any positive PR modulus $M(n)$ and any PR
budget $F$, infinitely many $n$ satisfy

$$
 \tau(n)>\max\left(L+1,\max_{1\le u\le C(M(n))n}F(u)\right).
$$

Otherwise a constant could absorb the finitely many exceptions.
At each such $n$, every class simultaneously contains a
representative exceeding its own budget, all with the same
stopping time. These times are unbounded since at most finitely
many positive integers reach 1 within any fixed number of steps.
This complements the [tuple analysis](TUPLES.md). The construction does not decide
whether the assumed runtime behavior occurs.
