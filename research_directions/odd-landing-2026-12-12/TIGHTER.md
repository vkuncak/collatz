# Which representatives are actually needed?

The [single-class formula](UNIVERSAL.md) represents every
nondecreasing transition of a positive index by $j=128m+83$.
The formula gives **one and only one** such $j$ per target in
its range. We can remove the representatives of targets that
only occur after a decrease.

**Theorem.** Put
$$
 D=\{f:\exists k>0,\ k\le f=F(k)\},\qquad
 H=\{128m+83:m\ge0,\ F(128m+83)\in D\}.
$$
The restriction $F:H\to D$ is a bijection. The set $H$ is a union
of 111 disjoint arithmetic progressions with least common period
$429\,981\,696$. Its natural density among **all indices** is
$$
 \frac{131231}{47775744}=0.00274681227\ldots
$$
or about one in 364. For every positive $k$, either $F(k)<k$ or
the unique $j\in H$ with $F(j)=F(k)$ satisfies $j\le192k+147$.
The stronger bound $144k+115$ for even inputs also survives.
Thus convergence on $H$ suffices. Give indices in $H$ their usual
rank and all others rank $192k+148$. A least-rank failure would
have to belong to $H$.

## The inverse on a single binary class

For $j=128m+83$ write $3m+2=2^\lambda w$ with $w$ odd. The
prefix and final two steps in [the formula](UNIVERSAL.md) give
$$
 4F(j)+3=3^{\lambda+b}w,\qquad
 b\in\{0,1\},\qquad 3^{\lambda+b+3}w\equiv1\pmod4.
$$
For a proposed output $f$ put $4f+3=3^d w$, $3\nmid w$. Here
$d=h-3$ in the notation of that proof. Necessarily $\lambda$
is $d$ or $d-1$, is nonnegative and satisfies
$2^\lambda w\equiv2\pmod3$. Conversely those tests suffice,
by taking $m=(2^\lambda w-2)/3$. At $d>0$ exactly one choice
works. At $d=0$ the only possible choice is zero, and it works
exactly when $f\equiv2\pmod3$. Therefore $F$ maps the entire
class $83\bmod128$ bijectively onto the indices
$f\not\equiv1\pmod3$.

By [the smaller-predecessor theorem, §1](../index-restrictions-2026-12-12/MINIMUM.md),
$D$ is exactly the previously computed union of 134 disjoint
classes $c\bmod3^t$. Indeed those classes have strictly smaller
predecessors, and any return to a target outside them strictly
decreases. The stop at 1 cannot supply a nondecreasing transition
of a positive index. Every listed class lies in the range above.
Restricting the bijection now proves the claim for $H$. Within
$83\bmod128$ every one of these representatives is necessary
if all nondecreasing transitions are to have the same image.

## Counting the pullback

For fixed $\lambda$ and $b$, the parameters $m$ occupy one class
of density $2^{-\lambda-2}$, given by
$$
 3m+2\equiv2^\lambda 3^{\lambda+b+1}
       \pmod{2^{\lambda+2}}.
$$
Set $d=\lambda+b$. For a listed output class $c\bmod3^t$,
the additional test on $m$ is
$$
 3^{d+1}m\equiv2^\lambda(4c+3)-2\cdot3^d\pmod{3^t}.
$$
This is impossible unless $3^{\min(t,d+1)}$ divides the right
side. Otherwise division by this power gives one ternary class,
independent of the binary condition. Distinct output classes
remain disjoint for fixed $\lambda,b$. At $d\ge8$ every output
passes by the smaller-predecessor theorem.

The [checker](check_tighter.py) imports the earlier 134 classes
and obtains these conditional proportions.

| $\lambda$ | $b=0$ | $b=1$ |
|---:|---:|---:|
| 0 | $1/3$ | $0$ |
| 1 | $4/9$ | $1/3$ |
| 2 | $40/81$ | $13/27$ |
| 3 | $166/243$ | $76/81$ |
| 4 | $1822/2187$ | $715/729$ |
| 5 | $715/729$ | $2182/2187$ |
| 6 | $2182/2187$ | $6556/6561$ |
| 7 | $6556/6561$ | $1$ |

Weight both entries in each row by $2^{-\lambda-2}$, then add
$1/256$ for $\lambda\ge8$. This gives $131231/373248$ among
parameters $m$. Divide by 128 to obtain the stated density.

All binary moduli divide $2^9$ and all ternary moduli divide
$3^8$. The reduced denominator $373248=2^9\cdot3^6$ forces the
full binary power in any period on $m$. Within the single binary
class $\lambda=7,b=0$ modulo $512$ the fraction $6556/6561$
forces the full ternary power. Thus the least period on $m$ is
$2^9\cdot3^8$. Any period on indices must preserve $83\bmod128$,
so it is 128 times a period on $m$.

## What linear replacement can achieve

Suppose a set $A$ supplies a representative $j\le Ck+O(1)$ for
each positive $k$ with $F(k)\ge k$, requiring $F(j)=F(k)$ and
$C>0$. Each $f\in D$ through $K$ needs a different representative
through $CK+O(1)$. The density of $D$ from the earlier theorem
therefore gives
$$
 \underline{\mathrm{dens}}(A)\ge\frac{9334988}{43046721\,C}.
$$
In particular a bound $O(K^{1-\epsilon})$ on the number retained
through $K$, for any $\epsilon>0$, is impossible with these two
requirements. This argument leaves open methods that compare later
iterates or allow superlinear replacement costs.

Run `python3 -B check_tighter.py` for the exact count, period checks
and direct comparison with every output through 200,000.
