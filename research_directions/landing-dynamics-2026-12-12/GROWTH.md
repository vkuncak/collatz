# How large can a single jump be?

Let $S=20+27\mathbb Z_{\ge0}$ and let $L$ be the first positive
shortcut visit to $S$ or to 1. Write $g$ for its time. Put
$\kappa=\log_2 3$ and $\Delta=1-\kappa/2$.

**Theorem.** Every $x\in S$ satisfies

$$
 4L(x)+1\ \le\ 3^{2-\kappa}(x+1)^\kappa,\qquad
 3\le g(x)\le\frac{\log_2 x}{\Delta}+O(1).
$$

Equality in the height bound holds exactly at
$x=3\cdot2^{6n+4}-1$, for integers $n\ge0$. Here

$$
 g(x)=6n+6,\qquad 4L(x)+1=3^{6n+6}.
$$

Thus the order of the time bound is sharp and $L(x)/x$ is unbounded.
In index coordinates $x=27k+20$ the extremal inputs and outputs are

$$
 k=\frac{16\cdot64^n-7}{9},\qquad
 F(k)=\frac{9^{3n+2}-9}{12}.
$$

For example $1\mapsto6$ and $113\mapsto4920$.
[Peaks.lean](../../lean/Collatz/Peaks.lean) proves the formulas for
$x,g,L$ and the explicit comparison $n x<L(x)$ on this family.
The universal upper bounds below are ordinary proofs.

## A bound before reaching residue 26

All iterates are units modulo 3. Give the 18 unit residues modulo 27
the following heights.

| $f$ | Residues |
|---:|---|
| 2 | 1, 7, 10, 16, 19, 25 |
| 1 | 2, 5, 11, 14, 20, 23 |
| 0 | 4, 8, 13, 17, 22 |
| −1 | 26 |

For a shortcut step with parity $b\in\{0,1\}$ and residues $a,a'$
the table satisfies

$$
 2b-1\le f(a)-f(a')+2[ a'=20 ]+[ a=a'=26 ]. \tag{1}
$$

This is a finite substitution of $a'=14(3^b a+b)\bmod 27$.
The [index checker](index_map.py) verifies all 36 cases.

Stop the initial segment at the first positive time $t$ at which we
reach 1, residue 20 or residue 26, and put $z=T^t x$.
No residue 13 occurs earlier, since it can only come from 26.
For any prefix of this segment with $o$ odd and $e$ even steps,
(1) gives $o-e\le2$. This uses $f(20)=1$ both at departure and at
any final return. For any subinterval the corresponding bound is 3.
An odd step multiplies the shifted value $x+1$ by $3/2$. An even
step multiplies it by at most $2/3$, with equality only on $2\to1$.
Consequently

$$
 z+1\le (9/4)(x+1). \tag{2}
$$

## The last part of the jump

If $z$ is already a stop, $4L(x)+1<9(x+1)$, strictly below the
claimed bound. Indeed $x+1\ge21$, $7^{\kappa-1}>3$ by
$\kappa>11/7$ and $7^4>3^7$.

Otherwise $z\equiv26\pmod{27}$. Write $z+1=2^r q$ with $q$ odd.
Then $27\mid q$, and $r$ successive odd steps stay in residue 26,
leaving $3^r q-1$. One halving takes us to residue 13. Either next
parity returns to 20. This gives

$$
 4L(x)+1=
 \begin{cases}
  3^r q &\text{if the final input is even},\\
  3^{r+1}q&\text{if it is odd}.
 \end{cases}
$$

The time is $g(x)=t+r+2$. Hence

$$
 4L(x)+1\le3(z+1)^\kappa q^{1-\kappa}
 \le3(9/4)^\kappa 27^{1-\kappa}(x+1)^\kappa
 =3^{2-\kappa}(x+1)^\kappa .
$$

Equality requires $q=27$, an odd final input and equality in (2).
No even step can occur before reaching 26 in this case. The first two
odd steps go from 20 through 17 to 26, so $t=2$ and
$x+1=3\cdot 2^{r+2}$. Membership in $S$ forces $r+2\equiv4\bmod6$
by the powers of 2 modulo 9. Conversely each such exponent gives
$q=27$ and $3^r q\equiv3\bmod4$, making the last input odd. This
also proves the equality classification.

## Time cost

A single step from 20 goes to 10 or 17. Two steps reach exactly
the residues 2, 5, 22 and 26. Thus a landing cannot take fewer than
three steps, even allowing the terminal state.

Set $\lambda=\sqrt3/2=2^{-\Delta}$. For any prefix of length $i\le t$
the linear multiplier is at most $3\lambda^i$, by $o-e\le2$.
A suffix of length $j$ has multiplier at most $3^{3/2}\lambda^j$,
by the subinterval bound. Each odd step adds $1/2$, subsequently
scaled by the remaining suffix. Therefore

$$
 T^i x\le3x\lambda^i+
 \frac{3^{3/2}}{2(1-\lambda)}<3x\lambda^i+20.
$$

Take $i_0=\lceil(\log_2 x)/\Delta\rceil$. If $t>i_0$, the state at
$i_0$ is at most 23 and the remaining time is bounded by an absolute
constant by [the hitting theorem](../../lean/Collatz/Hit.lean).
If $t\le i_0$ and $z$ has residue 26, then $x\lambda^t\ge\lambda$,
so $r\le\log_2(z+1)\le\log_2 x-\Delta t+O(1)$. Substitution into
$t+r+2$ proves the asserted time bound. The case $g=t\le i_0$ is
immediate. This counts shortcut steps, without assuming unit cost
for arithmetic on arbitrarily large integers.
