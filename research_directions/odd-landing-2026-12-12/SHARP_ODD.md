# The least uniform affine bound for odd first-return sources

The [thirteen progressions](ODD.md) minimize the number of shortcut
steps needed in the worst case. Allowing four more steps improves
the size guarantee by a factor of 96 in the leading coefficient.

**Theorem.** For every $z\in S=20+27\mathbb N$ there is an odd
$y\in S$ whose first positive landing is $z$, with

$$
 81y\le 2^{20} z-134459 .
$$

This holds using at most 29 shortcut steps and ten odd inputs.
Under the displayed size bound each of those budgets is optimal
even with no limit on the other. Conversely, even with unlimited
steps and odd inputs, neither the slope nor, at that slope, the
intercept of the affine bound can be decreased.

The lower bound is attained throughout one explicit progression.
It concerns first returns. Allowing intermediate visits to $S$
changes the search.

## Upper certificate

Set $K=2^{20}/81$ and $B=-134459/81$. The 45 pairs in
[the checker](check_sharp_odd.py) specify the entire construction.
A pair $(z_0,g)$ has one digit per odd inversion. Digit $b$ means
$b$ doublings followed by $v\mapsto(2v-1)/3$. Read left to right.
For example, $(1505,2644)$ specifies four odd inversions and
$2+6+4+4=16$ doublings.

If $h$ is the number of digits and $d$ the total length, the
pair covers $z=z_0+27\cdot3^h m$ for $m\ge0$. Its answer is
$y=y_0+27\cdot2^d m$, where $y_0$ is obtained by applying the
digits to $z_0$. At every intermediate state the coefficient
of $m$ remains a positive multiple of 27. The constant term
therefore determines all the guards. The checker verifies
integrality, avoidance of 1 and $S$ in the interior, and odd
membership in $S$ at the end. It checks $y_0\le K z_0+B$,
$2^d/3^h\le K$, and that the classes partition all $3^{10}$
target indices modulo $3^{10}$. This proves the construction.

## A lower certificate without a clock limit

Take

$$
 z=z_*+3^{22}m,\qquad z_*=37854101,\qquad m\ge0.
$$

At the first target $Kz_*+B=490035823157$. We show that no
odd first preimage beats $Kz+B$ anywhere in this progression.

Use the [residue heights](../landing-dynamics-2026-12-12/GROWTH.md)
$f$ on units modulo 27. A shortcut step of parity $b$ from residue
$u$ to $v$ satisfies

$$
 2b-1\le f(u)-f(v)+2[v=20]+[u=v=26],\qquad f(20)=1.
$$

The checker tests all 36 edges. A path ending at this $z$ cannot
have a $26\to26$ edge. In fact the odd loop from 26 must eventually
be followed by a halving to 13 and a final step to 20. If $n$
starts that run of $l\ge1$ odd steps and the last parity is $b$,
then $4z+1=3^{l+b}(n+1)/2^l$, divisible by 81. Here $81\nmid4z+1$.

Suppose a reverse search has reached an interior value $n$ at
depth $d$ with $h$ odd inversions. In the forward path from $y$
to $n$ there is no visit to $S$ after the start and no 26 loop.
Thus odd count minus even count is at most $1-f(n\bmod27)$.
On an odd step the shifted value $v+1$ grows by $3/2$, and on
an even step its multiplier is at most $2/3$ since $v\ge2$.
Consequently every continuation satisfies

$$
 y+1\ge D(n+1),\qquad D=(3/2)^{f(n\bmod27)-1}.
$$

The current $n$ is affine in $z$ with slope $2^d/3^h$. At its
representative $n_*$ over $z_*$ we can discard the entire subtree if

$$
 D(n_*+1)> Kz_*+B+1,\qquad D2^d/3^h\ge K .
$$

The checker applies this rule only to interior nodes. Otherwise
it tries both inverse letters, keeping an odd reversal exactly
when $n\equiv2,8\pmod9$ to preserve units. On reaching $S$ it
discards an even source and tests both size and slope of every
odd source against $Kz+B$. All guards are constant on the whole
progression since the search uses at most 19 odd inversions.
The bounds on depth and odd count in the code are assertions,
so exceeding one would invalidate the certificate.

This visits 595 nodes, through depth 44. The only equality at
the representative occurs at depth 20 with four odd inversions,
giving slope $K$ as well. In particular the least odd source
attains the claimed bound on an unbounded sequence of targets.

## The budgets at this size

At $z=3295856$ no odd first preimage within 28 steps satisfies
the size bound. At $z=107210$ none using at most nine odd inputs
satisfies it. These are direct reverse enumerations. Every word
ends with an odd inversion. There are at most 17 doublings before
any such inversion, as the powers of 2 run through all units
modulo 27 in 18 steps and an earlier return is forbidden.
Thus $18\cdot9=162$ steps suffice for the second exhaustive test.

Run `python3 -B check_sharp_odd.py` for all checks, using the
Python standard library and exact arithmetic.
