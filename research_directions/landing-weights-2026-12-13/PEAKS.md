# A second long climb after the largest possible first landing

Write $T(n)=n/2$ for an even input and $(3n+1)/2$ for an odd
one. Use $L$ for the first positive return from $S=27\mathbb N_0+20$
to $S$ or 1. A climb of length $r$ consists of $r$ consecutive
strict increases under $T$.

## What the original clock permits

For every positive $x$ and every $t$,
$$
 T^t(x)+1\le(3/2)^t(x+1).
$$
Equality holds through exactly the initial $v_2(x+1)$ steps.
Indeed an odd input multiplies the shifted value by $3/2$.
An even input strictly decreases the value. Thus the longest
possible initial climb has length at most $\lfloor\log_2(x+1)\rfloor$.
Taking $x=2^m-1$ attains the bound, ending at $3^m-1$.

Consequently superexponential growth in shortcut time is
impossible, even for a family if growth is measured relative
to the shifted start. The inequality does not bound the time
before the orbit first falls below its start.

## Prescribing the second climb

Choose $a\ge1$ and set
$$
 m=6a-2,\quad x=3\cdot2^m-1,\quad y=\frac{729^a-1}{4}.
$$
The [sharp single-landing theorem](../landing-dynamics-2026-12-12/GROWTH.md)
gives $x\in S$ and $L(x)=y$. The first $m$ steps are odd,
ending at $3^{m+1}-1$. The next three input parities are
$0,1,0$. The landing is after the first two of these steps.
Thus
$$
 u=T^{m+3}(x)=T(y)=\frac{729^a-1}{8}.
$$

**Theorem.** For each $r\ge0$, every interval of $2^{r+1}$
consecutive positive choices of $a$ contains exactly one giving
a climb of length **exactly** $r$ at $u$. Its endpoint $v$ satisfies
$$
 \frac{v+1}{T^m(x)+1}
   =\frac38(3/2)^r(1+7/729^a).
$$
The ratio is unbounded. Both climbs can be arbitrarily long.

**Proof.** Since $v_2(729-1)=3$ and $729\equiv1\bmod8$,
squaring repeatedly gives $v_2(729^{2^j}-1)=j+3$.
Increasing $a$ by $2^j$ toggles exactly the next bit of $u$
while preserving its $j$ low bits. Thus $u\bmod2^s$ takes
every value exactly once on any interval of $2^s$ parameters.
Choose $u\equiv2^r-1\bmod2^{r+1}$, equivalently
$$
       729^a\equiv 2^{r+3}-7\pmod{2^{r+4}} .
$$
The shifted value $u+1$ has exactly $r$ factors of two.
Multiplying by $(3/2)^r$ gives the formula.

For example $a=29$ gives $x=3\cdot2^{172}-1$ and $r=9$.

| Shortcut date | Event |
|---:|---|
| 172 | First peak $3^{173}-1$ |
| 174 | First landing $y$ |
| 175 | Start of the next climb |
| 184 | Second peak, over 14 times the first |

Through date $m+3+r$ there are exactly two even inputs. The
shifted value stays at least $1/9$ of the exponential upper
bound at every date, since each halving retains at least one
third of the corresponding upper multiplier.

Choosing $2^{r+1}\le a<2^{r+2}$ produces a second peak at
$\log_2 x+\log_2\log_2 x+O(1)$ steps. Put $\kappa=\log_2 3$.
Then $2^m=(x+1)/3$ and $2^r$ is of order $\log x$, so
$$
       v=\Theta\!\left(x^\kappa(\log x)^{\kappa-1}\right).
$$
This exceeds any constant multiple of the first-climb scale
$x^\kappa$ along this family. It still has exponential growth
on the shortcut clock.

## Both predecessors are minimal

Write $z=L(y)$, and let $M$ and $M_2$ minimize the source over
one and two section returns respectively. For **every** member
of this family with $r\ge3$,
$$
                 M(z)=y,\qquad M(y)=M_2(z)=x .
$$
This is an exact case where greedy inversion works. Compare the
[opposite behavior](TWO.md) for other targets.

After the halving from $y$, the residues from $u$ under the
first three odd inputs are $10\to2\to17\to26$ modulo 27.
Additional odd inputs stay at 26. Then 0 takes the path to 13,
and either final bit $b$ reaches 20. Hence $y\to z$ has word
$0\,1^r0b$. In particular $4z+1=3^b(v+1)$, and $z>y$ for
$r\ge6$ because $(3/2)^r>8$. Write $u+1=2^r w$.
We have $3\nmid w$ since $u+1=(729^a+7)/8$.
The [least-predecessor formula](MINIMUM.md) therefore uses
$$
 d_z=r+b-3,\qquad P_z=2^{d_z}w=\frac{729^a+7}{2^{6-b}}.
$$

| $b$ | $P_z\bmod27$ | First matching [row](rules.tsv) | $U$ | Full parity word |
|---:|---:|---:|---|---|
| 1 | 23 | 2 | 011 | $0\,1^r01$ |
| 0 | 25 | 7 | 0111 | $0\,1^r00$ |

Both selected words are the actual path. A fixed parity word
acts by an injective affine map, giving $M(z)=y$.

Finally the sharp single-landing inequality
$4L(s)+1\le3^{2-\kappa}(s+1)^\kappa$ is an equality at $s=x$
and its right side is strictly increasing. Every smaller section
source therefore lands below $y$. As every section predecessor
of $z$ is at least $y$, no such source can reach $z$ in two
landings. This also proves $M(y)=x$.

## More than two climbs

The same lifting proof prescribes any $s$ parity bits at $u$,
by the usual parity-vector bijection of
[Terras](https://doi.org/10.4064/aa-30-3-241-252) and
[Everett](https://doi.org/10.1016/0001-8708(77)90087-1).
For instance prescribe $(1^r01)^k$ with $r\ge3$.
The first of these blocks, including the halving before $u$,
takes $y$ to its next landing with multiplier at least
$(3/8)(3/2)^r$. Each subsequent block starts at 20, passes
through 17 and 26 and returns through 13 to 20. Its multiplier
is at least $(3/4)(3/2)^r$. Thus we can request arbitrarily
many consecutive landings with any fixed minimum growth factor
after an extremal first landing. The starting number depends
on the request. No infinite growth or minimality beyond two
returns follows.

The earlier [prescribed bits](../optimal-prefixes-2026-12-13/BEYOND.md)
also lift powers of three. Here the free exponent stays inside
the equality family of the sharp first-return bound. The
[Lean module](../../lean/Collatz/PeakTail.lean) proves the
exponential envelope, climb criterion, residue coverage, two
climbs with the endpoint formula and prescription of the exact
second length. [Seven axiom reports](../../lean/peak_tail_verification.txt).
The asymptotics, two-return minimality and further prescribed
returns are written arguments. [The checker](check_peaks.py)
replays the finite examples and compares both inverse procedures.
No claim of priority is made.
