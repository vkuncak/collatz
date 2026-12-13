# Why the smallest predecessor need not compose

Use the landing map $L$ on $S=27\mathbb N_0+20$, with 1 absorbing.
For a target $z\in S$ let $m_h(z)$ be the smallest member of $S$
reaching $z$ in exactly $h$ landings. Write $m=m_1$. Thus
$m^h$ chooses the smallest immediate predecessor at every step.
The [older predecessor paper](../landing-weights-2026-12-13/MINIMUM.md)
calls $m$ by the local name $M$. We use lower case here to distinguish
it from the fixed-time maximum $M(k,t)$.

## A local rule with a quantitative gap

**Theorem.** Suppose $x,y\in S$, $L(x)=y$, and the first return from
$x$ uses exactly one even input. Then $8(y+1)>9(x+1)$. Moreover,
for every $z\ne x$ in $S$ with $L(z)=y$,

$$
 49(x+1)<48(z+1).
$$

**Proof.** Put $r=v_3(4y+1)-2\ge1$. By the
[landing balance](../landing-weights-2026-12-13/README.md#the-balance-identity),
a first-return path with $e$ falls has at most $r+e$ rises.
The one-fall path has zero loss because each input up to the fall
is 2 modulo 3. Hence it uses $r+1$ rises. In the shifted coordinate
its growth factor is strictly larger than $(3/2)^r(3/4)$.

Every competing path also has a fall. If it has just one then its
time is $r+2$ too. Distinct such starts have strictly ordered
endpoints by [the shifted bounds](FIRST.md). Otherwise $e\ge2$.
Each shifted input is at least 7 since $\{0,1,2,3,4,5,6,8\}$ is
forward invariant and misses $S$. A fall multiplies the shifted
value by at most $4/7$. Thus the growth factor on the competing
path is at most $(3/2)^r(6/7)^e\le(3/2)^r(36/49)$. Compare factors.

[CleanReturn.lean](../../lean/Collatz/CleanReturn.lean) proves the
rule, including the strict comparison for every rival. The formula
for the score from Chapter 3 on this jump is $r-1$. It is the
arrival weight with the one fall charged separately.

## A family of pairs

**Theorem.** At every depth $h\ge2$ there are arbitrarily large
targets $z$ for which every step in the greedy path uses one fall,
yet $m^h(z)/m_h(z)$ is arbitrarily large.

Start with the two paths, in forward order,

$$
\begin{aligned}
 11475803 &\to 19365419 \to 32679146,\\
 8491007 &\to 275419298 \to 32679146.
\end{aligned}
$$

Set $a=12+6144j$ for $j\ge0$ and
$$
 p=2073\cdot2^a-1,\quad x=(691\cdot3^a-35)/32,\quad
 y=(27x+23)/16,\quad z=(27y+23)/16,\quad q=24x+26 .
$$

The identities below refer to actual shortcut parities, including
all first-return guards.

| Path | First word | Second word | Total steps |
|---|---|---|---|
| $x\to y\to z$ | `1101` | `1101` | 8 |
| $p\to q\to z$ | $1^a00$ | `01010011100` | $a+13$ |

Indeed $3^{6144}=1\bmod8192$ and $a$ is a multiple of six.
This gives $x=1883+6912t$ for some $t\ge0$, and $p\in S$.
After $a$ rises from $p$, two halvings take us to $q$.
The other three arrows follow by lifting the returns at
$x=1883$, $y=3179$ and $q=45218$ with their respective gaps
$4,4,11$. In particular $256z=729x+989$ and $2048z=243q+1594$.
All these statements hold already at $j=0$, the example above.

Both arrows on the upper line are greedy in reverse by the local
rule. Yet $2^{3072j}(p+1)<x$ by $3^2>2^3$. To append any fixed
number $i=h-2$ of common greedy steps, observe that

$$
 8192z=691\cdot3^{a+6}+6133 .
$$

Changing $j$ by $2^b$ toggles bit $b$ of $z$ and preserves the
lower bits, since $6144=3\cdot2^{11}$ and
$v_2(3^{2^d}-1)=d+2$ for $d\ge1$. From any lower bound for $j$,
choose $j$ so $8^i$ divides $z+7$. These $i$ additional jumps all
have word `101` and multiply the shifted value $z+7$ by $9/8$.
The same construction permits any prescribed low bits of $z$.

[GreedyGap.lean](../../lean/Collatz/GreedyGap.lean) proves `greedy_gap`,
`select_end` and `all_depths`, including the arbitrarily large ratio.
It gives an actual smaller rival and makes no claim that $p$ is
the very best rival. [Axiom checks](../../lean/greedy_gap_verification.txt)
are reproduced by `lake build Collatz.GreedyGap` and
`lake env lean CheckGreedyGap.lean` from `lean/`.

## Sharp size of the error at two steps

Write $\kappa=\log_2 3$. Every $u\in S$ has the immediate predecessor
$2^{18}u$ by the [section formula](../../lean/Collatz/Landing.lean).
Thus $m(u)\le2^{18}u$. Put $u=m(z)$, and let $b=m_2(z)$.
The [sharp single-landing estimate](../landing-dynamics-2026-12-12/GROWTH.md)
gives $u\le L(b)\ll b^\kappa$. Therefore

$$
 \frac{m(m(z))}{m_2(z)}
 \ll u^{1-1/\kappa}\ll z^{1-1/\kappa}.
$$

The family above has $x\asymp z\asymp 3^a$ and
$p\asymp2^a\asymp z^{1/\kappa}$. Hence it attains this order
up to constants. This comparison uses a written real-power argument.

## Comparison with earlier results

The [earlier separation](../landing-weights-2026-12-13/TWO.md) rules
out even many of the first intermediates in increasing order. That
stronger multiplicity condition is absent here. The present example
has growth at every greedy step, a sharp two-step exponent and a Lean
proof at all fixed depths. It also explains a limit of
[least-source results on the record clock](../inverse-competition-2026-12-13/LEAST_GROWTH.md).
The two paths agree in section return count. Their odd-minus-even
balances are 4 and $a-3$, respectively. Comparing paths at the same
record depth imposes a different constraint. Compare Weaver's
odd-only inverse comparison as discussed in that note. The classical
parity lift used here is described in [the literature note](LITERATURE.md).
