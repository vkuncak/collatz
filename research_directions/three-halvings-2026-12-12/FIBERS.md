# Smallest sources of the same first return

Take $T(n)=n/2$ on even inputs, $T(n)=(3n+1)/2$ on odd inputs,
$S=20+27\mathbb N$ and $L$ the first positive-time shortcut visit
to $S$ or 1. Consider all inputs from the
[three-halving split](../adjacent-runs-2026-12-12/THREE.md).
No assumption of nonconvergence or minimality is needed.

Write $x=8u\in S$ with $u=16+27i$ odd, and use one of the following rows.

| Row | $a$ | $a$ in ternary coordinates | $r=v_2(a+1)$ |
|---|---|---|---|
| A | $u$ | $16+27i$ | $r\ge6$ |
| B | $(3u+1)/4=T^2u$ | $(49+81i)/4$ | $r\ge7$ |

In either row $a+1=2^r w$ with $w$ odd, $3^r w\equiv3\pmod4$,
and $3\nmid w$. As in the split,

$$
 z=L(x)=\frac{3^{r+1}w-1}{4}.
$$

## Exact alternatives

**Theorem.** In both rows $x$ is the unique smallest member of
$\{y\in S:L(y)=z\}$. The table gives **all** such
$y$ with $y\le4x+21$. Use each formula exactly on the indicated
class of $i$. The prefix records the parities starting at $y$ up to
first arrival at residue 26 modulo 27. The final input before the
return has parity $b=1$, except in the two marked cells with $b=0$.

| $i$ | $y$ | Prefix in A | Prefix in B |
|---|---|---|---|
| all | $x$ | 000111 | 00010111 |
| all in B only | $9x/8+11$ | — | 0011 ($b=0$) |
| $2\bmod3$ | $(4x+7)/3$ | 10010011 | 1001000111 |
| $1\bmod9$ | $(16x+22)/9$ | 0110010011 | 011001000111 |
| $16\bmod27$ | $(64x+70)/27$ | 010110010011 | 01011001000111 |
| $0\bmod3$ | $(8x+8)/3$ | 000110011 | 00011000111 |
| $34\bmod81$ | $(256x+226)/81$ | 01010110010011 | 0101011001000111 |
| $6\bmod9$ | $(32x+53)/9$ | 10010010011 | 1001001000111 |
| $4\bmod9$ | $(32x+26)/9$ | 01000110011 | 0100011000111 |
| all | $4x+21$ | 1000011 ($b=0$) | 1000010011 |

To exchange $x$ for a source with $8\nmid y$, discard precisely
the prefixes beginning with 000. In B the least remaining source is
always $9x/8+11$. In A the six conditional alternatives left are on
disjoint classes. Exactly $23$ of the $81$ classes of $i\bmod81$
need the full $4x+21$.

For **either** row, excluding all multiples of four leaves those
same six conditional alternatives and the universal $4x+21$.
Requiring an odd source leaves just two cheaper classes,
$2\bmod3$ and $6\bmod9$, so $4x+21$ is needed on $5/9$ of the
classes. The proportions are also relative natural densities for
each fixed $r$, since the binary conditions restrict $i$ modulo a
power of two.

The row thresholds give $z>x$ since $3^7>32\cdot2^6$ in A and
$3^9>128\cdot2^7$ in B, with increasing ratios thereafter.
In particular, every smaller source in $S$ merging by $z$
must have **at least two** positive returns through $z$. This last
statement allows the two arms to use different shortcut clocks.

## Bounding the possible prefixes

Take $y$ from the fiber up to the cutoff. Its trajectory stays in
the units modulo 3. The last two steps to $z$ must start at residue
26. Indeed the only possible immediate predecessors are $2z$ and
$(2z-1)/3$, both 13 modulo 27 since $3^4\mid4z+1$. Each has only
a doubling as inverse step. Neither immediate predecessor is in $S$.

Let $n$ be the value at the **first** visit to residue 26. Put
$n+1=2^\ell q$ with $q$ odd. The $\ell$ odd steps from $n$ stay
at residue 26, and the following two steps have parities $0,b$,
returning to $S$. Therefore $4z+1=3^{\ell+b}q$. Since $27\mid q$
and $3\nmid w$, write $q=3^k w$ with $k\ge3$. This gives

$$
 \ell=r+1-b-k,\qquad
 n+1=2^{1-b}(3/2)^k(a+1). \tag{1}
$$

For a prefix through first arrival at $n$, let $j,e$ count the
odd and even steps. The
[residue heights](../landing-dynamics-2026-12-12/GROWTH.md)
give $j-e\le2$ on every initial segment, because no step starts
at 26 or ends at 20. Also each input is at least 20. Every positive
integer below 20 reaches 1 while staying below 500, whereas
$z\ge(3^7-1)/4>500$. An even step thus multiplies the shifted
value $m+1$ by at most $11/21$, and an odd step by $3/2$.
Consequently

$$
 n+1\le \frac94(11/14)^e(y+1).
$$

In A the cutoff for $y$ is $32(a+1)-11$, and in B it is
$[128(a+1)-97]/3$. Thus (1) implies

$$
 27/8\le 2^{1-b}(3/2)^k < 96(11/14)^e.
$$

It follows that $k\le11$ and $e\le13$, independent of the length
$r$ of the original run.

## Exact finite calculation

Starting at residue 20, append parity $p$ by sending the current
residue $s$ to $14(3^p s+p)\bmod27$. Stop at the first positive
visit to 20 or 26. Keep prefixes ending at 26 with $e\le13$ and
$j\le e+2$ throughout. There are 8,489.

For a prefix of length $t=j+e$, write
$2^t(n+1)=3^j(y+1)+D$. Initially $D=0$.
An odd input multiplies $D$ by three, an even input adds $2^t$
using the length before the step. By (1) the only possible source is

$$
 y=\rho(a+1)-d,\qquad
 \rho=2^{t+1-b}(3/2)^k/3^j,\qquad d=1+D/3^j.
$$

For a cutoff $C(a+1)-H$ and row threshold $r\ge R$, discard
$\rho>C$ with $(\rho-C)2^R>d$. To test the remaining sources put
$a=(A+3^v i)/M$ as in the first table. The change in $y$ per unit of
$i$ has 3-adic valuation $k+v-j$. Thus membership in $20+27\mathbb Z_3$
depends only on

$$
 i\bmod 3^{\max(0,j+3-k-v)}.
$$

Test it by reducing the rational expression for $y$ to lowest terms,
requiring denominator prime to 3 and numerator congruent to 20 times
denominator modulo 27. This calculation can initially allow values of
$k$ with $r+1-b-k<0$ as an overestimate. Every surviving entry has
$k=3$, so $\ell=r-2-b\ge0$ in both rows. Now $n$ in (1) is an
integer, hence $y$ has denominator dividing $3^j$ before the ternary
test and is integral after it. The linear inequalities for positivity,
the cutoffs and minimality of $x$ hold throughout $a+1\ge2^R$.

Conversely, integrality of the endpoints enforces the prescribed
prefix. Reversing it from $n$, no factor of 3 in a reduced
denominator could later disappear. Every reversal therefore gives
an integer of the required parity, and all are positive. From $n$,
the following $\ell$ odd steps and $0,b$ reach $z$ by (1) and
$3^r w\equiv3\pmod4$. The residue tests exclude earlier returns
and reaching $z>2$ excludes passage through 1. This proves that
each listed path is a genuine first return.

Run `python3 -B check_fibers.py` for the
[exact enumeration](check_fibers.py).
