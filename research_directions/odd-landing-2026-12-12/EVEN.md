# A bounded odd source for a nondecreasing first landing

Use $T(v)=v/2$ on even inputs and $(3v+1)/2$ on odd inputs.
Write $S=20+27\mathbb N_0$, $L$ for the first positive visit to
$S$ or 1, and $F(k)=\lfloor L(27k+20)/27\rfloor$.

**Theorem.** Suppose $x=27k+20$ is even and $L(x)\ge x$. There
is an odd $y\in S$ with $L(y)=L(x)$ and
$$
 y\le144x+245.
$$
If $4\mid x$ we can take $y\le24x+53$. Thus every positive
even $k$ either satisfies $F(k)<k$ or has an odd $j$ with
$F(j)=F(k)$ and
$$
 j\le
 \begin{cases}
  144k+115 & k\equiv2\pmod4,\\
  24k+19   & k\equiv0\pmod4.
 \end{cases}
$$

The second bound was [sharp even when twice an odd number was
allowed](../three-halvings-2026-12-12/TWO_SHARP.md). The proof below
makes the replacement odd without multiplying the costs.

## The path must reach residue 26

Use the [residue heights](../landing-dynamics-2026-12-12/GROWTH.md)
in multiplicative form. For each positive $v$ prime to 3 define
$P(v)$ by its residue modulo 27.

| $P$ | Residues |
|---:|---|
| 27 | 1, 7, 10, 16, 19, 25 |
| 18 | 2, 5, 11, 14, 20, 23 |
| 12 | 4, 8, 13, 17, 22 |
| 8 | 26 |

If $v$ is outside residue 26 and $Tv$ outside residue 20, then
$$
 P(Tv)(Tv+1)\le P(v)(v+1).
$$
Indeed $Tv+1$ is $3(v+1)/2$ on odd inputs and at most
$2(v+1)/3$ on positive even inputs. The table absorbs these
factors in every allowed case. The [checker](check_odd_source.py)
verifies all transitions.

Begin at $x/2\equiv10\pmod{27}$ and use the inequality up to
the first visit to 26 or just before the return to 20. Hitting
1 is impossible here. If no 26 occurs, neither can 13, which
requires an even step from 26. Hence the last two steps must be
$8\to4\to20$ or $17\to22\to20$ in residues. Let $v$ be the input
to these steps. It is at least 8, so
$$
 v+1\le\frac98(x+2),\qquad
 L(x)+1=\frac{3v+6}{4}\le\frac56(v+1)
 \le\frac{15}{16}(x+2)<x+1
$$
since $x\ge20$. This contradiction proves the claim.

Write $n$ for the first value in residue 26. At any $v$ on the
path from $x/2$ to $n$ inclusive, put $B(v)=P(v)(v+1)/8$. Then
$$
 n+1=B(n)\le B(v)\le B(x/2)=\frac{27}{16}(x+2).
$$
Writing $n+1=2^s d$ with $d$ odd, the next $s$ steps are odd,
staying at 26. One even step visits 13, and either parity returns
to 20. Put $D=3^s d$.

## Three possibilities modulo 81

We show that there is an odd source $y\in S$ with $L(y)=L(x)$ and
$$
 y+43\le\frac{256}{3}B(v) \tag{1}
$$
at every **earlier** point $v$ from $x/2$ through the predecessor
of $n$. Taking $v=x/2$ proves $y\le144x+245$.

Use inverse letters $E(z)=2z$ and $O(z)=(2z-1)/3$. For any positive
$b\equiv53\pmod{81}$ the word $E^6O$ gives the odd member
$y=(128b-1)/3$ of $S$. Starting from 26 the inverse residues are
$25,23,19,11,22,17,20$. Thus there is no intervening stop.

* **$n\equiv53\pmod{81}$.** Use $b=n$. Here
  $y+43=128(n+1)/3$, half the general bound from $B(n)$.
* **$n\equiv26\pmod{81}$.** If $D\equiv3\pmod4$, set $b=2n+1$.
  If $D\equiv1\pmod4$ and $s\ge1$, set $b=(n-1)/2$. Both choices
  give $b\equiv53\pmod{81}$. The
  [adjacent-run identities](../adjacent-runs-2026-12-12/README.md)
  show that $b$ and $n$ meet at the end of the two steps after
  their respective odd runs. Both start at residue 26, so these
  are precisely the required first landings from $y$ and $x$.
  Now $y+43=128(b+1)/3\le256(n+1)/3$.
  The remaining case $D\equiv1\pmod4$, $s=0$ has $L(x)=n/4<x$.
* **$n\equiv80\pmod{81}$.** An odd step first entering 26 must
  start at 8 or 17, giving 53 or 26 modulo 81 respectively.
  Thus the predecessor is $2n\equiv25\pmod{27}$. It satisfies
  $27(2n+1)\le27(x/2+1)$, so $4n\le x$. If $n$ were even, then
  $L(x)\le(3n+2)/4<x$. Hence $p=Tn\equiv-1\pmod{243}$. Apply
  $E^6OEEO$ from $p$. The inverse residues after the six doublings
  are $11,22,17,20$. This gives the odd member
  $y=(1024p-11)/9=(512n+167)/3$ of $S$, reaching $p$ without an
  earlier stop. Finally
  $y+43=(512n+296)/3\le256 B(2n)/3$, which proves (1).

## The sharper bound for multiples of four

Use strong induction on $x$ restricted to $4\mid x$ and $L(x)\ge x$.

* If $16\mid x$, then $v=x/16\equiv8\pmod{27}$ precedes $n$.
  Since $B(v)=3(v+1)/2$, (1) gives $y\le8x+85\le24x+53$.
* If $x=4u$ with $u$ odd, the first step from $u$ visits 8.
  Another odd step would give $n\equiv53\pmod{81}$. Then
  $y+43=128(n+1)/3\le128B(u)/3=24(x+4)$, as required.
  Otherwise the next step visits 4. An odd step from there
  would land without reaching 26, already ruled out. Another
  halving gives $v=(3x+4)/32\equiv2\pmod{27}$ and
  $B(v)=9(v+1)/4$, so (1) gives $y\le18x+173\le24x+53$.
* If $x=8u$ with $u$ odd, use the
  [three-halving comparison](../three-halvings-2026-12-12/RANK.md)
  at $u$. On its right-neighbor branch we already have the odd
  source $4x+21$. On the left-neighbor branch with at least two
  initial odd steps from $u$, the source $p=3u-1$ is divisible
  by four and $L(p)=L(x)\ge x>p$. Apply the induction hypothesis
  at $p$. On the remaining left-neighbor branch the third step
  from $u$ gives $v=(3x+8)/64\equiv23\pmod{27}$ before reaching
  26. Now $B(v)=9(v+1)/4$, so (1) gives
  $y\le9x+173\le24x+53$.

Run `python3 -B check_odd_source.py` for the finite residue checks
and numerical examples.
