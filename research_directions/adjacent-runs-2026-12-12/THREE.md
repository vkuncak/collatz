# Three initial halvings force a long run

Use $T(n)=n/2$ on evens and $(3n+1)/2$ on odds. Write $S=20+27\mathbb N$,
and let $L$ denote the next positive-time visit to $S$ or 1. Suppose
$x$ is the **least nonconverging member of $S$** and $v_2(x)=3$.
Write $x=8u$. Then $u$ is odd, $u\equiv16\pmod{27}$ and $u\ge43$.

## Two possibilities for the first return

Exactly one of the following rows must apply. A word records the
parities of the inputs, with 1 for odd. In each row let
$a+1=2^r w$ with $w$ odd and $E=3^r w$.

| Row | Steps from $u$ to $a$ | $a$ | $a\bmod27$ | Required length | Necessary binary class |
|---|---|---|---:|---|---|
| A | empty | $u$ | 16 | $r\ge6$ | $u\equiv63\pmod{64}$ |
| B | $10$ | $(3u+1)/4$ | 19 | $r\ge7$ | $u\equiv169\pmod{512}$ |

In **both** rows $E\equiv3\pmod4$ and

$$
 L(x)=z_0=\frac{3^{r+1}w-1}{4},\qquad v_3(4z_0+1)=r+1.
$$

The word from $a$ to $z_0$ is $1^r01$. The two binary classes,
together with the condition on $E$, have relative natural density
$9/512$ among $x\in S$ with $v_2(x)=3$. Indeed the classes have
relative densities $1/32$ and $1/256$ among odd $u$. For each
exact $r$ the two possible odd residues of $w$ modulo 4 occur
equally often, since the coefficient of $u$ in $u+1$ or $3u+5$
is odd. The tail with $r$ above a growing cutoff has density tending
to zero. The modulus 27 is coprime to every binary modulus.

## Proof of the split

A smaller positive member of $S$ cannot have any common future
with $x$. We use the adjacent-run identity at several different
positions. For $b+1=2^s d$ with $d$ odd put $D=3^s d$.
After $s$ odd steps $b$ reaches $D-1$.

* If $D\equiv3\pmod4$, then $b$ and $2b+1$ both reach
  $(3D-1)/4$ by the words $1^s01$ and $1^{s+1}00$.
  This works even for $s=0$.
* If $D\equiv1\pmod4$ and $s\ge1$, then $b$ and $(b-1)/2$
  both reach $(D-1)/4$ by $1^s00$ and $1^{s-1}01$.

First try $a=u$. If $a\equiv1\pmod4$, move two steps by $10$
to $a=(3u+1)/4$. Whenever $a\equiv3\pmod4$ in either trial,
$r\ge2$. The case $E\equiv1\pmod4$ is impossible. Indeed
$P=3u-1\in S$ is smaller than $x$. In A two halvings give
$(3u-1)/4=T((u-1)/2)$. In B the first halving gives
$(3u-1)/2=2a-1$, from which three steps give
$(3a-1)/4=T((a-1)/2)$. Either path gives a merger by the
second identity.

Thus $E\equiv3\pmod4$. The residues from $a$ first go through
$11,17$ in A or $2,17$ in B. Further odd steps stay at 26
once they reach it. The final $01$ goes from 17 through 22 to
20 when $r=2$, or from 26 through 13 to 20 when $r\ge3$.
The preceding halvings from $x$ visit $10,5,16$, and the two
extra steps in B visit $11,19$. Hence the displayed $z_0$ is the
first return. Also $3\nmid w$ since $a+1\equiv2\pmod3$.
Minimality implies

$$
 8u\le z_0=\frac34(3/2)^r(a+1)-\frac14.
$$

At $r=5$ in A or $r=6$ in B the right side is already less than
$8u$ for $u\ge43$. This proves the claimed thresholds.

It remains to exclude failure of both trials, when $u$ starts
with $10$ and $v=(3u+1)/4\not\equiv3\pmod4$.

**If $v$ is even**, the prefix is $100$. Apply the identities
at $b=v/2=(3u+1)/8$. The right partner $2b+1$ itself lies in
$S$ below $x$. For an odd $b$ the left partner $(b-1)/2$ is
reached from $(u-3)/2\in S$ below $x$, since the latter has
image $2b-2$. The only remaining case is $4\mid b$, when
$n=b/4=(3u+1)/32$ is a unit modulo 3. The
[unit merger bound](../sparse-descent-2026-12-12/inverse/README.md)
gives a source in $S$ at most $48n+26<8u$.

**If $v\equiv1\pmod4$**, the prefix is $1010$. Use the identities
at $b=(3v+1)/4=(9u+7)/16$. The smaller source
$4T(2b+1)=(27u+53)/4$ belongs to $S$ and covers the right
partner. For $b\equiv3\pmod4$, the same $P$ as above reaches
$2b-1$ since $P/2=2v-1$ and $T^2(2v-1)=(3v-1)/2=2b-1$.
Three more steps give $T((b-1)/2)$, covering the left partner. The remaining cases are $b\equiv0\pmod4$ or
$b\equiv5\pmod8$, giving prefixes $101000$ or $1010100$.
For the latter case we used $s=1$ and $3(b+1)/2\equiv1\pmod4$.

Each completion below gives a source $y\in S$, $0<y<x$, by
following the word from $u$ and then applying the listed inverse
steps in order. Here $E$ in an inverse word means doubling and
$O$ means $n\mapsto(2n-1)/3$.

| Word from $u$ | Inverse word | $y$ |
|---|---|---|
| 1010000 | OOEEE | $(u-17)/4$ |
| 1010001 | EEOOE | $(3u+5)/4$ |
| 101010000 | O | $(9u-73)/256$ |
| 101010001 | EEOOEOE | $(3u+5)/4$ |
| 10101001 | EEEE | $(81u+239)/16$ |

The identities follow by substitution. For each row the parity
word fixes one binary class of $u$ modulo two to the word length.
Intersecting with $u\equiv16\pmod{27}$ gives one progression.
The [checker](check_three.py) verifies both paths on its first
two terms. The input stride absorbs every forward division by 2
and the forward odd count covers all inverse divisions by 3.
Thus all parities and required divisibilities persist, and the
affine identities hold on the entire progression. This finishes
the split.

## Convergence of neighboring values

Define the integers

$$
 z_k=\frac{3^{r+1-2k}w-1}{4},\qquad
 -1\le k\le\left\lfloor\frac{r+1}{2}\right\rfloor.
$$

They satisfy $z_{k-1}=9z_k+2$. Every **positive** $z_k$ with
$k\ge1$ converges. In row A, $z_{-1}=9z_0+2$ converges as well.
Thus $z_0$ is an exceptional value in a family with an arbitrarily
long lower segment as the run length grows.

For $k=1$ put $c=(a+1)/4-1$. Then $1^{r-2}01$ takes $c$ to
$z_1$, since $3^{r-2}w\equiv3\pmod4$. The sources $2c=(u-3)/2$
in A and $32c=8(a-3)=6u-22$ in B lie in $S$ below $x$.

For $k\ge2$ with $2k+1\le r$ use the source

$$
 P_k=16\left(9\cdot 2^{r-2k-1}w-1\right).
$$

Indeed $2^{r-2k-1}w=(a+1)/2^{2k+1}\equiv1\pmod3$,
so $P_k\equiv20\pmod{27}$. Also
$P_k\le(9/2)(a+1)-16<x$. Four halvings, $r-2k-1$
odd steps and two halvings give $z_k$.

For the last $k=\lfloor(r+1)/2\rfloor$, we have $z_k<3w/4$.
Any positive $n$ merges with a member of $S$ at most $72n+50$.
Indeed apply the unit bound to $T$ of the odd part of $n$,
which is coprime to 3. Here $72z_k+50<54w+50<x$ since
$x\ge8(2^r w-1)$ and $r\ge6$. If $z_k=0$ there is no positive
claim at that endpoint.

Finally in A, $6u+5=T(4u+3)$ belongs to $S$ below $x$.
Starting at $4u+3=2^{r+2}w-1$, the word $1^{r+2}01$ gives
$z_{-1}$. This proves all the convergence assertions.

## Limitation of bounded comparisons

Even with fixed row and admissible $r$, the split conditions
alone allow arbitrarily long delays in comparing $z_0$ with
**all** the stated companions. For any deadline $d$, choose
$w$ so that $z_0\equiv-1\pmod{2^d}$. This requires
$3^{r+1}w\equiv-3\pmod{2^{d+2}}$, which fixes an odd class and
ensures $E\equiv3\pmod4$. The row requirement is
$2^r w\equiv17\pmod{27}$ in A or
$2^{r+2}w\equiv53\pmod{81}$ in B. Both are compatible by CRT.

On the resulting progression the first $d$ steps of $z_0$ are
odd. For a lower companion $z_k$, equality after clocks
$i,j\le d$ cannot hold identically on any fixed parity class.
The slopes in $z_0$ would require
$3^i/2^i=3^{o-2k}/2^j$ with $o\le j$, forcing $i=j$ and then
$o=i+2k>j$. For the upper companion in A, evaluate the two
affine formulas at $z_0=-1$. The first stays at $-1$ and the
second starts at $-7$ and cycles through $-10,-5,-7$, since its
first $d$ parities agree with those at $-7$. Thus each pair of
clocks and words excludes at most one input. Infinitely many
positive inputs survive this finite comparison. This concerns
the split conditions alone and makes no assertion of actual
nonconvergence.
