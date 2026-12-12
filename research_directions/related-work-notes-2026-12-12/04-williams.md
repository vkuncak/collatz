# 4. Williams's coordinates and the landing map

Jennifer Williams, [*A Coordinate System for Collatz Dynamics*](https://arxiv.org/abs/2607.01718v1),
2 July 2026. Numbering refers to [v1](https://arxiv.org/pdf/2607.01718v1).

**Does moving to three dimensions help?** The coordinates separate a
predictable odd run from the change of row that follows it. This is
useful for computing returns and tracking powers of three. The three
integers encode one state bijectively. There are no extra independent
directions in which an actual trajectory can move. In particular the
row index stays constant during an ascent and may grow at the boundary.
A descent argument still needs information across boundaries.

## Two coordinates within each skeleton

Write $C$ for Williams's ordinary map and $T$ for our shortcut map.
For an odd positive integer $n$ the coordinates are

$$
n+1=\lambda 2^a3^b,\qquad
a=v_2(n+1)\ge1,\quad b=v_3(n+1),\quad \gcd(\lambda,6)=1 .
$$

The family, or skeleton, has label $\lambda$. Its row has index
$k=a+b$. For $0\le i\le a$ the exact shortcut formula is

$$
 T^i n+1=\lambda2^{a-i}3^{b+i}.
$$

At $i=a$ the value is even. Williams draws the odd part of this
calculation as $(a,b)\mapsto(a-1,b+1)$ for $a\ge2$. Under $C$ one
also sees the intermediate even numbers. The full row consists of

$$
E_b=2(\lambda 2^{k-b}3^b-1)\quad(0\le b\le k),\qquad
O_b=\lambda 2^{k-b}3^b-1\quad(0\le b<k)
$$

in order $E_0,O_0,E_1,O_1,\ldots,E_k$. Indeed $C(E_b)=O_b$ for
$b<k$ and $C(O_b)=E_{b+1}$. No odd predecessor of $E_0$ exists
since $E_0\not\equiv1\bmod3$. The successor of $E_k$ is even.
This proves maximal alternation, including the singleton when $k=0$.
Factoring $n+1$ at odd points and $n/2+1$ at even points gives the
inverse and proves the partition in Theorem 2.13.

The odd-run calculation is older. [Simons and de Weger (2005),
§2.1, p. 56](https://www.impan.pl/shop/publication/transaction/download/product/82263?download.pdf#page=6)
write the successive extrema as $2^{k_i}a_i-1$ and
$3^{k_i}a_i-1=2^{\ell_i}x_{i+1}$. Take $k_i=a$ and $a_i=\lambda3^b$.
See also [Hercher, Lemma 8](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=5) for a general odd prefix.
Williams explicitly claims the synthesis in §1.2. The complete triangle
partition and its row labels are the useful organizational contribution.

## The exact map from one odd run to the next

For any starting odd point of the row put

$$
z=\lambda3^k-1,\qquad h=v_2(z),\qquad u=z/2^h.
$$

The next odd input after the run is $u$. It takes $a+h$ shortcut steps
or $2a+h$ ordinary steps. Recover its coordinates by setting

$$
a'=v_2(z+2^h)-h,\quad b'=v_3(z+2^h),\quad
\lambda'=\frac{z+2^h}{2^{a'+h}3^{b'}} .
$$

Thus the pair $(\lambda,k)$ suffices for the destination. The starting
position still matters for the clock. The label $\lambda$ alone cannot
determine the destination. For instance, from 5 the next odd point is
1, and from 17 it is 13. Both starts lie in $L_1$, while the outputs
have labels 1 and 7. Even strictly above 1 a boundary can stay in the
same skeleton, as $53\to160\to80\to40\to20\to10\to5$ shows.
The wording “different skeleton” in §3.2 is too strong. Also at
$v_2(3n+1)=1$ the odd-to-odd map has its largest multiplier, so the
interior expands. This reverses the contraction claim in §1.3.4.

For a useful partial description of the boundary, $b'=0$ exactly
when $h$ is odd. For even $h$ put $t=1+v_3(h/2)$. Lifting the exponent
gives $v_3(2^h-1)=t$ since $4-1=3$. As
$z+2^h=\lambda3^k+(2^h-1)$, we have $b'=\min(k,t)$ for $k\ne t$
and $b'\ge k$ in the tie case. The sum in the tie case can have
extra factors of three.

Both the row index and the label admit arbitrarily large increases.

* Let $A\equiv1\bmod6$, $A\ge7$, $u=2^A-1$ and $n=(4u-1)/3$.
  Then $3n+1=4u$ and $n+1=2(2^{A+1}-1)/3$ has valuations $1,0$,
  since $3\nmid(A+1)$. A boundary step goes from row 1 to row $A$.
* For odd $k\ge3$, start at $n=2\cdot3^{k-1}-1$ in $L_1$.
  We have $h=1$, and $u+1=(3^k+1)/2$ has valuations $1,0$.
  Thus $\lambda'=(3^k+1)/4$ is unbounded.

## A practical connection to the section $20\bmod27$

Let $S=20+27\mathbb Z_{\ge0}$ and write $x=27i+20$.
We reserve $k$ for the row. The [landing map](../landing-dynamics-2026-12-12/README.md)
stops at the next visit to $S$ or at 1. At an actual return
$L(x)=27F(i)+20$.

**A full row contains at most one member of $S$.** For an even
entry $E_b$ in $S$ we need $E_b/2+1\equiv11\bmod27$. Hence $b=0$
and $\lambda2^k\equiv11\bmod27$. For an odd entry $O_b$ we need
$O_b+1\equiv21\bmod27$, so $b=1$, $k\ge2$ and
$\lambda2^{k-1}\equiv7\bmod9$. These tests are incompatible since
they require $\lambda2^k$ to be 2 and 5 modulo 9 respectively.
The shortcut skips only outputs of the form $3n+1$, all congruent
to 1 modulo 3, so skips no visits to $S$.

For any fixed $\lambda$, exactly four classes of $k\bmod18$ for
$k\ge2$ are marked, since 2 has orders 18 and 6 modulo 27 and 9.
For $\lambda=1$ these are $k\equiv13\bmod18$ or $k\equiv5\bmod6$.
In particular the even rows studied in the prime-free theorem contain
no member of our section.

**Direct return for $k\ge3$.** If $x$ is odd its initial word is
$1^{k-1}$, and if it is even the word is $0\,1^k$. Both end at
$z=\lambda3^k-1\equiv26\bmod27$, which is even. One halving reaches
residue 13 and either next step reaches 20. No earlier return is
possible by the row test and no state here reaches 1. Let $s$ be the
parity of $z/2$, equivalently the bit with $\lambda3^{k+s}\equiv1\bmod4$.
Then

$$
4L(x)+1=\lambda3^{k+s},\qquad
F(i)=\frac{\lambda3^{k+s-3}-3}{4},\qquad
v_3(4F(i)+3)=k+s-3.
$$

The gap is $k+1$ for odd $x$ and $k+3$ for even $x$. The hypothesis
amounts to $i\equiv1\bmod4$ in the odd case and $i\equiv14\bmod16$
in the even case. These disjoint progressions have total density
$5/16$ among indices. For example, $i=1$ gives $x=47$, $\lambda=1$,
$k=5$, $s=1$, $L(x)=182$ and $F(1)=6$. The preserved factor is
the unit part of **$4F(i)+3$**. The next Williams label instead uses
$L(x)+1$ or $L(x)/2+1$, so iteration does not keep this unit fixed.

## A lower bound for a ternary bias in the image

Here is a consequence extending beyond the two progressions. In the
[limiting law of starts](../landing-dynamics-2026-12-12/LAW.md),
choose $i$ uniformly from $0,\ldots,X-1$ and let $X\to\infty$.
For every fixed $j\ge1$,

$$
\Pr(3^j\mid4F(i)+3)\ \ge\
\frac{69855}{69056}\,2^{-j}.
$$

Already for $j=1$ the lower bound exceeds one half. Uniform output
residues would give $3^{-j}$. This is a statement about the fraction
of **inputs** satisfying the test. No distribution along a single
orbit or fraction of distinct outputs is being assumed.

To prove it, consider the fair parity process on unit residues modulo
27 before the first positive return to 20. For the chance to reach
26 first put $h(26)=1$, $h(20)=0$ and at other units solve

$$
2h(u)=h(14u)+h(14(3u+1))
$$

with arguments taken modulo 27. Halvings alone reach 20 within 18
steps, so absorption is almost sure and the solution is unique.
The [checker](check.py) verifies the rational solution. From the
initial 20 the probability of entering 26 is
$p=(h(10)+h(17))/2=23285/34528$.

At that entry let the state be $v$, with $e=v_3(v+1)\ge3$.
The remaining letters are $1^R0s$ where $R=v_2(v+1)$ and $s$ is
the last parity. Exactly as above,

$$
4L(x)+1=3^{R+s}(v+1)/2^R,\qquad
v_3(4F(i)+3)=e-3+R+s .
$$

After any fixed entry prefix the remaining parity bits are fair in
the limiting law. Hence $\Pr(R\ge j)=2^{-j}$, and $s$ is an
independent fair bit. The event $R+s\ge j$ suffices regardless of any
dependence involving $e$. Its probability is $3\cdot2^{-j}/2$.
Multiplying by $p$ proves the assertion. For existence of the limit,
on each fixed return word the ternary condition is a union of residue
classes by the affine formula. The word-length tail tends to zero,
and the two terminal indices have zero density.

## Two of the paper's open questions

**Why 3?** Section 7, question 2, asks for coordinates for the odd
rule $(pn+1)/2$. For any odd prime $p$ set $Z(n)=(p-2)n+1$. Then

$$
Z((pn+1)/2)=pZ(n)/2 .
$$

For odd $n$ write $Z(n)=\lambda2^ap^b$, $\gcd(\lambda,2p)=1$.
The very same diagonal step works when $a\ge2$. At $a=1$ the
successor is even. An entire row is admissible exactly when
$\lambda 2^{a+b}\equiv1\bmod(p-2)$, since $p\equiv2\bmod(p-2)$.
Indeed this is exactly the condition that
$n=(\lambda2^ap^b-1)/(p-2)$ be integral. Thus 3 makes this
congruence vacuous. The coordinate change by itself also works for
maps with different global behavior.

**Reaching label 1.** Every positive member of the principal triangle
lies on the forward path from $2(2^k-1)$ in its row. Thus a proof that
every orbit reaches this triangle, together with convergence of all
Mersenne starts $2^k-1$ for $k\ge1$, would prove Collatz. Reaching the
triangle alone leaves the Mersenne problem. The [earlier comparison](../affine-coalescence-2026-12-12/README.md)
shows that for a density-one set of exponents $k$ the trajectory of
$2^k-1$ meets that of $2^{k-1}-1$. Individual exceptions remain open. The [companion note](04-crowns.md) bounds how soon
a typical start could reach the principal triangle and checks the
prime claims and the two definitions of a crown visit.
