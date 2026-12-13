# How many ternary residues can a binary word reach?

Use $t$ shortcut steps and exactly $h$ odd inputs. Include all
binary words, temporarily ignoring first records. If the odd bits of
$w$ occur at $p_1<\cdots<p_h$ (zero based), put
$$
 C_w=\sum_{a=1}^h2^{p_a}3^{h-a},\qquad T_w(x)=(3^h x+C_w)/2^t.
$$
This numerator uses physical values, unlike [the shifted test](PADDING.md).
Write $U(h,t)$ for the number of distinct $C_w\bmod 3^h$.
Multiplication by $2^{-t}$ gives the same count of endpoint classes.
Write $H_2$ for binary entropy in bits.

**Fixed-count theorem.** As $t\to\infty$ with $h/t\to p\in[0,1]$,
$$
 \frac1t\log_2 U(h,t)\ \longrightarrow\
 \min\{H_2(p),p\log_2 3\}.
$$
Thus the smaller of the word count and the available ternary space
is attained on the exponential scale. This does **not** imply a
positive fraction of the available residues at the crossing.

[Leen, Theorem C and §6](https://doi.org/10.5281/zenodo.23268832)
gives the entropy dimension for geometric gaps. The same mechanism
works with independent fixed-length blocks. We give the finite-group
argument to spell out why variable powers of two, carries and
conditioning on an exact count cause no loss in the exponent.
See [the direct deduction for the odd clock](ODD_RATE.md) and
[the application to first records](RATE.md).

## Concatenation and separation

For two words $u,v$ with $h,q$ ones respectively,
$$
 C_{uv}=3^q C_u+2^{|u|}C_v.
$$
Choose one representative for each residue at each of two fixed
lengths. From the product residue modulo $3^{h+q}$, reduction modulo
$3^q$ identifies $v$ since 2 is a unit. Subtraction and division by
$3^q$ identify $u$. Thus $U(h+q,t+s)\ge U(h,t)U(q,s)$.
[ResidueProduct.lean](../../lean/Collatz/ResidueProduct.lean)
checks the identity and injections in `Collatz.ResidueProduct`
(`C_append`, `suffix_mod`, `prefix_mod`, `Code.product`, `Code.mul`).
As **integers** all $C_w$ at fixed counts and length are distinct.
The two-adic valuation gives $p_1$ and subtraction recovers the
rest successively. Also $0\le C_w<3^h2^t$.

## A reusable block lemma

Use entropy in **trits** until the end of this section. Select any
$M$ distinct words of the same $t,h$, with $h\ge1$. Draw independent
uniform words $W_j$ from this collection and form
$$
 Y=\sum_{j\ge0}(3^h/2^t)^j C_{W_j}/2^t.
$$
All computations are on finite residues. For $a$ digits modulo $3^a$
we only need $\lceil a/h\rceil$ summands, with the denominators
inverted in this ring. Write $H_a=H(Y\bmod3^a)$, $H_0=0$.

**Lemma.**
$$
 \lim H_a/a = D=\min(1,\log_3 M/h).
$$

**Proof.** Let $\Delta_a=H_{a+1}-H_a$. Conditioning additionally
on $W_0$ shows $\Delta_{a+h}\ge\Delta_a$. With that block given,
subtracting its translation and cancelling $3^h/2^t$ identifies the
lower $a$ tail digits and permutes the possibilities for the next
one. Each residue subsequence of the increments increases to a limit.
Their average $D$ is the limiting entropy per digit and
$H_{i+h}-H_i\le hD$ for every $i$. The claimed upper bounds follow
by counting digits and words.

Suppose $D$ is strictly below both bounds. Let $L=hn$, $N=tn$ and
$S_n$ be the first $n$ summands. Write $\beta=Y\bmod3^L=S_n\bmod3^L$
using least nonnegative representatives. Put
$$
 X=2^N(S_n-\beta)/3^L,\qquad
 X+Y'=2^N(Y-\beta)/3^L
$$
where $Y'$ is an independent copy of $Y$. The integer $2^N S_n$
is the numerator for the concatenation in reverse block order.
The $M^n$ possibilities are distinct even modulo $3^{L+N}$ by the
size bound above. Consequently, writing $H_N(Z\mid B)$ for
conditional entropy modulo $3^N$,
$$
 H_N(X\mid\beta)=n\log_3 M-H_L,\quad
 H_N(X+Y'\mid\beta)=H_{L+N}-H_L.
$$
The first is bounded below by a positive multiple of $n$, while
the second differs from $H_N$ by $o(n)$.

Read digits from low to high. The chain rule gives at least $c n$
positions $i<N$ where the mean entropy of the next $X$ digit given
$\beta$ and its lower digits is at least some fixed $\epsilon>0$.
Discard the last $h-1$ positions and choose one residue class of
$i\bmod h$ retaining a positive proportion. Take the corresponding
disjoint blocks of $h$ digits and fill the gaps by single digits.

At any block, conditioning on $\beta$ and **both** lower prefixes
gives a lower bound for the entropy of the sum block conditional on
$\beta$ and lower sum digits. The carry is then fixed. The two
conditional laws are independent, so we have a translated convolution
on a cyclic group. Its entropy is at least that of the $Y'$ block
by concavity.

On every selected block there is a positive probability, bounded
away from zero independently of $n,i$, that the lowest $X$ digit
has conditional entropy at least $\epsilon/2$. Independently the
conditional $Y'$ block entropy is at most $h(1+D)/2$ with probability
bounded below, since its mean is at most $hD$. On this pair of events
the gain is uniformly positive. Indeed equality in the concavity
bound would make the second law invariant under the difference of
two support points of the first law differing modulo 3. This unit
generates the entire cyclic group of order $3^h$, forcing uniformity.
The two entropy inequalities define a compact set of pairs of laws,
so strict gain has a positive minimum. Summing by the chain rule gives
$H_N(X+Y'\mid\beta)\ge H_N+c'n$ for some $c'>0$, a contradiction.
This proves the lemma.

## From blocks to every sequence of counts

With all $M=\binom th$ words, the support of $Y\bmod3^{hn}$ has size
at most $U(nh,nt)$ since the common denominator is invertible. Thus
$$
 \liminf_{n\to\infty}\frac{\log_2 U(nh,nt)}{nt}
 \ge\min\{t^{-1}\log_2\binom th,(h/t)\log_2 3\}.
$$
For any desired interior proportion $p$ choose blocks with $h/t$
arbitrarily close to $p$ and $t$ arbitrarily large. In a target of
length $T$ and weight $H$, fit
$\min(\lfloor H/h\rfloor,\lfloor(T-H)/(t-h)\rfloor)$ such blocks
and append one fixed filler of the remaining counts. Concatenation
preserves separation. The occupied fraction tends to
$\min(p/(h/t),(1-p)/(1-h/t))$, arbitrarily near one. Stirling's
formula gives the lower bound. The upper bound is immediate from
$U(H,T)\le\min(\binom TH,3^H)$ and also handles $p=0,1$.

Only the indicated algebraic part is formalized in Lean.
