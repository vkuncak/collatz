# A test at the actual starting exponent

The [window obstruction](WINDOW.md) rules out a linear window that
serves every prescribed word. We now average over choices of the word
while **keeping the initial length $m$ fixed**, including $m=0$.
Increasing the number of possible positions for each fall gives a
fourth moment test with an exponentially decreasing mean.

## Statements

Set $b=516$, $Q=2^{bn}$ and $K=2^{3n+2}$, where $n\ge1$.
In each block choose one even input in positions $2,\ldots,513$,
with all other inputs odd. For $0\le j<n$ define

$$
 D_{j,i}=-2^{bj+i}3^{-515j-i}\pmod Q,\qquad
 S=\left\{\sum_{j=0}^{n-1}D_{j,i_j}\bmod Q\right\}.
$$

The [parity argument](DENSITY.md#1-a-family-of-actual-parity-words)
applies without a fixed first position. For an integer multiplier $a$,
call the residues $aS$ **covering** when they meet every open arc
of length $2Q/K$ on the circle of circumference $Q$.
With $a=3^{-m}\bmod Q$ the particular arc we need is

$$
 (2Q/K,4Q/K)=(2^{513n-1},2^{513n}).
$$

If it contains $z\in aS$, set $x=2^m z-1$. There are $m+515n$ odd
inputs in $m+516n$ steps, and $x$ has $m+513n$ bits. The [Lean bound
`wide`](../../lean/Collatz/Coordinated.lean) gives, for $0\le m\le100n$,

$$
 T^{m+516n}(x)>x^{149/94},\qquad
 \frac{149}{94}=\frac{317}{200}+\frac{1}{9400}.
$$

The price of more freedom is a smaller fixed gain than for the
twenty-step version. Either bound would solve the excursion question
if the required hits were available for unbounded $n$.

Write $e_Q(z)=\exp(2\pi i z/Q)$ and

$$
 U_j(h,a)=\frac1{512}\sum_{i=2}^{513}e_Q(haD_{j,i}),\qquad
 P(h,a)=\prod_{j=0}^{n-1}U_j(h,a),\qquad
 C(a)=81K^3\sum_{h=1}^{K-1}|P(h,a)|^4.
$$

1. **Certificate.** $C(a)<1$ implies covering. If covering fails,
   some $1\le h<K$ has $|P(h,a)|\ge1/(3K)$. At that same frequency
   more than $n/4-1$ rows have $|U_j(h,a)|>1/16$.
2. **Full period estimate.** The fraction of exponents $m$ in a
   period of length $Q/4$ with $C(3^{-m})\ge1$ is at most
   $2^{21-5n}$. This bounds even the failure of the sufficient test.
3. **Finite result at the desired exponent.** $S$ is covering for
   $1\le n\le6$, with no preliminary climb. For $3\le n\le6$ we
   certify this with $C(1)<1$. For $n=1,2$ we sort points directly.

The third statement is a reproducible integer computation. Neither
the full period estimate nor the computation proves infinitely many
hits with $m\le100n$.

## 1. A finite trigonometric test for every translate

Here is a direct minorant argument, in the spirit of trigonometric
polynomial bounds for interval discrepancy. We give the construction
and constants since the number of harmonics matters. Put $s=\pi/K$,
$g_j=\sin(js)$ for $1\le j<K$ and zero otherwise. Define

$$
 G(\theta)=(\cos\theta-\cos(2s))
             \left|\sum_jg_j e^{ij\theta}\right|^2 .
$$

It is nonpositive outside the open arc $|\theta|<2s$ modulo $2\pi$.
Its degree is at most $K-1$. Write $c_h$ for its coefficient at $h$
and $\delta=\cos s-\cos(2s)>0$. Using
$(g_{j-1}+g_{j+1})/2=\cos(s)g_j$ in the interior, with residual
$\sin(s)/2$ only at $j=0,K$, gives

$$
 c_0=\delta K/2,\qquad
 c_h=\delta\sum_jg_j g_{j-h}+\tfrac12\sin(s)\sin(hs)
 \quad(1\le h<K).
$$

Indeed $\sum_j g_j^2=K/2$ by summing the cosines of $2js$.
Cauchy–Schwarz bounds the autocorrelation by $K/2$. Also
$\delta=2\sin(3s/2)\sin(s/2)\ge 2\sin(s)/K$.
Thus $0\le c_h\le3c_0/2$ and $c_{-h}=c_h$.

For any center, average $G$ on the angles $2\pi aR/Q$ relative
to that center over all words $R$. The average of the character at
frequency $h$ factors as $P(h,a)$ times a phase of modulus one.
Consequently the average of $G$ is at least

$$
 c_0\left(1-3\sum_{h=1}^{K-1}|P(h,a)|\right).
$$

Hölder bounds the fourth power of the subtracted term by $C(a)$.
A positive average forces a point strictly inside the arc.
Conversely a missed arc requires $\sum_h|P(h,a)|\ge1/3$, giving the
claimed frequency. If $r$ rows there have amplitude at most $1/16$,
then $2^{-4r}\ge1/(3K)>2^{-3n-4}$, giving $n-r>n/4-1$.
This last obstruction uses just one common frequency across many rows.

## 2. A fourth moment from the binary digits

For $d_i=2^i3^{-i}$ modulo $2^b$, unordered sums $d_i+d_l$ with
$2\le i,l\le b-3$ are distinct, allowing repetitions. To see this,
a pair with $i<l$ has valuation $i$, and an equal off-diagonal pair
therefore has the same first index and then the same second. Diagonal
sums $2d_i$ have distinct valuations $i+1$. A collision of a diagonal
with an off-diagonal would require the latter's first index to be
$i+1$. Since $2d_i-d_{i+1}=4d_i/3$, the second must be $i+2$.
But $2d_i-d_{i+1}-d_{i+2}=8d_i/9$ has valuation $i+3<b$ whenever
$i+2\le b-3$. This proves distinctness. The argument applies to a
shorter prefix of the indices with the corresponding smaller modulus.

Choose $a$ uniformly modulo $Q$. For odd $h$, reveal the digits of
$a$ from low to high, $b$ bits at a time. Row $j=n-1$ depends only
on the first $b$ bits. For each successive row in reverse order, the
newly revealed digit $t$ contributes phases $e_{2^b}(t u d_i)$
for a common odd $u$, with all earlier digits contributing fixed
unit phases. In the conditional fourth moment only equal pair sums
survive orthogonality. With $D=512$ there are at most $2D^2$ ordered
solutions. Hence the conditional bound is

$$
 A=2/D^2=2^{-17}.
$$

Iterating gives $\mathbb E_a |P(h,a)|^4\le A^n$.

For $v=v_2(h)$, the row with $\ell$ blocks remaining, including
itself, uses $b\ell-v$ bits, or no bits if this is nonpositive.
When $0<v<17$ the first revealed row has $b-v$ bits. Keep only
$i\le b-v-3$ there, maintaining normalization by 512. Its fourth
moment is still bounded by $A$ and the discarded amplitude is at
most $v/512$. By the triangle inequality for the fourth norm this
row costs at most $(A^{1/4}+v/512)^4\le16A$. The other rows still
use $b$ fresh bits each. Thus for $0\le v<17$ the bound $16A^n$
suffices. For $v\ge17$ discard the first $\lceil v/b\rceil$ rows
in reverse order by bounding their amplitudes by one. Expose their
bits before continuing. This gives $A^{n-\lceil v/b\rceil}$.

Among $1\le h<K$ the proportion relative to $K$ with valuation $v$
is at most $2^{-v-1}$. Grouping the tail by $\lceil v/b\rceil$ gives

$$
 \sum_{v\ge17}2^{-v-1}2^{17\lceil v/b\rceil}
 \le 1+\sum_{r\ge2}2^{17r-b(r-1)-1}<2 .
$$

Therefore $\mathbb E_a C(a)\le81K^4\cdot18 A^n$. Restricting to the
powers of three costs a factor of at most four because these are
$Q/4$ distinct units. Markov's inequality now gives the stated bound,
since $4\cdot81\cdot18\cdot 2^8<2^{21}$.

## 3. A reproducible computation without floating point

Run `python3 -B phases.py` here. It builds [a C++17 helper](phases.cpp)
in a temporary directory. The [Python driver](phases.py) checks
the residues by two methods, performs the final sums with unbounded
integers and prints the [exact ratios](phases.txt).
For $n=1,2$ it verifies that the largest cyclic gap in a subset
is strictly below the required width. For larger $n$ the rigorous
upper bounds on $C(1)$, rounded **up**, are

| $n$ | Positive frequencies | Upper bound |
| --- | ---: | ---: |
| 3 | 2,047 | 0.546868 |
| 4 | 16,383 | 0.017702 |
| 5 | 131,071 | 0.000879 |
| 6 | 1,048,575 | 0.000026 |

**Rounding proof.** Take the high 64 bits of each residue $aD_{j,i}$
modulo $Q$. Unsigned multiplication by $h$ wraps modulo $2^{64}$,
as required. The top 16 bits of that product index an approximate
unit circle. The error in turns is at most $2^{-16}+h2^{-64}$
on the circle, and $h<2^{23}$ for every allowed run.

Let $S_0=2^{30}$ and $\theta=2\pi/65536$. To build the table, start
at $(S_0,0)$ and use the complex multiplier
$1+(-5+102944\,\mathrm i)/S_0$, rounding the two increments toward
zero. The multiplier differs from $e^{\mathrm i\theta}$ by less than
$2/S_0$. For example $3.14159<\pi<3.14160$ and the first Taylor terms
give $4<S_0(1-\cos\theta)<6$ and $102943<S_0\sin\theta<102945$.
The error after $t$ steps, in unit coordinates, is at most $5t/S_0$
by induction, since the next error is at most
$(1+2/S_0)$ times the old one plus $4/S_0$. The intermediate integer
products have magnitude below $2^{49}$.

After truncating each table coordinate to scale $32768$, the total
error in each coordinate of each phase is at most

$$
 5\cdot65536/S_0+1/32768+2\pi(2^{-16}+2^{23-64})
 <16/32768.
$$

Thus adding $16\cdot512$ to each absolute row component sum before
squaring gives an upper bound. The sum of both squares fits in 64
bits. The driver squares these bounds again for the fourth powers.
The only wrapping arithmetic is the intended unsigned multiplication.

## What would suffice next?

The test is deliberately stronger than hitting the single desired arc.
Its cost is that one large frequency can ruin a certificate without
blocking that arc. For the infinite family it would suffice to prove
$C(1)<1$ infinitely often, or to use a different $m\le100n$ at each
size. A counterexample to the **hit** in the entire short window must
exhibit the simultaneous row bias in part 1 at every such $m$.
The frequency may depend on $m$. The average in part 2 cannot exclude
such clustering. A useful next step is to bound that bias for small
ordinary frequencies using the exact relation
$3^{515}D_{j+1,i}=2^{516}D_{j,i}$ modulo $Q$.

The parity correspondence and maximum excursion comparisons are
discussed in [the research record](README.md#literature-and-scope).
The trigonometric argument is an elementary application of classical
discrepancy methods. For the general construction of trigonometric
approximations see J. D. Vaaler, *Some extremal functions in Fourier
analysis*, Bulletin of the AMS 12 (1985), 183–216. The explicit
polynomial and constants used above are proved here.
