# A shorter adaptive comparison on a delayed family

Use the notation of [Smaller adaptive partners](../sparse-descent-2026-12-12/adaptive/README.md).
For the shortcut map $T$, a landing at $x=27k+20$ has index $k$.
Write $F$ for the next landing in index coordinates and $G$ for the
first positive $F$-return to the adaptive set or zero. Take

$$
Q_d=\lceil349d/700\rceil+19,\qquad
B_d=\{3^d\le k<3^{d+1}:3^{Q_d}\mid4k+3\}.
$$

The earlier comparison uses $a=(k-6)/9$, so the two shortcut starts
$x=27k+20$ and $y=27a+20$ satisfy $x=9y+2$.

**Result.** On $x\equiv227\bmod4096$ a different, still smaller
adaptive start $w$ meets $x$ at shortcut clocks **12 and 5**.
This condition selects a fraction tending to $1/4096$ of $B_d$.
Inside it the original partner $y$ can require time proportional
to $\log x$, even allowing unequal clocks. We exhibit arbitrarily
long words with exact first meeting at $(N,N)$ for $x,y$, and a
common first adaptive return strictly below $k$ for all three starts.

## A second application of the partner rule

For $k\in B_d$ put

$$
 b=\frac{a-6}{9}=\frac{k-60}{81},\qquad
 z=27b+20=\frac{x-20}{81}.
$$

These are positive integers. Indeed $B_d$ is empty for $d<34$ by
$4k+3<3^{d+3}$, and $4k+3\equiv0\bmod81$ gives $k\equiv60\bmod81$.
The earlier theorem supplies adaptivity for $k,a$. For $b$ use
$D(b)\le d-4$ and $4x+1=81(4z+1)$. Thus $q=v_3(4z+1)$ satisfies
$q\ge Q_d-1\ge349d/700+18$. The [inverse budget in §2](../sparse-descent-2026-12-12/adaptive/README.md#2-a-uniform-budget-for-continuing-backwards)
starts by doubling twice and taking up to $q-6$ consecutive odd
inversions. If more odd inversions are needed, its upper bound on
six times the remaining prefix debts is

$$
18808+698(d-4)-1400q\le-9184<6(-1366).
$$

This uses the checked budget before rounding its sufficient threshold.
Every guard therefore holds for $b$ too.

Now take $x\equiv227\bmod4096$ and put

$$
 c=\frac{9k-69}{128},\qquad w=27c+20=\frac{9x+517}{128}.
$$

The following are actual shortcut words, read from left to right.

| Input | Word | Output |
|---|---|---|
| $z$ | 1111101 | $(729z+697)/128=w$ |
| $x$ | 110000000001 | $(27x+2063)/4096$ |
| $w$ | 00100 | $(3w+4)/32=(27x+2063)/4096$ |

For example $x=227+4096m$ gives $w=20+288m$ and the common
output $2+27m$. In each row integrality of the affine output
forces the word by parity coding. The $z$ path starts at residue
182 modulo 729 and then visits

$$
638,\ 593,\ 161,\ 242,\ 728,\ 364,\ 182.
$$

Only the last point is a new landing. The score $317o-200t$ is
$502$ there. By the [extension lemma](../sparse-descent-2026-12-12/adaptive/README.md#1-extending-an-adaptive-history),
$c=F(b)=G(b)$ is adaptive, and $0<b<c<a<k$ by the formulas.
Hence

$$
T^{12}(x)=T^5(w),\qquad G(k)=G(c).
$$

Indeed neither arm meets
$R=\{182,263,425,506,668,722\}\bmod729$ after departure through
the meeting. The $x$ arm has one intermediate landing, at residue
695. The $w$ arm has none. The intermediate values are too large to
reach 1. After the meeting the same future supplies the first
adaptive return or termination for both.

## When unequal clocks cannot shorten the original comparison

For **all** $k\in B_d$, a meeting $T^i(x)=T^j(y)$ with
$m=\max(i,j)\le d$ forces $i=j$ and an identity on that full binary
class. Indeed with $u,v$ odd counts and affine offsets $A,B$,

$$
2^{m-i}(3^{u+2}y+2\cdot3^u+A)=2^{m-j}(3^v y+B).
$$

The offsets lie in $[0,3^i-2^i]$ and $[0,3^j-2^j]$ respectively
by the all-odd upper bound. Both constant terms after multiplication
lie in $[0,3^{m+1})$, while $y=3k+2>3^{d+1}$. The coefficients
of $y$ must therefore agree. Their powers of two force $i=j$, their
powers of three force $v=u+2$, and the constants must also agree.

For $15\le L\le d$, impose $x\equiv227\bmod2^L$. Then
$y\equiv25\bmod2^L$. These two small representatives reach 1 and 2
respectively at time 15, so their trajectories disagree at every
equal time. Any identity as above would also hold on the representatives.
Consequently $x,y$ have no meeting through $L$ on either clock.
The source $w$ still works in 12 and 5 steps.

## A simultaneous strict descent with an exact first meeting

Choose $h\ge1$ and set

$$
 L=13+2h,\quad r=\left\lceil\frac{1283+83h}{117}\right\rceil,
 \qquad N=L+r+2\le d .
$$

Prescribe the first $N$ bits of $x$ to be

$$
 1100000000010\ (10)^h\ 1^r\ 00 .
$$

The first $L$ bits are those of 227. Write $X_i=T^i(x)$,
$Y_i=T^i(y)$. At time $L$ the small representatives are 1 and 2,
and the word from 25 has three more odd steps than the word from 227.
Since $x-227=9(y-25)$, the affine formulas give

$$
 Y_L=3X_L-1,\qquad
 Y_{L+1}=X_{L+1}-1,\qquad X_{L+2}=3Y_{L+2}+2.
$$

For the last equality the first two inputs on the $Y$ arm are
even, since $X_L,X_{L+1}$ are odd. The relation $X=3Y+2$ persists
through the rest of the odd run. At $L+r$ we have $4\mid X$ and
$Y\equiv2\bmod4$. Writing $Y=4j+2$ gives the two paths
$12j+8\to6j+4\to3j+2$ and $4j+2\to2j+1\to3j+2$.
This is the first meeting at equal time and, by the preceding
section, the only meeting with both clocks at most $N$.

We check the first returns as well. The $Y$ word is

$$
 101100110100100\ (01)^{h-1}\ 00\ 1^{r-2}\ 01 .
$$

Here is the residue calculation modulo 729. Both starts have
residue 182. The first 13 inputs of $X$ lead successively to

$$
638,593,661,695,712,356,178,89,409,569,649,245,487 .
$$

The first 15 of $Y$ lead to

$$
638,319,479,719,724,362,179,269,499,20,10,5,8,4,2 .
$$

Through time $L$ the remaining pairs of bits give $2,1$ on $X$
and $1,2$ on $Y$. From 1 the final run of ones on $X$ leads to
$2,368,188,647,242,728$ and stays at 728. From 2 the two zeros
and then five ones on $Y$ give $1,365,548,458,323,485,728$.
Both arms finish with residues $364,182$. There is no earlier
return to $R$. Since $x,y,w>2^N$, neither path terminates early.

The score to this endpoint from $w$ is $117r-1283-83h\in[0,116]$.
Thus the extension lemma at $w$ makes the endpoint adaptive.
The score from $x$ is 766 less, hence at most $-650$. With $o$
odd steps its multiplier $3^o/2^N$ is below $1/8$, using
$3^{200}<2^{317}$. The offset in the numerator is bounded by
$2^{N-o}(3^o-2^o)$ by placing the ones last. Therefore

$$
 X_N<\frac{3^o}{2^N}(x+2^{N-o})<x/4.
$$

Counting the earlier landings in the residue lists gives

$$
 G(k)=F^2(k)=G(a)=F^3(a)=G(c)=F(c)<k.
$$

The shortcut clocks of these first adaptive returns are $N,N,N-7$
from $x,y,w$ respectively. For instance $d=84,h=1$ gives $r=12$,
$N=29$ and

$$
 G(12013687917580549052817286984351286973789)
 =963266700448768008693009646222556412876.
$$

## How many such comparisons?

For large $d$ the $B_d$ form a progression of length
$N_d=2\cdot3^{d-Q_d}$ with odd step. Any prescribed word of length
$n$ occurs $N_d/2^n+O(1)$ times by parity coding, with error below
one. Taking $n=12$ gives the stated fraction. Taking fixed $h$
gives $\Omega(X^{351/700})$ simultaneous descents below index $X$.

For any $0<\lambda<351/700$ choose $h$ so that
$N=\lambda d\log_2 3+O(1)$. This is possible since the increments
in $N$ are bounded. Then $N<d$ and $2^N=o(N_d)$. On the last
complete ternary interval below $X$ this gives
$\Omega(X^{351/700-\lambda})$ examples with first meeting time
$N=\lambda\log_2 X+O(1)$ for $x,y$ and the fixed 12 versus 5
comparison with $w$. Even $N=\log_2 N_d+O(1)$ is possible by
rounding down, giving at least one example per large shell.
This treats particular long waits. No bound for all remaining
dyadic classes is asserted.

Run [check_partners.py](check_partners.py) with Python 3 and assertions
enabled for the finite identities, residue tables and 24 examples.
The uniform inverse budget is the earlier separate certificate.
