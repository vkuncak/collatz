# Two smaller sources for the prescribed Mersenne progression

The [report](../../research_report/sections/limits_next_steps.tex)
asks for an infinite residual reduction family. The earlier
[uniform certificate](../../research_report/sections/arithmetic_reductions.tex)
intersects $L_r=2\cdot3^r+1$ only at $r=2$. Here we obtain an explicit
positive fraction of the much thinner designated branch. The mechanism
is to change the length of the initial ascent, then align the **ordered
offsets** of two actual trajectories after that ascent. This bypasses
the need to force a coefficient crossing on the original arm.

## Theorem 4. A uniform smaller-source merger

Use the shortcut map $T$, and put $N_l=2^l-1$.
For every integer $j\ge0$ let
$$
r=4+2^{54}j,\qquad L=2\cdot3^r+1,\qquad x=N_L.
$$
There is an explicit set of **91,890 out of 262,144 residue classes**
of $j\bmod 2^{18}$ for which one of $g=9,7$ and some $t\le18$ give
$$
T^{L+59+t}(N_L)=T^{L-g+59+t}(N_{L-g}),\qquad 0<N_{L-g}<N_L.
$$
The set has relative natural density $45945/131072>35\%$ in the
parameter $j$. All these meetings occur while the original orbit
has stayed strictly above its start at every positive time so far.
For example **every $j\equiv10\bmod16$** works with $g=9,t=4$.

One additional disjoint class $j\equiv1\bmod2^{114}$, including the
first nonbase parameter, has a gap-one merger with tail length 173
after the two ascents. We do not claim a first meeting or the same
no-descent assertion at this longer horizon.

This proves a smaller-input induction step in the positive integers.
It does not prove that the new target converges. The Mersenne sources
are outside $S$. Theorem 5 below gives a separate, closed-domain
version for whole progressions inside $S$.

## 1. Three exact coordinates after 59 steps

Allow more generally $x=2^L a-1$, $L\ge163$, $a>0$, and set
$A=3^L a$. Assume
$$
A\equiv 3^{163}\equiv91199206354744731\pmod{2^{59}}.
$$
For $g=0,7,9$ put $y_g=2^{L-g}a-1$. Its first $L-g$ steps are
odd with endpoint $A/3^g-1$, seen by iterating $T(n)+1=3(n+1)/2$
at odd inputs. In particular $y_0=x$. Write
$$
D=1017098322077811559,\qquad Z=(3^{19}A+D)/2^{59}.
$$

**Lemma.** The three values $T^{L-g+59}(y_g)$ for $g=0,7,9$ are
respectively $Z,3Z-5,Z+2$.

**Proof.** Starting at $b-1$, represent a length-$i$ endpoint by
$(3^k b+C)/2^i$. Initialize $k=0,C=-1$. Even steps preserve the pair.
Odd steps send $(k,C)$ to $(k+1,3C+2^i)$. A change by $2^{59}$ in
$b$ preserves all 59 parities. With $b=A/3^g$ use the base inputs
$3^{163-g}-1$, as division by $3^g$ is invertible modulo $2^{59}$.

| $g$ | Odd inputs $k$ | Signed numerator $C$ |
|---:|---:|---:|
| 0 | 19 | 1017098322077811559 |
| 7 | 27 | 168991204716317237 |
| 9 | 28 | 2170019826684658535 |

The last two entries are $3D-5\cdot2^{59}$ and $D+2\cdot2^{59}$.
Substitute $b$ to obtain the lemma. [The checker](check_gaps.py)
recomputes the table. $\square$

This gives an exact local problem at any later time. For instance
$Z=16m+8$ gives the two paths
$$
\begin{aligned}
16m+8&\to8m+4\to4m+2\to2m+1\to3m+2,\\
16m+10&\to8m+5\to12m+8\to6m+4\to3m+2.
\end{aligned}
$$
Thus $g=9$ works after four more steps. For $1\le i\le L$ the original
orbit is strictly increasing. Even after 77 subsequent halvings its
value would be $(3^L a-1)/2^{77}>2^L a-1$, since $(3/2)^2>2$ and
$L\ge163$. This proves the claimed no-descent property.

## 2. Recover the actual parameter exactly

For the Mersenne case $a=1$ write $A_j=3^{L_j}$ with $L_j=2\cdot
3^{4+2^{54}j}+1$. For $j\ne j'$,
$$
v_2(L_j-L_{j'})=57+v_2(j-j'),\qquad
v_2(A_j-A_{j'})=59+v_2(j-j').
$$
These follow twice from $v_2(3^d-1)=2+v_2(d)$ for positive even $d$
(by repeated squaring). Thus the 59-bit guard always holds, and
$j\mapsto Z_j$ induces a permutation modulo every power of two.

For direct use at depth 18 the permutation is
$$
Z_j\equiv167758+99889j\pmod{2^{18}}. \tag{1}
$$
Indeed $3^{2^{54}}=1+2^{56}b$ for odd $b$. The binomial expansion
gives $L_j\equiv L_0+j(L_1-L_0)\pmod{2^{113}}$. Raising 3 to these
exponents preserves the congruence modulo $2^{77}$. Also
$v_2(3^{L_1-L_0}-1)=59$, so $A_j\equiv A_0+j(A_1-A_0)$ modulo
$2^{77}$. Divide the affine numerator for $Z_j$ by $2^{59}$.
The constant and slope follow by modular exponentiation at 0 and 1.
In particular $Z_j\equiv j+14\bmod16$, proving the example.

## 3. The exact finite selection rule

Take the representative $z$ of (1) in $[0,2^{18})$ and consider the
three forms $Z,Z+2,3Z-5$ in this order. Compute their first 18 steps
on the cylinder $Z\equiv z\bmod2^{18}$. At depth $i$ a form has
coefficients $(p,b)$ meaning $(pZ+b)/2^i$. Use the parity of
$(pz+b)/2^i$. If odd replace $(p,b)$ by $(3p,3b+2^i)$, otherwise
preserve it. This is exact because the next parity is fixed on the
cylinder. Stop at the first coefficient pair equality of the first
form with either other form, preferring $Z+2$ on ties. Return the gap
9 or 7 respectively. Every such equality holds identically for the
whole cylinder. Failure of this test retains that parameter.

Here are the counts of newly stopped depth-$t$ classes, before lifting
each by $2^{18-t}$. Depths 1 through 3 have zero hits.

| $t$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| gap 9 | 1 | 1 | 2 | 3 | 5 | 8 | 13 | 24 | 45 | 79 | 144 | 252 | 447 | 803 | 1450 |
| gap 7 | 0 | 0 | 0 | 1 | 2 | 5 | 9 | 18 | 33 | 60 | 111 | 203 | 372 | 680 | 1246 |

The sum after lifting is 91,890. The exact complement of this test
has 170,254 classes and is specified by no equality through step 18.
The implementation also compares two positive lifts of every residue,
which suffices to test identity of affine functions with fixed guards.

For the additional class, the valuation identity fixes $A_j\bmod2^{173}$
at its value for $j=1$. Apply the same signed-offset calculation of
Section 1 with 173 letters to $A_j-1$ and $A_j/3-1$. It gives odd
counts 77 and 78 and identical signed numerator
`10412310353054792567400800336496960001580187395314495`.
The leading terms agree as well. The depth-18 test leaves $j=1$ out,
so this class is disjoint. This finishes Theorem 4. $\square$

## Theorem 5. The same construction inside S

For **each** $L\ge163$ take the full progression of $a>0$ satisfying
$$
3^L a\equiv3^{163}\pmod{2^{59}},\qquad 2^L a\equiv21\pmod{27}.
$$
The moduli are coprime and both coefficients invertible at their
respective places. Thus $x=2^L a-1$ is in $S$, with exactly $L$ initial
odd inputs. As $a$ increases by $27\cdot2^{59}$, $Z$ increases by
$27\cdot3^{L+19}$, odd. Exactly the same fraction $45945/131072$ of
the $2^{18}$ lifts therefore passes Section 3, now using $Z$ directly.
On **every** such lift there is a smaller-$S$ merger by source time
$L+77$.

**Proof of the transfer.** The gap-9 target $y_9$ is 5 modulo 27.
Use $4y_9\in S$, which reaches $y_9$ by halving and is below $x$.
The gap-7 target $y_7$ is 23 modulo 27. Use the following inverse
letters in order of application with $E(n)=2n$ and $O(n)=(2n-1)/3$.

| $y_7$ class | Inverse word | Slope |
|---|---|---:|
| 50 mod 81 | EEEEO | $32/3$ |
| 77 mod 81 | EEOEEE | $64/3$ |
| 104 mod 243 | EEEEOOE | $128/9$ |
| 185 mod 243 | EEOEEEOE | $256/9$ |
| 23 mod 243 | EEEEOEEOEE | $1024/9$ |

These partition the nine lifts of 23 modulo 27 to modulus 243.
Applying the words to the representative and the step 243 checks
all divisions and final membership on the full classes. Every integral
inverse step is positive. All slopes are below 128 and all offsets
nonpositive. Thus the new target is below $128y_7=x-127<x$ and
reaches $y_7$. Append its path to the already proved meeting.
This proves Theorem 5. $\square$

**Boundary.** Theorem 4 involves all-positive-integer induction.
Theorem 5 is a same-set certificate with a different source guard.
Neither transfers convergence of one family to the other. This work
uses two growing ascent lengths and a later meeting. It does not
contradict the [early-anchor barriers](../../research_report/sections/arithmetic_reductions.tex)
or assert a solution in the older fixed-anchor inverse grammar.
