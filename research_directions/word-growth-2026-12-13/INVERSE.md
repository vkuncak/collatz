# A test on the whole word and a test on some suffix

[Guide](../../guide/inverse_word.md) · [Report](../../research_report/inverse_word.md)
· [Cycle application](../landing-period-2026-12-13/COUNTS.md)

Fix $A\ge2$ and $h\ge0$. Our reference start is $A-1$ and
our target $y$ satisfies $y+1=3^h A$. We ask for a smaller
positive source. A path of $t>0$ shortcut steps from $x$ to
$y$ has $q$ rises (odd inputs) and $f=t-q$ falls. Write
$B=2^t3^h$ and $Q=3^q$. A multiplier gain means $Q>B$.
The shifted identity reads
$$
 BA=Q(x+1)+C,\qquad
 C=\sum_{i\text{ a fall}}2^i3^{\#\text{ rises after }i}.
$$
A gain implies $x+1<A$. The positive correction is the reason
the converse needs work. It can let a smaller start reach the
target even if $Q<B$.

## Preserving the prescribed word

**Theorem.** Let $2^L\le A$ and let $w$ be any bit word of
length $t>0$ with $q$ ones. Assume either
$$
 t\le L+h\qquad\text{or}\qquad 37t+1000\le100(L+h).
$$
A positive $x<A-1$ follows $w$ and ends at $y$ if and only if
$$
 C(w)\equiv 2^t(y+1)\pmod {3^q},
 \qquad 2^t3^h<3^q.
$$
The latter inequality alone is equivalent to $x+1\le A$ on an
actual path. Equality $x+1=A$ is impossible in this range.
For $A\ge2^{71}$ a shorter Farey calculation covers all $t\le173$,
independently of $h$. None of these statements assumes that
small inputs converge.

**Integrality.** The congruence supplies an integer $z$ with
$3^q(z+1)+C(w)=2^t(y+1)$. Remove the first bit. If it is zero,
$z+2$ must be even because the power of three is odd. The
candidate for the remaining path is $z/2$. For a one, $3(z+1)$
must be even and the new candidate is $(3z+1)/2$. Continue
through the word. Each step has an integral input of the
required parity. A nonpositive input would stay nonpositive,
which contradicts $y>0$. The reverse implication is the shifted
identity. Lean [allows signed candidates](../../lean/Collatz/IntegralWord.lean)
from the outset.

**Margin.** In the [core proof](../../lean/Collatz/WholePath.lean),
$C\le(2^f-1)Q$ by induction, with all the falls first giving
equality. If $x+1\le A$ and $Q\le B$, parity makes the latter
inequality strict. Then
$$
 A(B-Q)\le C < 2^f Q.
$$
The short range follows from
$3^b<2^b(2^t-3^b)$ for $b=q-h\ge2$ and $3^b<2^t$.
Use $2^{f+b}\le A$. For $b=1,t=2$ keep the subtracted one
in the correction bound. For $b\le0$ use $B\ge2^t Q$.
The [power gap](PAIR.md) has a local proof without an external
logarithm hypothesis.

For the longer range take $u$ such that $2^t\le2^u(2^t-3^b)$
for every $3^b<2^t$. If $q<h$ use $b=0$. Thus
$B\le 2^u(B-Q)$, and
$$
 2^h A < 2^{h+u+f}Q/B
 = 2^u(3/2)^{q-h}
 \le 2^u 2^{24t/65}.
$$
The last inequality follows from $3^{41}<2^{65}$ and $3^{q-h}<2^t$.
Hence $24t+65u\le65(L+h)$ precludes this case.

**Uniform bound.** Take $u=10+\lfloor t/1300\rfloor$.
The difference $37/100-24/65=1/1300$ is exactly the margin needed.
To check the choice of $u$, it suffices to show that every
positive $\Lambda=t\ln2-b\ln3$ is greater than $1/(2^u-1)$.
Indeed $\Lambda\le(2^t-3^b)/3^b$. The [Farey comparisons](../../lean-mathlib/CollatzAnalysis/Cofactor.lean)
give the following bounds. A row is used starting at the previous
cutoff, with the 233 row available separately at small sizes.

| $t$ strictly below | Upper neighbor | Lower neighbor | Sufficient $u$ |
|---:|---:|---:|---:|
| 233 | 149/94 | 84/53 | 7 |
| 1300 | 485/306 | 1054/665 | 10 |
| 13000 | 12079/7621 | 1054/665 | 11 |
| 35100 | 24727/15601 | 25781/16266 | 20 |
| 431600 | 10439860591/6586818670 | 103768467013/65470613321 | 37 |

For $t\ge431600$, $u-1\ge341$ and $t\le(u-1)2^{79}$.
The long comparison below with exponent $u-1$ gives
$3^b<2^{u-1}(2^t-3^b)$, sufficient since $2^{u-1}\le2^u-1$.
All arithmetic is checked in [Lean](../../lean-mathlib/CollatzAnalysis/Cofactor.lean).

## Allowing an initial part to be discarded

**Theorem.** Let $A\ge2^{71}$. If $x+1\le A$ and
$T^t x+1=3^h A$ with $1\le t<114208327604$, some final part
of this very path has $3^r>2^s3^h$, where $s>0$ is its length
and $r$ its rise count. Its starting value is strictly below
$A-1$. In particular a smaller positive source exists within the
horizon if and only if a positive source certified by its
multiplier exists there. The two lengths can differ. The shorter
path need not start in the same residue class.

**Proof.** If no suffix has a gain, an even step's addition
of $1/2$ to the shifted value contributes at most $3^h/2$ at
the end. Hence $2C\le fB$. Also $Q<B$. Suppose
$Q<c(B-Q)$. We obtain
$$
  2A(B-Q)\le2C\le fB < f(c+1)(B-Q).
$$
There must be a fall if $Q<B$ and $x+1\le A$, since otherwise
$C=0$. Thus $2A<f(c+1)$.

* If $8q\le5t$, then $(Q/2^t)^8\le(243/256)^t<(200/201)^8$.
  Use $c=200$.
* Otherwise $8f<3t$. For $0<t<114208327604$ the final pair of
  neighbors above gives $\Lambda>10^{-11}$ when positive.
  Use $b=\max(q-h,0)$ to get $c=10^{11}$. Then
  $f(c+1)<3\cdot114208327604(10^{11}+1)/8<2^{72}$.

Both contradict $A\ge2^{71}$. See the [core argument](../../lean/Collatz/LastSource.lean)
and the [explicit constants](../../lean-mathlib/CollatzAnalysis/Suffix.lean).

## A horizon that grows without bound

For $u\ge341$, $0<t\le u2^{79}$ and $b\le t$ with $3^b<2^t$,
$$
 3^b<2^u(2^t-3^b).
$$
For $2b\le t$ use the elementary $c=200$ inequality. Otherwise
use the large [Farey comparison](../../lean-mathlib/CollatzAnalysis/Farey.lean)
when $t<2\cdot10^{100}$. Beyond it, $b\ge10^{100}$ and
[Lee Marshall’s effective estimate](../../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
gives $\Lambda>\exp(-b/2^{80})\ge2^{-u}$.
Since $u2^{79}\le2^u$, the suffix theorem holds through
$t=u2^{79}$ whenever $A\ge2^{2u}$. This permits a much longer
search as a matter of proof. It does not make enumerating all
words up to this length practical.

## Why the two questions differ

[Three elementary modules](../../lean/whole_path_verification.txt)
and [two analysis modules](../../lean-mathlib/cofactor_verification.txt)
have passed Lean and kernel replay. In particular the following
paths and counts are kernel computations. The parameters in the
shortfall argument can also be chosen using the actual word.

| $A$ | $h$ | $x$ | $y$ | $(t,q)$ | $c$ | $f(c+1)$ | Start after trimming | $(s,r)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 912 | 0 | 884 | 911 | (46,29) | 40 | 697 | 47 after 9 | (37,26) |
| 132 | 1 | 129 | 395 | (27,18) | 26 | 243 | 97 after 2 | (25,17) |

The first is a [paradoxical segment](../related-work-notes-2026-12-12/05-returns.md)
in the sense of [Rozier and Terracol](https://arxiv.org/abs/2502.00948).
Their question compares endpoints with the multiplier on a
specified word. The second asks for a factor of three. In both,
the original multiplier fails and the indicated suffix succeeds.
The quantitative bounds and the distinction between the two tests
extend the [earlier comparison](../../research_report/sections/arithmetic_approximation.tex)
within this project. No priority claim is intended.

**Open question** If the prescribed source belongs to $20\bmod27$,
can a gain be found starting at an earlier visit to that same
section? Trimming arbitrarily does not preserve a landing count.
A useful answer would have to control where the shorter path starts.
