# 7. What the logarithmic rotation proves

Barmak Honarvar Shakibaei Asli,
[*An Explicit Near-Conjugacy Between the Collatz Map and a Circle Rotation*](https://arxiv.org/pdf/2601.04289v1),
7 January 2026. The shorter journal article,
[*Near-conjugacy of Collatz map to circle rotation*](https://doi.org/10.56947/amcs.v34.812),
appeared in *Annals of Mathematics and Computer Science* 34 (2026),
1–14. We checked the [journal PDF](https://annalsmcs.org/index.php/amcs/article/download/812/252)
separately. Section numbers below refer to the preprint unless qualified.

**Assessment.** The logarithmic identity works exactly, with a positive
error at every integer. The proposed uniform bound on its cumulative
error fails on the orbit of 1. The journal version labels this bound
Conjecture 3.1, replacing Theorem 4.3 of the preprint. Both versions
quantify over every iterate, including repetitions.

There is a useful repair. On segments without repetitions the total
error has an absolute bound. On an escaping orbit it converges, giving
equidistribution in phase. For the project's shortcut map we also
obtain a decidable sufficient set with $O(X/\log X)$ elements below $X$.
Reaching this set takes at most $2\lfloor x^{1/4}\rfloor$ steps
elementarily, or $O((1+\log x)^{13.3})$ with the report's logarithmic
form estimate. The convergence problem on the set remains open.

## 1. Exact calculation for the two clocks

Use $C$ for the full map in the paper and $T$ for the repository's
[shortcut map](../../lean/Collatz/Basic.lean). Write $b=x\bmod2$.
For the full map, define $f(x)=\log_6(x+1/5)$ and $\alpha=\log_6 3$.
The paper takes the fractional part of $f$. Both branches satisfy

$$
 C(x)+1/5=3\cdot6^{b-1}(x+2/5).
$$

Taking logarithms before reducing modulo one gives

$$
 f(C(x))-f(x)=\alpha+b-1+e(x),\qquad
 e(x)=\log_6\left(1+\frac1{5x+1}\right).
$$

Thus the signed error in the paper's interval $(-1/2,1/2]$ is
strictly positive and decreasing. Its maximum is
$\log_6(7/6)\simeq0.0860331$ at 1. At 5 it is
$\log_6(27/26)\simeq0.0210633$. The bound $0.2749$ in Theorems 4.1
and 5.1 and journal Theorems 3.1 and 4.1 is valid. Their claim of a
sharp maximum at 5 is false. Both parities have leading term
$1/(5x\ln6)$, contradicting the coefficients of preprint Theorem 4.1.
For example, among $1\le x\le10^7$ the two middle errors are about
$2.23\cdot10^{-8}$, incompatible with the median $0.0681$ in Table 4.

The shift has a simple justification. Requiring the two affine
expressions $3x+1+c$ and $x/2+c$ to be proportional for every real
$x$ gives proportionality factor 6 and $c=1/5$. This is an additional
choice in Section 3.1, since the two parity branches have disjoint
integer domains. Among bases $a>1$ the condition $\log_a6\in\mathbb Z$
permits every $6^{1/j}$ with positive integer $j$. The largest is 6.

For $T$ put $g(x)=\log_3(x+1/4)$ and $\beta=\log_3 2$. The analogue is

$$
 T(x)+1/4=\frac{3^b}{2}(x+1/2),\qquad
 g(T(x))-g(x)=b-\beta+u(x),\qquad
 u(x)=\log_3\left(1+\frac1{4x+1}\right).
$$

So the shortcut phase rotates by $-\beta$ plus $u(x)$. This is an
irrational angle by unique factorization. For any segment of $t$
shortcut steps with $o$ odd inputs, from $x$ to $y$,

$$
 g(y)-g(x)=o-t\beta+\sum_{j=0}^{t-1}u(T^jx).
$$

This also holds for a first landing, with its actual gap and odd
count. The rotation contribution then depends on the gap. Sampling
at landing times does not give the same fixed rotation.

## 2. Where the proposed convergence argument fails

The iteration formula of Theorem 4.2, journal Theorem 3.2, follows
by summation. For $E_n(x)=\sum_{j<n}e(C^jx)$, the cycle $1,4,2$
gives the exact obstruction

$$
 E_{3m}(1)=m(2-3\alpha)=m\log_6(4/3).
$$

The real sums diverge along every eventually periodic orbit. Even
stopping at the first visit to 1 changes the numerical comparison.
The start $459759$ reaches one in 213 full steps, 138 of them even, with
$E_{213}\simeq0.22450149$. All earlier partial sums are smaller.
This conflicts with its reported near-extremal value around $0.281$.
One can check without summing individual logarithms. If $a$ of the
$n$ full inputs are even, then
$E_n(x)=f(C^n x)-f(x)-n\alpha+a$.

Three further issues concern the longer preprint.

* **Density.** Lemma 5.2 asks for distance less than
  $\varepsilon-B$, impossible for $\varepsilon\le B$. Even an
  arbitrarily small positive bound on the displacements permits
  rounding every irrational rotation point to the nearest point of a
  fixed fine grid. The resulting set is finite. The weaker
  $\varepsilon+B$ estimate in Corollary 5.3 gives no entrance to a
  prescribed smaller interval.
* **The zone around one.** Every
  $y_j=(6^{j+1}-1)/5$ has exactly the phase of 1. The member
  $y_3=259$ first reaches 1 after 122 full steps, already contradicting
  Table 8 for radius $0.05$ inside its stated sample. Since
  $C^t(y)\ge y/2^t$, these exact phase coincidences have unbounded
  first hitting times. They also show the phase map is many-to-one.
  Theorem 7.5 invokes a basin from Lemma 7.3 that is absent from its
  assumptions. Its distance estimate omits the rotation itself.
  Section 7.4's test $|p\alpha-m|\le0.275p$ holds for every $p\ge2$
  by taking the nearest integer. It cannot exclude another cycle.
* **Extensions.** The flow written in Theorem 8.2 translates phase by
  $t$, and at time one sends $x$ to $6x+1$. In Section 8.3 the full
  map fails to preserve Haar measure on $\mathbb Z_2$. The preimage of
  the even numbers consists of all odds and the multiples of four,
  of total measure $3/4$. The logarithm series used there cannot
  define the indicated function on all of $\mathbb Z_2$, already
  because $x+1/5$ vanishes at $-1/5$.

The shorter published article omits these proposed proofs. Its
Section 6.3 explicitly leaves the implication to descent unresolved.

## 3. What is earlier in the literature?

Logarithmic rotations in Collatz analysis have precedents.

* [Kontorovich and Miller, Theorem 5.3](https://arxiv.org/pdf/math/0412003)
  study the logarithmic distribution modulo one of the normalized
  growth $x_m/((3/4)^m x_0)$ for odd iterates. The preprint cites
  this work as reference 8.
* [Lagarias and Soundararajan, pp. 2–3 and Theorem 2.1](https://arxiv.org/pdf/math/0509175)
  use the two logarithmic increments $\log_B(3/2)$ and
  $\log_B(1/2)$ for the shortcut model. At $B=3$ these coincide
  modulo one. Their quantitative Benford theorem concerns most
  starting values and a finite initial window.
* [Castañeda, Section 3.1 of the 2019 version](https://arxiv.org/pdf/1910.08497v1#page=6)
  treats a binary normalization as a perturbation of a circle map
  with multipliers $3/2$ and $3/4$. In $\log_2$ coordinates these
  give the same angle modulo one. The
  [revised version and addendum](https://arxiv.org/pdf/1910.08497v2)
  correct claims about the orbit comparison. We use only the
  identification of the basic circle map.

These examples establish prior use of the underlying idea. The
particular shifted full-map identity above gives a convenient
parity-independent remainder. We make no priority claim for that
shift or for the deductions below.

## 4. A valid uniform bound before repetition

Consider $N$ pairwise distinct consecutive inputs to $T$. Their
reciprocals sum to less than 169. Here is a finite-segment version of
the project's [orbit sparsity argument](../orbit-code-separation/UNIFORM_ORBIT_SPARSITY.md).
In $[2^m,2^{m+1})$ set aside at most the last $m$ positions of the
segment, so each remaining point has its $m$-step endpoint among
the distinct inputs.

If there are $j\le3m/5$ odd steps, that endpoint is at most
$3\cdot3^{3m/5}$. Indeed $T^m(x)\le3^j(x+2^m-1)/2^m$ by the affine
formula. For greater $j$, each parity word occurs at most once in the
interval since it fixes the input modulo $2^m$. Weighting each word
by $(3/2)^j$ bounds their count by $(5/2)^m(2/3)^{3m/5}$. Dividing
the counts by $2^m$ and summing over $m\ge0$ gives

$$
 \sum\frac1x
 \le 2+\frac{3}{1-3^{3/5}/2}
       +\frac{1}{1-(5/4)(2/3)^{3/5}}<169.
$$

The two geometric ratios are below $0.97$ and $0.985$, respectively,
as can be checked by fifth powers. On a distinct full-map segment,
retain the shortcut subsequence and insert back each skipped $3x+1$
following its odd input $x$. The reciprocal sum grows by at most a
factor $4/3$. Consequently both accumulated positive errors have
absolute bounds on every distinct segment by $\ln(1+z)\le z$.

In particular the unwrapped cumulative error on an infinite orbit
**converges exactly when the orbit never repeats**. Repetition gives
a positive contribution on each circuit. Without repetition the
bounded sums increase to a finite limit. The phases then differ by
$o(1)$ from an irrational rotation with a fixed adjusted initial angle.
Thus every escaping trajectory is equidistributed in these phases,
also on any fixed arithmetic subsequence of times. This gives no
equidistribution of parities or residues modulo an integer.

## 5. A computable shrinking target for the shortcut map

Let $L(x)=1+\lfloor\log_2 x\rfloor$, and use $\|\cdot\|$ for distance
to the nearest integer. Define

$$
 A=\left\{x\ge1:\left\|\log_3\frac{4x+1}{5}\right\|
                     \le\frac{12}{L(x)}\right\}.
$$

**Theorem.** Every positive $x$ visits $A$ within
$2\lfloor x^{1/4}\rfloor$ shortcut steps. This implies recurrence by
applying the assertion to every tail. Convergence on $A$ is equivalent
to Collatz.

Membership is decidable by raising $(4x+1)/5$ to the power $L(x)$
and comparing to $3^{jL(x)\pm12}$ around the two neighboring integer
logarithms $j$. The count through $X$ is $O(X/\log X)$. Discard the
first $\sqrt X$ inputs. The remaining radii are $O(1/\log X)$,
so each center $3^j$ in the ratio coordinate contributes
$O(1+3^j/\log X)$ integers. The centers up to a constant times $X$
sum geometrically.

**Proof of the time bound.** If $L(x)\le24$ the target holds at time
zero. Otherwise put $Q=\lfloor x^{1/4}\rfloor$. Choose coprime $p,q$
with $1\le q\le Q$ and $|q\beta-p|\le1/(Q+1)$. Two of
$0,\beta,\ldots,Q\beta$ are this close on the circle. Subtract
their indices and reduce the fraction. Integer separation gives

$$
 \frac1{Q+1}\ge|q\beta-p|
 \ge\log_3(1+2^{-q})>\frac1{3\cdot2^q}.
$$

Indeed $3^p$ is a different positive integer from $2^q$, and the
smaller relative logarithmic gap is on the upper side. It follows
that $\log_2 x<4q+7$, so $q\ge5$.

Follow the first $q$ inputs $T^jx$, $0\le j<q$. If any is below
$\sqrt x$, restart there. By induction on the positive starting
integer this costs at most $Q+2\lfloor x^{1/8}\rfloor\le2Q$ in
total, since $Q\ge64$.

Otherwise every input considered is at least $\sqrt x$. Replacing
$-\beta$ by $-p/q$ displaces these phases by at most $1/(Q+1)$.
The additional drift from $u$ is at most
$q/(4\sqrt x\ln3)<1/(4q)$. The rational orbit forms a translated
grid with spacing $1/q$, so one of the inputs $y$ satisfies

$$
 \|g(y)-g(1)\|<\frac1{2q}+\frac1q+\frac1{4q}=\frac7{4q}.
$$

Since $T(n)\le2n$, we have $L(y)\le5q+7$. For $q\ge5$ this gives
$7L(y)/(4q)\le12$, proving the visit.

**Shorter time with a published estimate.** Use the
[report's Rhin bound](../../research_report/sections/arithmetic_approximation.tex)
as stated in [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf).
The report records its original-source access limitation. Replace $Q$
by the smaller of its former value and $\lceil2L(x)^{13.3}\rceil$.
If the latter wins, $q\ge2$, $0\le p\le q$, and

$$
 q^{-13.3}\le |q\ln2-p\ln3|\le\frac{\ln3}{Q+1}
 < L(x)^{-13.3}.
$$

Thus $q>L(x)$, enough for the same grid argument. Each restart
reduces the bit length to at most $\lceil L(x)/2\rceil$.
Summing the costs gives $O(L(x)^{13.3})$ shortcut steps.

The filter shrinks with the integer's size and needs no conjecture
about divergence. A visit certifies a phase, with no guarantee of a
smaller integer or a bounded time from that phase to one. The
[adaptive landing set](../sparse-formalization-2026-12-12/README.md)
has a stronger counting bound. Recurrence of each set separately gives
no simultaneous visit to their intersection.
