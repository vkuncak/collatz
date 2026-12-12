# Direct descent beyond the free binary digits

This resolves the **relative** test posed in the
[report](../../research_report/sections/sufficient_ascent.tex) and
[Guide Section 6.8, equation (6.11)](../../guide/parts/06_density.md).
The proof uses the rational Subspace Theorem. The exponents below
are asymptotic. No numerical threshold for the start of the estimates
is supplied.

Put $\kappa=\log_2 3$, $\Delta=1-\kappa/2>0$. Write $o_t(m)$ for
the number of odd inputs in the first $t$ shortcut steps from $m$.

## Theorem D. The specified relative test

For $h=\lfloor B/3\rfloor$, $N=2^{B-h}$ and $N<a\le2N$ put
$$
 x=2^h a-1,\quad m=T^h x=3^h a-1,\quad q=2B-h.
$$
For every fixed $\delta>0$ the fraction with
$$
 \max_{0\le t\le q}|o_t(m)-t/2|\ge\delta B
$$
is exponentially small in $B$. In particular, **all but an
exponentially small relative fraction have $T^{2B}x<x$**.
The actual first descent time $\tau(x)=\min\{i>0:T^i x<x\}$,
with value infinity on failure, satisfies, for every fixed $\epsilon>0$,
$$
 \left|\tau(x)-\frac{\kappa}{2-\kappa}h\right|\le\epsilon B
$$
outside an exponentially small relative exception. In particular
$\tau(x)/B$ concentrates at $\kappa/(3(2-\kappa))$, about 1.273.
The target remains the original $x$.

We prove a progression theorem first. No independence is assumed
after exhausting the parameter's binary digits.

## 1. The arithmetic estimate

Use the [rational Subspace Theorem as stated in the report](../../research_report/sections/paper173_algebra.tex)
(Schlickewei, see [Bilu, Theorems 2.3 and 2.3′](https://arxiv.org/abs/0907.2098v1)).
In dimension two choose the places $\infty,2,3$. Use the fixed forms
$X,X-Y$ at infinity and $X,Y$ at both finite places. Each pair is
independent. For nonzero integer vectors with
$$
 |X|\,|X-Y|\,|XY|_2\,|XY|_3
 \le H_{\rm pr}(X,Y)^{-\xi}
$$
for fixed $\xi>0$, there are only finitely many possible projective
directions. Here $|p|_p=1/p$ and the projective height is the maximum
absolute coordinate after dividing out the gcd.

**Lemma.** Fix $C,\gamma>0$. For integers $u,t,s,\ell$ with
$0\le u\le CB$, $1\le t,s,\ell\le CB$ suppose
$$
 s\le\ell-\gamma B,\qquad t+s\le\ell+\kappa u-\gamma B. \tag{1}
$$
Write $N=2^\ell$, $Q=2^s$, $v=t+s$, $\alpha=3^u/2^v$.
For sufficiently large $B$ every arc of length $1/Q$ on the unit
circle contains $\{\alpha a+\beta\}$ for at most $8N/Q$ integers
$a$ from any interval of $N$ consecutive integers, uniformly in
the shift $\beta$.

**Proof.** We first exclude
$$
 1\le l\le Q,\qquad |\alpha l-p|\le1/N,\qquad p\in\mathbb Z. \tag{2}
$$
The second condition in (1) implies $\alpha N\ge2^{\gamma B}$,
so $p>0$. For $X=3^u l$, $Y=2^v p$ we have $X\ne Y$, since $l<2^v$.
The Subspace Theorem product is at most
$$
 3^u l\,(2^v/N)\,2^{-v}3^{-u}=l/N\le2^{-\gamma B}.
$$
Both coordinates are at most $2^{C'B}$ for a constant $C'$ depending
only on $C$. Take $\xi=\gamma/(2C')$. Along any unbounded sequence of
violations the vectors lie on a fixed line after passage to a
subsequence. Yet $|1-Y/X|\le1/(\alpha N)\to0$, so this line must
be $X=Y$, already excluded. This proves (2) impossible uniformly.

Dirichlet's pigeonhole argument gives a reduced $p/l$ with
$1\le l\le N$ and $|\alpha-p/l|\le1/(Nl)$ (reduce the fraction
after approximation). By the exclusion $l>Q$. Absorb the beginning
of the interval into $\beta$. Replacing $\alpha$ by $p/l$ over
the next $N$ terms moves each point by at most $1/l$. In every
block of $l$ consecutive terms the rational grid meets the enlarged
arc at most $l/Q+3$ times. Thus the count is at most
$(N/l+1)(l/Q+3)\le8N/Q$. $\square$

This use of the theorem involves no moving forms. Both the real
small difference and the two divisibilities are needed. The gap in
the second inequality of (1) excludes approximation by zero.

## 2. A uniform theorem for progressions

**Theorem E.** Fix $C,\rho>0$. Let $0\le p,\ell,F\le CB$ be
integers with
$$
 \ell\ge\rho B,\qquad \ell+\kappa p-\Delta F\ge\rho B. \tag{3}
$$
Consider $m=3^p a+c$ over any interval of $N=2^\ell$ consecutive
integer parameters $a$, with an arbitrary common integer $c$ and all
$m>0$. For every fixed $\delta>0$, outside a relative fraction
$O_{C,\rho,\delta}(e^{-c_0 B})$, $c_0=c_0(C,\rho,\delta)>0$,
$$
 \max_{t\le F}|o_t(m)-t/2|<\delta B. \tag{4}
$$
Moreover for every prescribed $\zeta>0$ one can simultaneously have
$$
 0\le T^t m-3^{o_t(m)}m/2^t\le 2^{\zeta B}\qquad(0\le t\le F) \tag{5}
$$
with constants allowed to depend also on $\zeta$. All constants are
uniform over the interval and the translate. The scale $B$ need not
be the bit length of $m$.

### Affine corrections

For a binary block $w$ of length $s$ let $W(w)$ be the maximum of
$\kappa o(v)-|v|$ over its suffixes $v$, including the empty suffix.
Concatenation satisfies $W(ww')\le W(w)+W(w')$. Expanding the affine
recursion, each odd letter contributes one half times the multiplier
of the following suffix. Hence a block of length $t$ has additive
correction at most $t\,2^{W(w)}$. On a uniform length-$s$ word the
fraction with $W(w)>r$ is at most $(s+1)2^{-r}$, since each fixed
suffix multiplier $3^{o(v)}/2^{|v|}$ has expectation one. Also the
fraction with some prefix odd count off its half-length by at least
$\beta B$ is at most $2s\exp(-2\beta^2 B^2/s)$ by Hoeffding.
These are counts of formal words.

### Counting the next block on actual inputs

Suppose $t$ steps have been taken, with $j=o_t(m)$, $W\le R$ on
the past word. Then
$$
 T^t m=3^{p+j}a/2^t+3^jc/2^t+E,\qquad 0\le E\le t2^R .
$$
Fix a particular next word of length $s$. This means that the
integer $T^t m$ has one prescribed residue modulo $2^s$. Indeed
each binary word determines one class, since on a fixed cylinder
the two lifts have opposite next parities. Divide the display by
$2^s$. For fixed $j$, the unknown correction confines the fractional
part of the linear expression to an arc of length at most
$t2^R/2^s$, covered by at most $2+t2^R$ arcs of length $2^{-s}$.
Use the lemma with $u=p+j$ whenever (1) holds, enlarging $C$ there
to bound $u$. Summing over at most $t+1$ possible $j$ gives
$$
 \frac{\#\{\text{retained parameters with next word in }\mathcal B\}}N
 \le 8(t+1)(2+t2^R)\frac{|\mathcal B|}{2^s}. \tag{6}
$$
Here retain only histories satisfying the stated bounds and (1).
We enlarge to the entire parameter interval for each $j$. We never
divide by the number of previously retained parameters or sum over
exponentially many previous words. At $t=0$, $s\le\ell$ suffices
for the exact uniform word count by oddness of $3^p$.

### Iteration

Divide the $F$ steps into blocks of length at most
$\lfloor\rho B/4\rfloor$, taking full blocks except possibly the last.
There are at most a fixed $J$ depending only on $C,\rho$ for all
large $B$. The empty horizon is trivial. Choose $\beta>0$ with
$J\beta<\min(\delta,\rho/(4\kappa))$. Require every block prefix
to have odd count within $\beta B$ of half its length. On a history
retained so far,
$$
 \ell+\kappa(p+j)-t
 \ge \ell+\kappa p-\Delta t-\kappa J\beta B\ge 3\rho B/4.
$$
Thus (1) holds for every next block when $t>0$, with $\gamma=\rho/2$.

Choose a small fixed $r>0$ and set $R_i=(2^i-1)rB$. Before block
$i+1$ retain $W\le R_i$ on the concatenated history, starting with
$R_0=0$. Discard the next block if its own $W>R_i+rB$ or the
prefix deviation test fails. The retained concatenation has
$W\le2R_i+rB=R_{i+1}$. By (6) and the formal counts, the discarded
fraction of the **original** sample at this step is at most
$$
 \operatorname{poly}(B)\left(2^{-rB}
          +2^{R_i}\exp(-2\beta^2 B/C)\right).
$$
Take $(2^J-1)r<\min(\zeta/2,\beta^2/(C\ln 2))$. The sum over the
fixed number of blocks is exponentially small. For a time inside
a block, $W$ of its unfinished prefix need not be bounded by $W$
of the complete block. To ensure (5) use the same test on **every
prefix** of each new block, adding only a factor $s+1$ by the union
bound over prefixes. Then $t2^{R_J}\le2^{\zeta B}$ eventually, and
the prefix deviation tests imply (4) by summation. $\square$

## 3. The original target and the clock

Apply Theorem E with $p=h$, $\ell=B-h$, $F=q$, $c=-1$. Condition
(3) holds, for instance with $\rho=1/2$ for all sufficiently large
$B$, because $\ell+\kappa h-\Delta q=(7\kappa-6)B/6+O(1)$.
The parameters in the question give precisely the interval
$N<a\le2N$. This proves the tail claim of Theorem D.

The first $h$ steps increase strictly. Here
$\log_2(m/x)=(\kappa-1)h+O(1)$ uniformly. Equations (4) and (5) with
$\zeta=1/2$ imply for every $t\le q$
$$
 2^{(\kappa-1)h-\Delta t-\kappa\delta B-O(1)}
 \le \frac{T^t m}{x}
 \le 2^{(\kappa-1)h-\Delta t+\kappa\delta B+O(1)}+2^{-B/2}.
$$
The zero of the main exponent occurs at
$h+t=\kappa h/(2-\kappa)$. Choose $\delta$ smaller than
$\epsilon\Delta/(3\kappa)$, decreasing $\epsilon$ first if needed
to keep this window strictly inside $(h,2B)$. The lower bound rules
out every earlier descent before the window. The upper bound gives
descent by its right endpoint, rounding inward by at most one step,
and still gives $T^{2B}x<x$. This proves Theorem D. $\square$

## 4. Scope and extensions

* The same proof gives the first-descent concentration for **every**
  fixed $0<\alpha<1$, $h=\lfloor\alpha B\rfloor$. Take $F$ to be
  $\lceil(\kappa-1)h/\Delta+\epsilon' B\rceil$ with small fixed
  $\epsilon'>0$. Then $\ell+\kappa h-\Delta F=B-\Delta\epsilon' B+O(1)$
  and $\ell\ge(1-\alpha)B$. Use $\epsilon'<\epsilon$.
  The argument is uniform also when the ratio stays in a compact
  subinterval of $(0,1)$.
* One may restrict these exponentially small exceptions to
  $x\equiv20\pmod{27}$ at a cost of a bounded factor, since there
  are $N/27+O(1)$ such starts. A drop by a factor greater than
  $2^{17}$ gives a [smaller member on the endpoint's dyadic ray](../../research_report/sections/sufficient_arithmetic.tex)
  via a nonnegative lift exponent at most 17. The exponential margin
  at the later test time permits this.
* More generally any prescribed initial parity word of length $h$
  with $p$ odd letters, on $x=x_0+2^h a$, gives $T^h x=3^p a+c$.
  Thus Theorem E controls its following word whenever (3) holds.
  It allows an arbitrary translate, including one depending on $B$.
* No result here covers a single Mersenne start with no free parameter
  bits. The proof requires $\ell$ bounded below by a positive fraction
  of the scale. Neither (6.11) nor the concentration of first descent
  can by itself eliminate one prescribed exception.
