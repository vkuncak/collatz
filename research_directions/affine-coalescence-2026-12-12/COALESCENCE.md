# Coalescence of affine pairs for the shortcut Collatz map

Throughout, $T(v)=v/2$ at even inputs and $(3v+1)/2$ at odd inputs.
Two paths **coalesce** if they agree at the same shortcut time. Here we
prove a stronger event on a full binary residue class at once.

## Theorem A

Let $d\ge0$ and $b$ be integers. Compare $X$ and $Y=3^dX+b$.
At depth $n$ call a class of $X$ modulo $2^n$ successful when
$T^nX=T^nY$ **identically** on that class. Write $p_n(d,b)$ for
the fraction of unsuccessful classes. There are absolute positive
constants $C,c$ such that for $n\ge1$
$$
 p_n(d,b)\le \frac{C(1+d+\log(1+|b|))}{\sqrt n}.
$$
If $(d,b)\ne(0,0)$, then $p_n(d,b)\ge c/\sqrt n$.

Consequently almost every positive integer $X$, in natural density,
has an actual coalescence with $3^dX+b$. Discard the finitely many
nonpositive starts. In any interval of $M$ consecutive integers the
number without such an identity by time $\lfloor\log_2 M\rfloor$ is
$O(M(1+d+\log(1+|b|))/\sqrt{\log M})$, uniformly for $M\ge2$.
The same estimate holds on any $M$ consecutive terms of a progression
of odd step. A finite list of comparisons works simultaneously by
summing upper bounds.

The lower bound concerns identities on whole cylinders by time $n$.
A single integer can have an accidental earlier intersection.
No claim of global termination or priority in the literature is made.

## 1. Revealing the binary digits

Take $X$ with independent fair binary digits starting at the units bit.
Equivalently use Haar probability on $\mathbb Z_2$. A calculation
through $n$ steps uses only the low $n$ digits. On each cylinder the
two iterates are affine in the unused binary tail $U$ with positive
slopes $3^i$ and $3^j$ and integral intercepts. Initially $i=0,j=d$.
Each odd step adds one to its exponent. The two next parities are
therefore individually fair conditional on the digits revealed so far,
and either equal or opposite, as determined before revealing the next
digit. All subsequent stopping arguments use this filtration. At a
finite stopping time the unused digits are again independent and fair,
by partitioning according to the stopped prefixes.

Sort the two states by exponent, breaking ties in either fixed order.
Write them as $P,Q$ with
$$
 Q=3^D P+B,\qquad D=|i-j|,\quad B\in\mathbb Z,\quad H=|B|/3^D.
$$
All three quantities are known before the next digit. The real number
$H$ measures the **intercept**, never the size of a 2-adic input.
Success is equivalent to $D=H=0$, which is absorbing. Indeed on a
cylinder equality on every positive lift is equivalent to equality
of both affine coefficients.

## 2. The exponent gap

At $D=k>0$ an even $B$ gives equal parities and no change in $D$.
An odd $B$ gives opposite parities and sends $D$ to $k-1$ or $k+1$
with probability $1/2$ each. The decision to move is known before
the fair choice. At zero, opposite parities always send $D$ to 1.

The waiting times at positive levels need care. From any entry to
$k>0$, having equal parities for the next $s$ steps is equivalent to
$$
 (3^k-1)P+B\equiv0\pmod {2^s}.
$$
Indeed equality of length-$s$ parity words is equivalent to equality
modulo $2^s$, by induction using the odd slope on each cylinder.
Since $P$ is conditionally uniform, the probability is at most
$\min(1,2^{v_2(3^k-1)-s})$. Thus the time through the next move is
finite almost surely with conditional mean at most
$$
 w_k=v_2(3^k-1)+2\le4+v_2(k).
$$
For odd $k$ the valuation is 1. For even $k$ it is $2+v_2(k)$ by
successive squaring. In particular $\sum_{k=1}^m w_k\le5m$.

Ignoring these waits gives exactly simple symmetric random walk on
the positive integers up to its first visit to zero. From $d>0$ the
probability to hit $m>d$ before zero is $d/m$ by the linear harmonic
function. The walk exits this finite interval almost surely since a
block of $m$ downward choices suffices. Letting $m$ grow gives return
to zero almost surely. The expected number of visits to $k$ before
zero in this embedded walk is $2\min(d,k)$. Indeed the hitting
probability is $\min(1,d/k)$ and on every visit the probability of
hitting zero before returning is $1/(2k)$.

Count each actual step at its level **before** the step. Conditional
on any initial state at level $d>0$, for the first hitting time
$\sigma$ of zero we have
$$
 \mathbb E\sum_{s<\sigma}\mathbf1_{D_s=k}
 \le 2\min(d,k)w_k. \tag{1}
$$
This uses the mean bound on entry to each visit, with no assumption
of independence of its length from the path. Put $m=\lceil\sqrt n\rceil$.
For $d<m$, the expected time before hitting 0 or $m$ is at most
$2d\sum_{k<m}w_k\le10dm$. After hitting $m$ first, charge at most
$n$ more steps. Hence, including $d\ge m$ by the trivial bound $n$,
$$
 \mathbb E\min(\sigma,n)\le 21d\sqrt n. \tag{2}
$$
For a **next** visit to zero starting at zero, one step either returns
immediately or leaves level 1 to handle. The analogous bound is
$22\sqrt n$.

## 3. A contraction that survives the return time

Let $a,c$ be the parities of $P,Q$ respectively. If $D>0$ the order
does not reverse in one step, and $D'=D+c-a$. With this orientation
$$
 \frac{B'}{3^{D'}}=\frac{3^a}{2}\frac{B}{3^D}
                +\frac{c/3^{D'}-a}{2}.
$$
A tie can reverse the sign without affecting $H'$. At $D=0$ equal
parities multiply $H$ by $3^a/2$ and opposite parities give
$H'\le H/2+1/6$ after sorting. Thus with
$\lambda=(1+\sqrt3)/(2\sqrt2)<1$,
$$
 \mathbb E(\sqrt{H'}\mid\text{past})\le\lambda\sqrt H+1.
$$

Choose $q=(1+\lambda)/2$ and put $V=q^D\sqrt H$, $\eta=\lambda/q<1$.
Since the level changes by at most one,
$$
 \mathbb E(V'\mid\text{past})\le\eta V+q^{D-1}. \tag{3}
$$
For the first visit to level zero from a positive level, or the next
visit from zero, call the stopping time $\tau$. Sum (3) up to
$\min(n,\tau)$, keeping the negative drift $-(1-\eta)V$ on the first
step and discarding it on subsequent steps. By (1) the total expected
additive cost is bounded independently of the initial state by
$$
 K=q^{-1}+\sum_{k\ge1}2k w_k q^{k-1}<\infty .
$$
Fatou's lemma and almost sure finiteness of $\tau$ give
$$
 \mathbb E\sqrt{|B_\tau|}\le \eta V_0+K. \tag{4}
$$
The factor $q^D$ is important. The unweighted return time has infinite
mean in an excursion, so a uniform one-step additive cost would not
suffice.

## 4. From recurrence to an identity

At successive visits to zero put $R=\sqrt{|B|}$. By (4),
$\mathbb E(R'\mid\text{past})\le\eta R+K$ at the next visit.
For $F(R)=\log(1+R)$, Jensen's inequality bounds its expected increment
by
$$
 \log\frac{1+\eta R+K}{1+R}.
$$
Choose a constant $A$ so this is at most $-\epsilon<0$ for $R>A$.
Summing the stopped drift up to $m$ visits, then sending $m$ to
infinity, bounds the expected number of transitions to $R\le A$ by
$F(R_0)/\epsilon$.

Every integer offset there can be killed with positive probability.
Reorient the pair at a tie as $P,P+b$ with $b=|B|$.

* For even $b>0$ choose $P$ even, giving gap $b/2$ at the next tie.
* For $b\equiv3\pmod4$ choose $P$ even, then $T(P)$ odd. The second
  path is odd then even. The new gap is $(3b-1)/4$.
* For $b\equiv1\pmod4$, $b>1$, choose $P+b$ even, then $T(P+b)$ odd.
  The other path is odd then even. The new gap is $(3b+1)/4$.
* For $b=1$ take $P\equiv4\pmod8$. The paths from $8u+4,8u+5$
  both reach $3u+2$ after three steps with one odd input each.

All choices fix fair bits, and each positive gap decreases at the
end of a prescribed block. Thus from the finite set $R\le A$ there
are absolute $J<\infty,p>0$ giving probability at least $p$ of
absorption in the next $J$ visits. Run a trial of $J$ visits, counting
additional visits after absorption as free. At trial end (4) iterated
bounds the unconditional mean of $R$ by $A+K/(1-\eta)$, conditionally
on the trial's starting history. The mean cost in visits to return to
the finite set after a failed trial, **weighted by failure probability**,
is therefore uniformly bounded by the drift estimate and Jensen.
The probability of needing trial $j$ is at most $(1-p)^{j-1}$.
Summing gives an absolute bound for the expected number of visits
from the finite set until absorption.

In total, from $D=0$ the expected number of transitions between visits
until success is $O(1+\log(1+|b|))$. If starting at $D=d>0$, apply
(4) and Jensen at the first hit to get the same bound for subsequent
transitions. For the actual time $\mathcal T$ of success, truncate
each interval separately at $n$. The decision to start another
interval is made at the preceding visit, so (2) and its return version
give
$$
 n\,\Pr(\mathcal T>n)\le\mathbb E\min(\mathcal T,n)
 \le C(1+d+\log(1+|b|))\sqrt n .
$$

## 5. The lower bound and the integer conclusion

From any positive level the first hit takes at least as many steps
as for the embedded walk starting at 1, by coupling the increments.
By reflection, the chance the latter avoids zero for $n$ moves is
$\binom{n}{\lfloor n/2\rfloor}/2^n\gg n^{-1/2}$ (count paths from
zero staying nonnegative by subtracting the paths reflected at their
first visit to $-1$ and summing over endpoints). At $D=0,b\ne0$ the
first $v_2(b)$ steps keep equal parities and reduce that valuation by
one each time. The next step leaves for level 1. Success beforehand
is impossible. This gives the asserted lower bound.

The probability at time $n$ is exactly a fraction of $2^n$ classes.
For $n=\lfloor\log_2 M\rfloor$ each occurs at most twice on $M$
consecutive terms of an odd-step progression. A successful cylinder
is an affine identity on all its positive lifts, giving the stated
ordinary-integer conclusion without any assertion about the digit
distribution of one fixed integer. $\square$
