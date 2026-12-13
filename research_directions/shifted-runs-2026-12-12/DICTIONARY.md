# Reusing arbitrary words on a growing trajectory

In the [record coordinates](RECORD.md), consider any finite integer
path using just the increasing steps

$$
 A(n)=3n/2\quad(2\mid n),\qquad
 B(n)=(9n+1)/8\quad(n\equiv7\bmod8).
$$

All logarithms are base two, and $\kappa=\log 3$. For a nonempty word
$W$ write $a,b$ for its numbers of A and B letters. Put
$t(W)=a+3b$ and $h(W)=a+2b$, the shortcut length and odd count.
Define $C_W$ by the affine formula

$$
 n'=\frac{3^{h(W)} n+C_W}{2^{t(W)}}.
$$

Thus $C_A=0$, $C_B=1$ and
$C_{UV}=3^{h(V)} C_U+2^{t(U)} C_V$.
For positive $C_W$ let $c(W)$ be the log of its largest divisor coprime
to six. Put $c(W)=0$ if $C_W=0$. In particular $c(A)=c(B)=0$.

## A bound charging each base word once

**Theorem.** Fix $d\ge1$ and $\epsilon>0$. Suppose a path from
$n>0$ has the form

$$
 W_1^{q_1}W_2^{q_2}\cdots W_e^{q_e},\qquad
 e\le d,\quad q_i\ge1,\qquad T=\sum_i q_i t(W_i).
$$

Let $\mathcal D$ be the set of **distinct** words among the $W_i$.
Uniformly over the words, their lengths, their order and the powers,

$$
 T\le \log\!\left(\frac n{3^{v_3(n)}}\right)
      +\sum_{W\in\mathcal D}c(W)+\epsilon(T+\log n)+O_{d,\epsilon}(1). \tag{1}
$$

One can instead use $\log n$ as input cost and only $\epsilon T$ in
the error. Indeed the latter version is automatic if $\log n\ge T$,
and otherwise follows by halving $\epsilon$ in (1).

The constant is ineffective. A block $W_i$ can have unbounded length
and internal complexity. Its cost is at most $\kappa h(W_i)$ since
$0\le C_W\le 3^{h(W)}-2^{t(W)}$ by induction. Choosing $n=2^T$
and the single block $A^T$ shows sharpness of the input coefficient.

* From a fixed input, a hypothetical infinite A/B path must spend
  asymptotically at least $1/\kappa$ of its shortcut length on distinct
  base words in **every** such description of a long prefix with bounded
  $d$. Indeed $\sum_{\mathcal D}t(W)\ge\sum_{\mathcal D} c(W)/\kappa$.
  In particular, only bounded prefixes can be concatenations of at most
  $d$ squares, since those have total distinct base length at most $T/2$.
* For example, take $U V U W V W$ with each base word consisting of
  $L/4$ A's and $L/4$ B's in any order. Here $T=6L$. We obtain
  $\log n\ge (6-9\kappa/4-o(1))L$, with leading coefficient above 2.43.
  Comparing only the two occurrences of $U$ by binary agreement gives
  $\log n\ge (1-2(3\kappa/4-1))L-O(1)$, with coefficient below 0.63.
  Indeed the two starts agree modulo $2^L$, are distinct and the second
  is at most $(n+1)2^{2(3\kappa/4-1)L}$. The joint bound uses repeated
  words even when their occurrences are separated by other words.
**Arbitrary numbers of pieces.** For every $\eta>0$,

$$
 T\ll_\eta 2^{\eta e}\left(\log n+\sum_{\mathcal D}c(W)\right).
$$

Choose $d\ge 1/\eta$ and group into batches of at most $d$ pieces.
Let $H$ be the log of the current input plus the **whole** dictionary
cost plus one. The version with full input cost gives a batch length
at most $3H/2+O_d(1)$ by taking $\epsilon=1/3$. If $n'$ is the result
of a batch of length $t$ on $n$, then
$n'+1\le(3/2)^t(n+1)$. Therefore the updated $H$ is at most
$2H+O_d(1)$ since $3(\kappa-1)/2<1$. Sum the geometric estimate over
$\lceil e/d\rceil$ batches, using $n\ge2$ on a nonempty path.
In particular, the one-letter bases $A,B$ cost zero. On any infinite
A/B path the number of switches divided by $\log T$ tends to infinity
by applying this estimate to maximal constant runs.

These statements concern uninterrupted growth. They do not force a
reset on an arbitrary path.

## The finite-dimensional estimate

We give the arithmetic step explicitly. It uses the
[fixed-form Subspace Theorem and unit facts in the report](../../research_report/sections/paper173_algebra.tex)
and the [Laurent box construction](../../research_report/sections/paper173_subspace.tex).
The following proof chooses a rational basis **after** forming the box.

Work on a sequence of positive integer scales $T\to\infty$ and put $S=\{\infty,2,3\}$.
Let $Y_0,\ldots,Y_p$ be a fixed number of nonzero rational $S$-integers
of ordinary height $2^{O(T)}$. Suppose

$$
 Z=Y_0+\sum_j a_j M_jY_{i_j},\qquad v_2(Z)\ge T-o(T), \tag{2}
$$

with a fixed finite list of indices and nonzero rational coefficients
$a_j$. The $M_j$ are positive $\{2,3\}$-units of height $2^{O(T)}$.
Allow $i_j=0$. Suppose each additional term satisfies
$|a_j M_jY_{i_j}|\le 2^{-\delta T}|Y_0|$ for some fixed $\delta>0$.
Then

$$
 T\le v_2(Y_0)+\sum_{i=0}^p
       \log\!\left(\prod_{v\in S}|Y_i|_v\right)+o(T). \tag{3}
$$

To prove (3), suppose there is a fixed positive fractional violation.
Extract a subsequence on which all normalized real log sizes of the
$Y_i$ and normalized exponents of the units have limits. Include $2^T$
as an extra generator. Stabilize equality of all unit monomials up to
constant unit factors by diagonal extraction, as in the report. Their
group modulo constant sequences is free abelian of finite rank $r\ge1$.
Choose positive unit lifts $\gamma_1,\ldots,\gamma_r$ of a basis.
Each $M_j$ becomes $\gamma^{f_j}$ times a fixed rational factor,
absorbed into $a_j$.

We use the following consequence of the report's two lemmas on
nonvanishing and real rates. For any fixed nontrivial rational linear
combination of distinct $\gamma^e$, its limiting normalized real log
size is the maximum of the rates of its terms, also on any further
subsequence. The finite-rank unit equation theorem first excludes
an exact relation by forcing a constant ratio of two terms.
An exponential loss relative to the maximum would then give an exact
relation by the Subspace Theorem with one real coordinate replaced
by the sum. This argument applies only to unit monomials.

Take a large **fixed** box $E=[-K,K]^r\cap\mathbb Z^r$ and let
$I=\{s\in E:s+f_j\in E\text{ for every }j\}$. The fraction
$|I|/|E|$ tends to one as $K$ increases. Form the list

$$
 Y_i\gamma^e,\qquad 0\le i\le p,\quad e\in E.
$$

After another diagonal extraction every rational linear relation on
this list either holds eventually or fails eventually. Choose a basis
modulo eventual equality by scanning the list in order of increasing
limiting normalized real log size. On ties take columns with $i=0$
first. Every discarded column is a fixed rational combination of
earlier basis columns.

**Every column $Y_0\gamma^e$ is retained.** Otherwise move all the
other anchor columns in its dependence to the same side. This side
still has the column's original rate by the unit fact, after dividing
out $Y_0$. Every term on the other side has strictly smaller rate.
This is impossible. In particular the retained dimension is at least
two, and no nontrivial fixed rational relation holds on an infinite
subsequence of the retained columns.

Use these retained columns as our vector. At all places start with
the coordinate forms. At 2 replace the coordinate for $Y_0\gamma^s$
by $\gamma^s Z$ for each $s\in I$, written as a fixed rational form
using (2) and the discarded-column expressions. Each replacement is
its original column plus a combination of strictly earlier columns by
the real gap in (2). Thus the forms remain independent.

Each original column has norm product $\prod_{v\in S}|Y_i|_v\ge1$
because the monomial is a unit and $Y_i$ is an $S$-integer. The log
of the new product is therefore at most

$$
 |E|\sum_i\log\!\left(\prod_{v\in S}|Y_i|_v\right)
 -|I|\big(T-v_2(Y_0)-o(T)\big).
$$

Since $v_2(Y_0)=O(T)$, a fixed fractional violation of (3) makes this
at most $-\eta T$ for some $\eta>0$ once the box is chosen large enough.
Its size stays fixed thereafter. The projective height of the retained
vector is at most the product of the ordinary coordinate heights,
hence at most $2^{C_K T}$. The Subspace Theorem forces a fixed
nontrivial rational relation on a subsequence, a contradiction.

## Applying the estimate

Suppose (1) fails with a fixed $\epsilon$ on an unbounded sequence.
As the other costs in (1) are nonnegative, $\epsilon\log n\le T$
along this sequence. Thus all coordinates below have height $2^{O(T)}$.
Extract a limit for $(\log n)/T$.

For a word write $M_W=2^{t(W)}/3^{h(W)}$ and $D_W=C_W/3^{h(W)}$.
The inverse identity is $n+D_W=M_W n'$, with $0\le D_W<1$ and
$M_W\le 2^{-(2\kappa/3-1)t(W)}$. Along the sequence fix the number of
pieces and equality pattern of the base words, and extract limits of
their lengths and powered lengths divided by $T$.

Call a base word short if $t(W)=o(T)$ along this subsequence. For
every other base word its power is bounded and can be taken constant.
Expand these bounded powers into individual copies. A short base still
represents its whole powered block, using

$$
 D_{W^q}=\frac{D_W}{1-M_W}(1-M_W^q).
$$

The rational numbers $D_W/(1-M_W)$ for short bases have ordinary
height $2^{o(T)}$. Multiply all equations below by a common positive
odd denominator $Q=2^{o(T)}$ clearing those fractions, for instance
the product of $3^{h(W)}-2^{t(W)}$ over the short bases.

For the resulting bounded list of blocks $V_1,\ldots,V_f$ and
successive inputs $n_0=n,\ldots,n_f$, the identity is

$$
 n+\sum_{i=1}^f M_{V_1}\cdots M_{V_{i-1}}D_{V_i}
   =M_{V_1}\cdots M_{V_f}n_f. \tag{4}
$$

After multiplying by $Q$, the right side has binary valuation at least
$T$. Short-base contributions split by the geometric formula into
unit multiples of coordinates of height $2^{o(T)}$. Omit zero terms.

If $\lim(\log n)/T>0$, use $Qn$ as anchor and one coordinate $QD_W$
per distinct long base with nonzero offset. All terms besides the
anchor have real rate at most zero, giving (2). In (3) the anchor's
cost including its binary valuation is at most
$\log(n/3^{v_3(n)})+o(T)$. The norm product for $QD_W$ costs
$c(W)+o(T)$ because powers of three cancel. This proves the required
contradiction in this case.

If $\log n=o(T)$, first drop any initial blocks of length $o(T)$,
still leaving $\log n_0=o(T)$ for the new start. The remaining length is
$T-o(T)$ and we only need to charge words that remain.
The first remaining block must be a single long base $V$. Indeed
integrality after $W^q$ implies

$$
 2^{q t(W)}\mid (3^{h(W)}-2^{t(W)})n_0+C_W,
$$

by following the affine map at its fixed point. The right side is
positive and at most $3^{h(W)}(n_0+1)$, ruling out a powered short
base of macroscopic length here.

Use $Q(n_0+D_V)$ as anchor, retaining $Qn_0$ separately so later
copies of $QD_V$ can be written as their difference. Every remaining
term contains a factor $M_V$, giving the required real gap. The anchor
cost in (3) is at most $c(V)+o(T)$. To see this, let $a$ count the
initial A's in $V$. Then $a\le\log n_0=o(T)$, so a B occurs and

$$
 D_V\ge (2/3)^a/9,\qquad v_2(C_V)=a.
$$

The latter follows by factoring off $A^a$ and using oddness of the
offset of a word starting with B. Hence
$\log C_V=\kappa h(V)+o(T)$. Also
$v_3(3^{h(V)}n_0+C_V)=v_3(C_V)$ since $0<C_V<3^{h(V)}$.
Thus the real numerator costs at most $\log C_V+o(T)$ and the
ternary factor supplies the full saving. The extra coordinate $Qn_0$
costs $o(T)$. Again (3) contradicts the violation.

## Relation to earlier work

For a single power the divisibility argument above is elementary,
as in the [report's treatment of fixed periodic centers](../../research_report/sections/chronological_approximants.tex).
The [literature review](../../research_report/sections/rstation_review.tex)
records Paper 15's claimed effective bound using periodic pieces
and a dictionary of odd-step exponent words. That bound tracks
growing piece counts. For (1) the number of pieces is fixed, the
input is an integer, and only the two increasing record letters
are allowed. This gives coefficient one on both the log input
and the sum of the coprime offset costs. The proof uses the unit
and box lemmas behind the report's analysis of Paper 173. In (2)
one dominant term suffices, so the real-size ordering keeps every
anchor translate directly. This avoids the moving-basis denominator
loss that would obstruct the stated coefficient.

In fact (3) applies directly to the fixed-coordinate interface in
[the report's final Subspace Theorem argument](../../research_report/sections/paper173_subspace.tex).
There the $p+1$ coordinates each have height at most $2^{C_0 k}$,
and the unscaled expression
$Y_0-\sum_{j<N}M_jY_{R_j}+\sum_{j<N}M_{j+1}Y_{Q_j}$
has binary valuation at least $(w_N-o(1))k$ by the orbit identity.
Drop zero terms. Fix a cutoff $N$ with
$w_N>(p+2)C_0+2$, possible by the stated hypotheses, and take
$T=\lfloor(w_N-1)k\rfloor$. The report's strict real gap relative
to $Y_0$ remains a fixed positive fraction of $T$ for this choice.
The right side of (3) is at most $(p+2)C_0 k+o(k)$, a contradiction.
This uses the report's geometric hypotheses unchanged. The shorter
arithmetic argument still uses the finite-rank unit equation theorem
and the Subspace Theorem.

The input height in (1) matters. For each $q\ge1$ one can take
$n=5\cdot3^s$ with $n\equiv-1\bmod 2^{3q}$, giving $q$ steps B.
Indeed the powers of three modulo $2^k$ for $k\ge3$ are precisely
the units congruent to 1 or 3 modulo eight, by the order $2^{k-2}$
from repeated squaring. The target $-1/5$ is 3 modulo eight.
Here the stripped input cost is $\log 5$ and $c(B)=0$. Thus replacing
$\epsilon(T+\log n)$ by $\epsilon T$ while keeping the stripped input
would be false.

Run [check_dictionary.py](check_dictionary.py) to verify the finite
identities and examples. The asymptotic proof relies on the cited
theorems.
