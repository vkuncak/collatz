# The next arithmetic interface: fixed coordinates, actual groups, and their limits

## Result and status

The audited argument supplies an abstract sufficient condition that does
not explicitly mention factor complexity. It needs a **fixed finite list
of affine coordinates**, a strict real-size gap, and actual group
boundaries separated on the scale of the input's logarithmic height.
This note states that condition precisely and explains its application
obligations for the residual checkpoint \(H_r\).

It also gives two rigorous obstructions to tempting shortcuts:

1. Uniform \(O(k)\) logarithmic heights of arbitrarily many moving
   coefficients cannot replace the fixed-list condition. An explicit
   non-Collatz affine recurrence satisfies the proposed height, sign,
   integrality, no-descent, and growing-divisibility conditions anyway.
   It can start at the exact \(H_r\).
2. Small logarithmic height does not place a moving rational sequence
   in a chosen finite-expression field. In particular,
   \(\lfloor\sqrt2\,2^k\rfloor\notin\mathbb Q(2^k)\), even after
   restriction to an arbitrary infinite set of scales.

The sufficient condition remains unproved for the actual residual
trajectories. These are interface results and countermodels to weakened
assumptions, not a Collatz counterexample or a new descent claim.

## 1. An abstract finite-coordinate contradiction

Let \(k\to\infty\) along an infinite sequence. Take a fixed finite
list \(Y_0(k),\ldots,Y_d(k)\) of rational S-integers for
\(S=\{\infty,2,3\}\), with

\[
H(Y_i(k))\le2^{C_0k}
\quad\text{for one fixed }C_0.
\tag{1}
\]

Let \(M_j(k)\), for each fixed \(j\ge0\), be a positive
\(\{2,3\}\)-unit sequence of logarithmic height \(O_j(k)\).
After extraction, suppose the normalized valuations of every \(M_j\)
have limits and

\[
w_N=\lim_k v_2(M_N)/k\longrightarrow\infty.
\tag{2}
\]

Assume there are fixed labels \(R_j,Q_j\) from the finite list, a
real number \(\beta\), and \(\delta>0\), with

\[
\lim_k k^{-1}\log_2|Y_0|=\beta,
\quad
\limsup_k k^{-1}\log_2|M_jY_{R_j}|\le\beta-\delta,
\quad
\limsup_k k^{-1}\log_2|M_{j+1}Y_{Q_j}|\le\beta-\delta
\tag{3}
\]

for every fixed \(j\). Zero terms have rate \(-\infty\).
Finally, suppose that for every fixed \(N\) and all sufficiently
large scales,

\[
Y_0-\sum_{j<N}M_jY_{R_j}
      +\sum_{j<N}M_{j+1}Y_{Q_j}=E_N,
\qquad v_2(E_N)\ge v_2(M_N).
\tag{4}
\]

**Proposition 1.** These data cannot coexist, assuming the classical
finite-rank unit-equation and rational S-integer Subspace Theorems.

**Proof.** The stabilization, persistent basis, and real-size-adapted
basis construction use only (1)--(3). They give a fixed common clearer
\(D\), one basis index, and a fixed greatest monomial surviving every
finite truncation of (4). Their valuation cost \(C_1k\) is fixed
before \(N\). By (2), choose \(N\) with
\(w_N-C_1>2(C_0r+1)\), where \(r\) is the fixed basis rank.
The shifted Laurent-box argument in `SUBSPACE_AUDIT.md` now applies to
the right side \(D E_N\). Its valuation is at least
\(v_2(D)+v_2(M_N)\), which is exactly the remainder estimate used
there. The resulting fixed rational relation contradicts basis
independence on every infinite restriction. If necessary, include any
fixed \(M_j\) with \(w_j\ne0\) in the Laurent subgroup to ensure
positive rank; (2) guarantees one. No particular Collatz formula is
used in this final contradiction. \(\square\)

The list in (1), its size, and its constant are fixed **before the
cutoff is chosen**. Although each individual coordinate can vary with
the scale, its identity in the finite list cannot be chosen anew for
each occurrence without a proved finite description.

## 2. A sufficient interface using actual affine groups

Here is how an actual trajectory could supply Proposition 1 without a
factor-count theorem. Consider trajectory segments with initial states
\(x(k)\), unbounded scale \(k\), and growing available horizon.
For each fixed \(j\), require actual boundary times \(t_j(k)\)
eventually defined in the segment, with

\[
t_j(k)=O_j(k),\qquad
t_{j+1}(k)-t_j(k)\ge a k
\quad\text{for one fixed }a>0.
\tag{5}
\]

Write \(M_j=2^{t_j}3^{-e(t_j)}\), where \(e(t)\) is the actual
odd count. Then the slopes have logarithmic height \(O_j(k)\), and
their two-adic rates satisfy \(w_N\ge aN\) after extraction.

Require a fixed finite list of rational pairs
\((R_\lambda(k),Q_\lambda(k))\). For every actual group word
\(W_j=w[t_j:t_{j+1}]\), prove the affine identity

\[
I_{W_j}(z)=R_{\lambda_j}
        +\frac{M_{j+1}}{M_j}(z-Q_{\lambda_j}).
\tag{6}
\]

The labels may initially vary with the scale; finite-label diagonal
extraction makes each fixed-index label constant. For the initial
actual prefix \(W_*\) ending at \(t_0\), put
\(G_*=g(W_*)\). Choose one positive integer \(\Delta_k\) that
clears the source and coordinate denominators outside S, with all
coordinates

\[
Y_0=\Delta_k(x-G_*),\quad
Y_{R,\lambda}=\Delta_k R_\lambda,\quad
Y_{Q,\lambda}=\Delta_k Q_\lambda
\tag{7}
\]

satisfying the fixed-list height bound (1). Prove the strict weighted
real gap (3) for this same list. In particular, a height bound for
\(R_\lambda,Q_\lambda\) alone does not prove (3).

Substituting the actual endpoint in (6), multiplying by \(M_j\),
and telescoping gives (4), with

\[
E_N=\Delta_kM_Nx_{t_N}.
\]

The endpoint has an odd denominator, so it is two-integral, as is
\(\Delta_k\). Thus the required remainder divisibility is exact.
This proves that a sequence of non-descending segments admitting all
these uniform data is impossible.

Low factor complexity is one mechanism for obtaining (5)--(7), the
small phase anchors, and the weighted gap. Another arithmetic identity
could conceivably obtain them without a factor-count estimate. The
present audit does not prove that this premise is strictly weaker than
every suitable low-complexity premise on these actual trajectories.
It isolates a more abstract sufficient interface; its usefulness
depends on verifying it by a new mechanism.

## 3. Why the two automatic groupings do not supply the interface

**One shortcut step per group.** There are only two inverse affine
maps, \(I_0(z)=2z\) and \(I_1(z)=(2z-1)/3\), so the coordinate
description is finite. But at a fixed cutoff \(N\), \(t_N=N\),
and therefore

\[
\lim_{k\to\infty}v_2(M_N)/k=0.
\]

The necessary growing normalized endpoint valuation is absent.

**One block of length \(k\) per group.** Here \(t_N=Nk\) gives
the required valuation gain. Each inverse offset has logarithmic
height \(O(k)\), uniformly over all such blocks. However, there
can be \(2^k\) different offsets: the map
\(W\mapsto I_W(0)=g(W)\) is injective among words of the same
length, by uniqueness of finite parity cylinders. Thus the height
bound does not supply a fixed finite coordinate list.

Including the first \(N\) offsets in a new list after selecting
\(N\) reverses the proof's choice order. The basis rank and its
clearer then depend on the very cutoff intended to overwhelm their
cost. A quantitative argument controlling that growth could be a new
theorem, but it is not the audited fixed-list theorem.

## 4. A signed affine countermodel with bounded coefficient heights

The following construction proves that uniform height bounds alone
cannot fill the preceding gap.

For an integer scale \(k\ge1\), set

\[
B=2^k,\qquad C=3^k,\qquad q=B/C\in(0,1),
\qquad M_j=q^j.
\]

Start with a positive integer \(x_0\ge B\). Define

\[
u_j=(-x_j)\bmod B\in\{0,\ldots,B-1\},\qquad
x_{j+1}=C\frac{x_j+u_j}{B}
       =C\left\lceil\frac{x_j}{B}\right\rceil.
\tag{8}
\]

**Proposition 2.** For every scale and every \(N\ge1\), the
construction has all of the following properties:

\[
x_{j+1}\ge(C/B)x_j>x_j\ge x_0,
\qquad 0\le u_j<B,
\qquad H(-u_j)\le B,
\tag{9}
\]

where \(H(0)=1\), and

\[
x_j=-u_j+q x_{j+1},\qquad
x_0+\sum_{j<N}M_ju_j=M_Nx_N,
\qquad
v_2(M_Nx_N)\ge Nk.
\tag{10}
\]

In particular its inverse offsets are nonpositive, all states are
positive integers that never descend, all offset heights are bounded
by \(2^k\), and the endpoint divisibility grows arbitrarily fast
with the cutoff on the normalized scale.

**Proof.** The residue choice makes \(x_j+u_j\) divisible by \(B\),
so the next state is an integer. The ceiling is at least \(x_j/B\),
and \(C/B>1\), proving (9). The affine identity in (10) is (8)
rearranged. Multiply it by \(M_j\) and telescope. Finally
\(v_2(M_N)=Nk\) because \(C\) is odd and \(x_N\) is integral.
\(\square\)

For the particularly simple start \(x_0=B\), \(u_0=0\). All
later weighted offsets satisfy

\[
0\le M_ju_j<Bq^j\le B^2/C\quad(j\ge1).
\]

Their real rates are at most \(2-\log_2 3<1\), whereas the source
has rate one. Thus even a uniform positive real gap coexists with
all the properties (9)--(10). The moving offset list is not bounded
in the manner required by Proposition 1.

### The countermodel can start at the exact residual checkpoint

Let \(k=L_r=2\cdot3^r+1\), \(r\ge1\), and use

\[
x_0=H_r=\frac{3^{L_r+2}+c_r}{64},\qquad
c_r=\begin{cases}29,&r\text{ odd},\\13,&r\text{ even}.\end{cases}
\tag{11}
\]

This is the actual canonical integer checkpoint. It satisfies
\(B<H_r<C\). The first inequality holds already at \(L=7\)
and persists because \((3/2)^L\) increases; the second follows
from \(9C+29<64C\). Its real rate is \(\log_2 3\).

Apply (8) to this exact start. Every \(M_ju_j\) is less than \(B\),
so its real rate is at most one. The uniform gap is now at least
\(\log_2 3-1>0\), including the first term. Every state remains
above \(H_r\), while the endpoint has at least \(Nk\) binary
orders of divisibility. The initial state's short-unit formula therefore
does not by itself repair the missing description of moving offsets.

**Why this is explicitly not a Collatz trajectory.** If an actual
shortcut word had inverse slope \(B/C=2^k/3^k\), unique prime
factorization would force both its length and odd count to equal
\(k\). Its word would be \(1^k\), whose unique inverse map is

\[
I_{1^k}(z)=(B/C)z+(B/C-1).
\]

The offset lies strictly between \(-1\) and zero, so it never equals
the integer \(-u_j\). The recurrence fails the actual-block identity
and parity constraints. The countermodel refutes a relaxation based
only on signs, integrality, no descent, uniform heights, and the
endpoint valuation; it does not refute Proposition 1 or Collatz.

## 5. Height does not imply finite-expression field membership

Let \(F_0=\mathbb Q(2^k)\) denote the field of sequences obtained
by evaluating a fixed rational function with rational coefficients at
\(2^k\), identifying sequences that agree eventually. Set

\[
Y(k)=\lfloor\sqrt2\,2^k\rfloor.
\]

**Proposition 3.** The positive integer sequence \(Y\) has
\(\log_2H(Y)=O(k)\), but is not an element of \(F_0\). In fact,
no fixed rational function \(R\in\mathbb Q(T)\) agrees with
\(Y(k)\) at infinitely many integer scales.

**Proof.** The height bound follows from \(0<Y(k)<2^{k+1}\).
Also \(Y(k)/2^k\to\sqrt2\). For a nonzero rational function
\(R=P/Q\), let \(d=\deg P-\deg Q\), and let \(a\in\mathbb Q^*\)
be the quotient of leading coefficients. Then

\[
R(2^k)/2^k=a\,2^{(d-1)k}(1+o(1)).
\]

Along any infinite set of scales this has a finite nonzero limit only
if \(d=1\), in which case the limit is the rational number \(a\).
It cannot equal \(\sqrt2\). The zero rational function is excluded
because \(Y(k)>0\). Thus infinitely many equalities are impossible.
\(\square\)

The point is not that this particular sequence models a Collatz offset.
It proves that logarithmic height control cannot be substituted for a
fixed rational-expression representation. Enlarging the field by each
arbitrary new coefficient also changes its arithmetic nature and may
lose the S-unit support and product arguments.

## 6. What would make the interface useful for the actual H_r

At \(H_r\), take \(k=L_r\). Its logarithmic size is
\((\log_2 3)k+O(1)\), and its denominator is one. If no original
descent occurs, every later value is at least \(N_r=2^k-1\).
For any fixed \(0<\eta<\log_3 2\), this eventually implies the
no-drop premise \(x_t\ge H_r^\eta\). Thus the real-size side of
the audited argument has a natural interpretation for the residual
family.

The missing result is a uniform actual-block description satisfying
(5)--(7) and the weighted gap, or a different proved representation
that supplies the same fixed-height arithmetic module. The source's
two-adic isometry and short-unit expression do not establish that
description. A general coefficient-height estimate is also insufficient,
as Propositions 2--3 demonstrate.

A qualitative impossibility of unbounded-scale counterexamples can
yield eventual descent under uniform interface assumptions. It does
not automatically provide an explicit cutoff for the remaining finite
indices or the particular deadline \(4L_r\). Those quantitative
obligations must be retained when turning this into a complete residual
reduction theorem.

The immediate constructive target is therefore a consequence of the
**no-crossing assumption** that forces actual macroscopic blocks into
a fixed finite coordinate description or a proved finite S-unit
polynomial expression, with the strict real gap and every parity guard
retained. This is a sharper contradiction target than asking for small
offsets or bounded logarithmic heights alone.

The companion `research_report/sections/paper173_sparse_runs.tex` proves a further
unconditional restriction: for every fixed positive linear horizon,
the actual prefix at \(H_r\) has an odd-run count tending to infinity.
The stronger effective all-prefix inequality and fixed-run deadline are
recorded in `../effective_runs/EFFECTIVE_RUNS.md`. The short-unit
argument is an alternative structural explanation. It does not use
Proposition 1 or Paper 173's finite-descent theorem. Thus a uniformly
bounded odd-run decomposition cannot be the missing unconditional
description. The result gives no odd-density estimate; it leaves the
ordered-word balance target open.

## Attribution and checks

Proposition 1 abstracts the mechanism audited from paper 173/v1,
<https://rstation.ai/problems/collatz/papers/173/v1>; it is not presented
as an independent discovery of the source's Diophantine argument.
The elementary countermodels and field nonmembership proofs above are
derived here to identify exactly what cannot be omitted.

The checkpoint formula comes from the repository's established
`collatz_ordinal/actual_parity/structure/STRUCTURE.md`.
`verify_next_interface.py` checks the finite recurrence identities,
signs, heights, binary valuations, exact checkpoint starts, and the
claimed mismatch with the actual all-odd inverse map. Its receipt has
explicit finite ranges; the arbitrary-scale statements use the proofs
above, not finite evidence.
