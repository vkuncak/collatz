# Cycle 3: valuation switching geometry and a uniform ranking barrier

These are mathematical proofs with constructive, exact executable checks.
They are not Lean theorems. They do not prove or disprove Collatz and do
not exclude checkpoint, history-dependent, or input-dependent dictionaries.
All arithmetic trajectories below use the shortcut map and stop at 1.

## 1. General polynomial-valuation obstruction

**Theorem.** Fix finitely many nonzero polynomials
$f_1,\ldots,f_s\in\mathbb Z[X]$ and a nonnegative integer $r$.
There are positive integers $1<n<m$ and a nonempty actual shortcut parity
segment from $n$ to $m$, not passing through 1, such that

$$
\operatorname{bitlength}(n)=\operatorname{bitlength}(m),\quad
n\equiv m\pmod{2^r},\quad
v_2(f_i(n))=v_2(f_i(m))\quad(1\le i\le s).
$$

All displayed polynomial values are nonzero. For signed nonzero integers,
$v_2(x)$ means $v_2(|x|)$.

Consequently **no function whatsoever of this finite feature vector** can
be a strict ranking on every nonterminal shortcut step. This includes
functions with arbitrary ordinal codomain and arbitrary nonlinear ways of
combining the features. It also excludes their canonical-word lifts when
administrative steps must be weak and every dynamic step strict.

The theorem does not concern every possible ranking language. A checkpoint
rank may increase within the exhibited segment. A history-dependent rank,
an unbounded family of counters, or other information about the integer is
outside this statement.

### Constructive proof

For $h\ge2$, set

$$
A_h=3^h,\quad k_h=\lfloor\log_2 A_h\rfloor,\quad
d_h=2^{k_h},\quad b_h=3^h-2^h,\quad \delta_h=A_h-d_h.
$$

No floating-point logarithm is needed: $k_h$ is the bit length of $3^h$
minus one. We have $h<k_h$, $d_h<A_h<2d_h$, and $\delta_h$ is positive odd.
The parity word

$$
P_h=1^h0^{k_h-h}
$$

has affine map $(A_h n+b_h)/d_h$. Its negative rational fixed point is

$$
\eta_h=-b_h/\delta_h.
$$

These points are pairwise distinct, because

$$
\eta_h+1=\frac{2^h-2^{k_h}}{\delta_h},
\qquad v_2(\eta_h+1)=h.
$$

Let $D=\sum_i\deg(f_i)$. A nonzero polynomial has at most its degree
distinct rational roots. Thus among the $D+1$ candidates
$h=2,\ldots,D+2$, at least one satisfies $f_i(\eta_h)\ne0$ for every $i$.
The empty polynomial list and nonzero constant polynomials are allowed.

Fix such an $h$, and suppress the subscripts. For a polynomial
$f_i(X)=\sum_{j=0}^{e_i}c_{i,j}X^j$, compute the nonzero integer

$$
J_i=\delta^{e_i}f_i(-b/\delta)
=\sum_{j=0}^{e_i}c_{i,j}(-b)^j\delta^{e_i-j}.
$$

Choose

$$
M=k+\max\bigl(r,1,1+\max_i v_2(J_i)\bigr),
$$

where the inner maximum is $-1$ for an empty list. Let

$$
a\equiv-b\delta^{-1}\pmod{2^M}.
$$

Every integer $n\equiv a\pmod{2^M}$ has
$E(n)=\delta n+b$ divisible by $2^M$. Since $\delta\equiv A\pmod{2^k}$,
such an input is compatible with the parity block $P_h$.
Its endpoint $m=(An+b)/d$ satisfies

$$
E(m)=A E(n)/d,
\qquad v_2(E(m))=v_2(E(n))-k\ge M-k.
$$

For any integer $x$ with $E(x)\ne0$,

$$
\delta^{e_i}f_i(x)\equiv J_i\pmod{E(x)}.
$$

Indeed, $\delta x\equiv-b\pmod{E(x)}$ and each term may be reduced
separately. At both $x=n$ and $x=m$, the modulus has valuation greater
than $v_2(J_i)$. Therefore the two summands have unequal valuations,
and odd $\delta$ gives

$$
v_2(f_i(n))=v_2(J_i)=v_2(f_i(m)).
$$

The same defect congruences imply $n\equiv m\equiv-b/\delta\pmod{2^r}$.

It remains to arrange equal bit lengths while retaining a positive input.
Let

$$
L=\operatorname{bitlength}(A2^M+b)+1,\qquad X=2^{L-1}.
$$

Then $X>A2^M+b$. Choose the least $n\ge X$ in the residue class $a$.
It satisfies $X\le n<X+2^M$. Because $2d-A$ is a positive integer,

$$
An+b<A(X+2^M)+b<AX+(2d-A)X=2dX.
$$

Thus $m<2X$. Also $m>n\ge X$, since the block is expanding with positive
defect. Both integers consequently have bit length $L$.

The parity block cannot hit 1 internally: unrestricted continuation after
1 stays in $\{1,2\}$, contradicting the endpoint $m>n>1$.
Every search and loop used here has an explicit finite bound from the
input polynomial list. QED.

### Small exact example

For $f_1(n)=n+1$, $f_2(n)=n+5$, and $r=4$, the constructor gives

$$
8423\to12635\to18953\to28430\to14215.
$$

The word is $1110$. Both endpoints have bit length 14, residue 7 modulo
16, and polynomial valuation vector $(3,2)$. Therefore even arbitrary
ordinal combinations of these two counters, bit length, and this residue
cannot give a strict arithmetic one-step ranking.

The implementation also accepts higher-degree polynomials and constructs
examples avoiding every one of any supplied finite collection of fixed
points. It does not merely search a numerical orbit for an accidental
feature collision.

## 2. Exact transfer between local valuation counters

Let two expanding blocks have defects

$$
E_P(n)=\delta_P n+b_P,\qquad
E_Q(n)=\delta_Q n+b_Q,
$$

where both deltas are positive odd. Let an actual finite bridge have
affine map $G(n)=(Mn+c)/2^j$, with odd $M$. Define

$$
J=\delta_P(\delta_Q c+2^j b_Q)-\delta_Q M b_P.
$$

Direct substitution gives the exact identity

$$
\delta_P2^j E_Q(G(n))
=\delta_Q M E_P(n)+J.
$$

Put $u=v_2(E_P(n))$. If $J=0$, the new valuation is exactly $u-j$.
Geometrically this means the bridge transports the source rational centre
to the target centre.

If $J\ne0$, put $c_J=v_2(J)$. In the nonresonant case $u\ne c_J$,

$$
v_2(E_Q(G(n)))=\min(u,c_J)-j.
$$

In the resonant case $u=c_J$, cancellation instead gives

$$
v_2(E_Q(G(n)))\ge u+1-j,
$$

and the new valuation need not have a uniform upper bound.
Actual bridge compatibility rules out a negative predicted valuation.

This identity tells a proposed obligation calculus exactly which guarded
cases can reset a local budget. It is not itself a global decreasing rank.
For an empty bridge, $J=\delta_Pb_Q-\delta_Qb_P$ is the fixed-point
separation determinant.

## 3. An unbounded reset before the original target is met

For every integer $j\ge1$, define

$$
n_j=\frac{2^{6j+2}-13}{9},
\qquad m_j=2^{6j-1}-1.
$$

These are positive integers, and

$$
C^3(n_j)=m_j
$$

along the word $110$. The initial maximal odd run has length exactly 2,
and the next maximal even run has length exactly 1. To check this, use

$$
n_j+1=4\,\frac{2^{6j}-1}{9},
\quad
C^2(n_j)=2^{6j}-2=2(2^{6j-1}-1).
$$

The quotients are odd. But at the new odd input,

$$
v_2(m_j+1)=6j-1.
$$

Thus a local odd-run budget of 2 resets to an arbitrarily large value.
The endpoint is still above the original target:

$$
m_j-n_j=\frac{2^{6j-1}+4}{9}>0.
$$

Both preceding odd steps increase too, so no descent below $n_j$ occurred
inside this transition. Also $v_2(n_j+5)=5$, meaning that the block $110$
is repeated maximally exactly once before this reset.

The first instances are $27\to41\to62\to31$ and the input 1819 at $j=2$.
This extends the previous single reset example to a uniform unbounded
family while retaining the unresolved original target.

## 4. Relation to the revised plan and existing literature

These results justify two revisions. A fixed finite collection of
polynomial valuation counters, even supplemented by bit length and fixed
low-bit information, cannot settle the strict stepwise ranking problem.
A future construction must use information outside that template or a
different progress relation. In addition, resonant changes of centre are
the precise place where local valuation budgets can grow without bound.

The use of rational periodic points and 2-adic approximation belongs to
the established parity/conjugacy framework of Bernstein and Lagarias,
*The 3x+1 Conjugacy Map*, Canadian Journal of Mathematics 48 (1996),
1154–1169, DOI 10.4153/CJM-1996-060-x. The proof above is written entirely
as finite integer arithmetic, rather than relying on a 2-adic conjugacy
theorem as a black box.

Related work includes Hiroyuki Nashida's 2026 preprint,
*Expanding cycles are not enough: a dichotomy for termination certificates
of generalized Collatz maps*, and its
[author repository](https://github.com/harappa/collatz-termination-certificate-dichotomy).
No priority claim is made for the present obstruction. Its exact claim is the uniform constructive
feature collision proved above, including arbitrary finite polynomial
lists and exact bit-length/residue matching. No external unreviewed
claim is a premise of the argument.

## 5. Reproduction

    python3 -m unittest collatz_ordinal.switching_geometry.test_geometry -v
    python3 -m collatz_ordinal.switching_geometry.experiments

Seven test groups check exact endpoint collisions, polynomial root
avoidance, 80 deterministic nonlinear examples, high-precision residues,
invalid/tampered witnesses, 3528 pairwise geometry cases, and the reset
family through parameter 100. These finite checks supplement the general
proofs above; they do not replace them.
