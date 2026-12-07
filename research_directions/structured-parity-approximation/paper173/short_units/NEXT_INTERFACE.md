# A short-unit starting value forces unbounded odd-run count

## Established consequence

Let

\[
L_r=2\cdot3^r+1,\qquad
H_r=\frac{3^{L_r+2}+c_r}{64},\qquad
c_r=\begin{cases}13&r\text{ even},\\29&r\text{ odd}.\end{cases}
\]

These are the already established canonical integer checkpoints. Write
\(\epsilon_{r,0}\epsilon_{r,1}\cdots\) for the actual shortcut Collatz
parity sequence starting at \(H_r\), and let

\[
R_r(t)=\#\{0\le j<t:\epsilon_{r,j}=1
\text{ and }(j=0\text{ or }\epsilon_{r,j-1}=0)\}.
\]

Thus \(R_r(t)\) counts the runs of ones in the first \(t\) bits,
including a last run cut off by the end of the prefix.

**Theorem.** For every fixed real \(\alpha>0\),

\[
R_r(\lfloor\alpha L_r\rfloor)\longrightarrow\infty
\qquad(r\longrightarrow\infty).
\]

Equivalently, for each fixed integer \(R\ge0\), the first prefix length
containing \(R+1\) odd runs is \(o(L_r)\). This excludes all initial
templates with a fixed number of odd runs on a positive linear scale,
even if every individual run length varies arbitrarily with \(r\).
No eventual behavior of the orbit is assumed.

This is a qualitative consequence of the classical Subspace Theorem,
proved below. It is independent of the finite graph construction and
finite descent theorem of Paper 173. No novelty or priority claim is
made. The useful methodological connection is the use of a rational
basis that stays independent on infinite restrictions.

This is an alternative structural proof, not the repository's first
run-count restriction or its strongest quantitative result. The existing
parity_gap/arithmetic/RESULTS.md already proves an unconditional
\(\Omega(r/\log r)\) constant-run bound on the window \(3^r-3\).
The companion application/EFFECTIVE_RUNS.md derives the cleaner
all-prefix consequence of the existing late-word Yu estimate, including
explicit bounds on the first fixed number of odd runs. The limitation
to qualitative conclusions below describes this Subspace-Theorem proof.

## 1. A fixed short sum of units

Here a positive rational \(\{2,3\}\)-unit is \(2^a3^b\) with integer
\(a,b\), and \(H(x)\) is ordinary rational height.

**Lemma.** Let \(k\to\infty\), and let
\(q_k,u_{1,k},\ldots,u_{d,k}\) be positive rational
\(\{2,3\}\)-unit sequences, with \(d\ge1\) fixed. Suppose

\[
H(q_k),H(u_{i,k})\le2^{Bk},\qquad
u_{i,k}/q_k\longrightarrow0,
\]

for a fixed \(B>0\). Fix rational coefficients \(a_i\), and put
\(Q_k=q_k+\sum_i a_i u_{i,k}\). Then

\[
\limsup_{k\to\infty}
\frac{v_2(Q_k)-v_2(q_k)}k\le0.
\tag{U}
\]

The expression is defined eventually because \(Q_k/q_k\to1\) in the
real absolute value.

**Proof.** Suppose an infinite restriction satisfies
\(v_2(Q_k)-v_2(q_k)\ge\varepsilon k\) for some \(\varepsilon>0\).
Among all further infinite restrictions and all sublists spanning
the \(u_i\) as sequences over the constant field \(\mathbb Q\), choose
a sublist \(z_1,\ldots,z_s\) of minimum cardinality.
Spanning here means an eventual identity with fixed rational
coefficients, never a separately chosen identity at each scale.

The sublist is independent on every further infinite restriction.
Otherwise solve a fixed nonzero relation for one coordinate and
substitute into the spanning identities to reduce its size. Since
the original \(u_i\) are nonzero, \(s\ge1\). Also \(z_j/q\to0\).
Thus \(q,z_1,\ldots,z_s\) are independent on every infinite
restriction: a relation involving \(q\) with nonzero coefficient is
impossible by real domination, and a relation without \(q\) contradicts
the minimum choice.

Rewrite

\[
Q_k=q_k+\sum_{j=1}^s b_jz_{j,k}
\]

with fixed rational \(b_j\). The vector \((q_k,z_{1,k},\ldots,z_{s,k})\)
has fixed dimension at least two and consists of \(S\)-units for
\(S=\{\infty,2,3\}\). Start with coordinate forms at every place and,
at 2 only, replace the first form by
\(X_0+\sum_jb_jX_j\). These forms remain independent, because its
\(X_0\)-coefficient is one.

The product of the original coordinate norms over \(S\) is one.
After replacement it is

\[
|Q_k/q_k|_2\le2^{-\varepsilon k}.
\]

The projective height is at most \(2^{(s+1)Bk}\). The fixed-form
Subspace Theorem applies with exponent
\(\varepsilon/((s+1)B)>0\). One of its finitely many proper rational
subspaces contains infinitely many vectors, supplying a fixed nonzero
rational relation among \(q,z_1,\ldots,z_s\). This contradicts the
independence just established. This proves (U).

Only the ordinary rational Subspace Theorem is used. Neither the
unit-equation theorem nor the slope-expression field is needed here.
The minimal-sublist argument handles any pre-existing rational
relations between the units.

## 2. Exact compression by odd-run boundaries

For a finite binary word \(W\) of length \(t\), let

\[
e(s)=\sum_{0\le i<s}W_i,\qquad M_s=2^s3^{-e(s)}.
\]

If its runs of ones are the disjoint index intervals \([a_j,b_j)\),
then its inverse affine offset is exactly

\[
g(W)=\sum_j(M_{b_j}-M_{a_j}).
\tag{R}
\]

Indeed, an odd run of length \(a\) has inverse offset
\((2/3)^a-1\). Multiplying by the inverse slope of the preceding
prefix gives \(M_{b_j}-M_{a_j}\). Even steps have zero inverse offset,
so the sum accounts for the complete word.

Consequently \(R\) odd runs give at most \(2R\) unit terms with fixed
coefficients \(1,-1\). Each boundary slope satisfies

\[
M_s\le2^t,\qquad H(M_s)\le3^t\qquad(0\le s\le t).
\tag{B}
\]

These inequalities are unconditional and use only \(0\le e(s)\le s\le t\).

For an actual prefix at \(H_r\), ending at the integer \(x_t=C^t(H_r)\),
the inverse identity becomes

\[
H_r=g(W)+M_tx_t.
\]

Writing \(q_r=3^{L_r+2}\), this is

\[
q_r+c_r-64g(W)=64M_tx_t,\qquad
v_2(q_r+c_r-64g(W))\ge t+6.
\tag{E}
\]

The last inequality uses actual integrality of \(x_t\) and
\(v_2(M_t)=t\). It would not follow just from a freely chosen word
and a source of unrelated height.

## 3. Proof of the unconditional theorem

Suppose that, for a fixed \(\alpha>0\) and fixed \(R\), infinitely many
indices satisfy \(R_r(\lfloor\alpha L_r\rfloor)\le R\).
Choose

\[
0<\beta<\min(\alpha,\log_2 3),\qquad
t_r=\lfloor\beta L_r\rfloor.
\]

The shorter actual prefix also has at most \(R\) odd runs. On an
infinite restriction, fix the value of \(c_r\) and the number of runs.
Use the constant unit 1 and the at most \(2R\) boundary units from (R).
They form a fixed-length list of unit sequences. Their coefficients
in \(q_r+c_r-64g(W)\) are fixed rational numbers.

The bounds (B) imply

\[
\frac{M_s}{q_r}
\le\frac{2^{\beta L_r}}{3^{L_r+2}}\longrightarrow0,\qquad
H(M_s)\le3^{\beta L_r},
\]

and \(1/q_r\to0\). The lemma applies with scale \(k=L_r\).
It gives

\[
\limsup_r L_r^{-1}v_2(q_r+c_r-64g(W))\le0
\]

because \(v_2(q_r)=0\). But (E) gives a lower limit at least \(\beta>0\).
This is a contradiction.

For any fixed \(R\), define \(T_R(r)\) to be the first \(t\) with
\(R_r(t)>R\), assigning infinity if no such time exists. The theorem
implies \(T_R(r)\le\lfloor\alpha L_r\rfloor\) eventually for every
fixed \(\alpha>0\), hence \(T_R(r)/L_r\to0\).

The proof uses only that the checkpoint is a positive integer of the
form \((3^{L+2}+c)/64\), with \(L\to\infty\) and \(c\) in a fixed
finite set. The particular recurrence \(L_r=2\cdot3^r+1\) is not used
in this arithmetic step.

## 4. A broader sparse inverse-offset exclusion

The unit-sum lemma does more than count odd runs. Fix positive
\(\varepsilon,C,B\) with \(\varepsilon\le C\), a fixed integer \(d\ge0\),
and fixed rational coefficients \(a_1,\ldots,a_d\).
There is no infinite family of actual prefixes \(W_r\), of lengths
\(\varepsilon L_r\le t_r\le CL_r\), having representations

\[
g(W_r)=\sum_{\nu=1}^d a_\nu U_{\nu,r},
\qquad H(U_{\nu,r})\le2^{BL_r},
\qquad U_{\nu,r}/3^{L_r+2}\longrightarrow0,
\tag{S}
\]

where every \(U_{\nu,r}\) is a positive rational \(\{2,3\}\)-unit.

To prove this, restrict so that \(c_r\) is fixed and append the
constant unit 1 to the list in (S). Apply (U) to
\(q_r+c_r-64\sum_\nu a_\nu U_{\nu,r}\). Equation (E) gives a
valuation gain at least \(\varepsilon L_r+6\), a contradiction.
The same assertion allows coefficients from a fixed finite set,
by fixing them on a further restriction.

This criterion concerns any fixed short unit formula for the offset,
not only the natural expansion using run boundaries. For example,
for a fixed nonempty word \(V\) with inverse slope \(\lambda\ne1\),

\[
g(V^m)=\frac{g(V)}{1-\lambda}(1-\lambda^m).
\]

This uses two unit terms with fixed rational coefficients even when
the number of odd runs of \(V^m\) tends to infinity. Thus (S) also
excludes positive linear initial agreement with any fixed periodic
word, by first truncating at a whole copy to a horizon below
\((\log_2 3)L_r\).
Existing Yu bounds already give quantitative versions of that
periodic special case; its purpose here is to show that (S) is a
broader arithmetic condition than bounded run count.

The real smallness and height conditions in (S) are part of the
statement. Neither an arbitrary rational-function representation nor
pointwise rationality is enough.

## 5. The longer-window, no-drop interpretation

There is a second useful real-size estimate. If all actual states
through a time \(t=O(L_r)\) satisfy \(|x_s|\ge H_r^\eta\), for fixed
\(\eta>0\), the branch identities give

\[
M_s
=\frac{H_r}{|x_s|}
\prod_{\substack{0\le i<s\\ \epsilon_i=1}}
\left|1+\frac1{3x_i}\right|
\le H_r^{1-\eta}
\exp\!\left(\frac{s}{3H_r^\eta}\right).
\]

Thus every boundary unit is \(o(q_r)\), even on fixed linear horizons
longer than \((\log_2 3)L_r\). The same one-application proof excludes
any bounded-run, no-drop prefix with length between
\(\varepsilon L_r\) and \(CL_r\), for fixed positive \(\varepsilon,C\).
The unconditional theorem already excludes bounded-run prefixes on
all such longer horizons by truncation; the no-drop calculation
explains the direct arithmetic interface and extends to other short
unit representations of the offset.

For descent below the original \(N_r=2^{L_r}-1\), take
\(\kappa=\log_3 2\). Since \(27<32\), \(\kappa>3/5\). For \(L_r\ge7\),

\[
H_r<3^{L_r+2}/32,\qquad
H_r^\kappa<2^{L_r+2-5\kappa}
<2^{L_r-1}<N_r.
\]

Avoidance of \(N_r\) therefore implies the no-drop premise with
\(\eta=\kappa\). This corollary has no unknown factor-count window
constant \(K\), but still has a qualitative exceptional index for
each fixed run bound.

## 6. What remains missing for coefficient crossing

This proof forces the number of odd runs to diverge without producing
a rate. The companion Yu corollary supplies an effective rate, but
neither argument supplies the desired odd-bit density bound. For example,
the words \((1^m0)^m\) have \(m\) odd runs and odd density
\(m/(m+1)\to1\). They illustrate the distinction; they are not asserted
to be actual residual prefixes.

The short expression for \(H_r\) therefore does not establish the
desired \(4L_r\) balance inequality. It supplies a genuine unconditional
restriction on the actual parity sequence, rather than a uniform
description of every long affine offset.

For a proposed extension of Paper 173's mechanism, the missing
arithmetic statement must concern the actual offsets or the actual
word: for example, a uniform finite coordinate space for complete
macroscopic blocks under the no-crossing assumption, with its height
cost fixed before the number of blocks; or another compression
property that provides a fixed-dimensional vector and a positive
valuation saving. A short expression for the initial source alone
does not give this.

Taking individual steps keeps their offsets in a fixed list, but
fixed-index times then have \(t_j/L_r\to0\). Taking blocks of
macroscopic length restores a positive normalized valuation, but
their natural unit sums have a term count that grows with the number
of odd runs. The new theorem shows that this growth actually occurs
in every fixed linear actual-tail window.

Rational-function expressions do not remove the issue automatically.
If their common denominator depends on the later cutoff, its
valuation cost may grow with that cutoff and erase the intended
saving. Pointwise rationality of each evaluated offset is also not a
fixed identity in a sequence field.

Finally, the leading unit's valuation is essential. For sources
\(2^k\), a prefix of \(\lfloor k/2\rfloor\) zero bits has no odd run
and remains at least \((2^k)^{1/2}\). There is no contradiction to
(U): the leading unit already has valuation \(k\), so the relevant
relative valuation gain is zero. The checkpoint argument specifically
uses \(v_2(3^{L_r+2})=0\).

## Source and validation

The deep input is Bilu's published formulation of Schlickewei's
Subspace Theorem, Theorem 2.3′, PDF page 5:
https://arxiv.org/pdf/0907.2098 .
The rational \(S\)-integer normalization and fixed-form hypotheses are
checked in paper173_algebra.tex and SOURCES.md.

The companion verify_sparse_runs.py checks exact word offsets by
independent affine recurrences and run-boundary sums, verifies the
endpoint identity and valuation on actual residual prefixes, and
checks the power-of-two boundary example. These finite controls do
not verify the nonconstructive asymptotic theorem; that rests on the
proof above.
