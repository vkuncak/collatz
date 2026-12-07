# Bridges between residual geometry and chronological approximation

Read-only source snapshot: repository `collatz-residual-carry-reconciliation`,
commit `46d484dc99523c9af2bcb424ccb5f0e3d0482efb`.

These are finite identities and conditional consequences of results already
proved in the report. They do not establish Collatz, uniform residual descent,
or the existence of an infinite exceptional trajectory. In particular, a
formal positive valuation word is not an actual trajectory unless the complete
source condition is retained. The real limit and the future-tail variable below
are used only under an explicitly hypothetical nonrepeating positive orbit.

## 1. One ordered prefix, several coordinate systems

Use the report's residual data

\[
 L=2\cdot3^r+1,\quad N=2^L-1,\quad A=L+2,
 \quad T_0=L+6+b,\quad \Gamma_0=3^A/2^{T_0},
\]

and its actual normalized source
\(z=(3^A+c_r)/2^{b+6}\). For a chronological positive valuation word
\(a_1,\ldots,a_n\), set

\[
 S_i=\sum_{j=1}^i a_j,\quad B_0=0,\quad
 B_{i+1}=3B_i+2^{S_i},
 \quad t_i=\frac{2^{S_i}}{3^i},\quad Q_i=\frac{B_i}{3^i}.
\]

The formal endpoint is \(x_i=(z+Q_i)/t_i\); it is denoted by \(y_i\)
when the source condition makes it an actual positive odd state. Keep the
chronological order: reversing the valuation word preserves the multiplier but
generally changes \(B_i\), the source residue, and every endpoint.

The following identities hold for every finite formal word:

\[
 Q_n=\frac13\sum_{i=0}^{n-1}t_i,\qquad
 \Gamma_i=\Gamma_0/t_i,\qquad
 F_n=Q_n/t_n,
\]

\[
 \boxed{\quad
 \frac{Q_n}{\Gamma_0}=\frac{F_n}{\Gamma_n}
 =\frac13\sum_{i=0}^{n-1}\Gamma_i^{-1}.\quad}
 \tag{1}
\]

For \(D_i=U_i-S_i\),
\(U_i=\lfloor(A+i)\log_2 3\rfloor-T_0\), and
\(\theta_i=\{(A+i)\log_2 3\}\), this becomes

\[
 \frac{3Q_n}{\Gamma_0}
 =\eta+\sum_{i=1}^{n-1}2^{-D_i-\theta_i},
 \qquad \eta=\Gamma_0^{-1}.
 \tag{2}
\]

Thus the slack occupation sum is exactly the chronological rational sum after
a fixed change of scale. It is not a second independent quantity to estimate.

The correction product is the same quantity in multiplicative form:

\[
 P_n=\prod_{i=0}^{n-1}\left(1+\frac1{3x_i}\right),\qquad
 \boxed{\quad zP_n=z+Q_n=t_nx_n.\quad}
 \tag{3}
\]

For positive formal states this is an algebraic telescoping identity. Applying
the report's integer-orbit sparsity estimates to it additionally requires an
actual trajectory of distinct odd integers.

**Dependencies.** Report labels `slack:identity` and `slack:offset`, and the
chronological and forward-two-completions sections. Equations (1)--(3) are
reconciliations of existing formulas, not stronger source restrictions.

## 2. The target score is another member of the completion family

For any fixed rational center \(c\), not necessarily a periodic center, put

\[
 R_n(c)=Q_n+ct_n.
\]

The original-source affine map is
\(x_n=(N+\zeta_n)/\rho_n\), with

\[
 \rho_n=\frac{t_n}{\Gamma_0},\qquad
 \zeta_n=\frac{z+Q_n}{\Gamma_0}-N.
\]

Consequently the report's target score satisfies

\[
 \boxed{\quad
 \mathscr D_N(n)=\rho_n-\frac{\zeta_n}{N}
 =1-\frac{z+R_n(-N)}{\Gamma_0N}
 =1-\frac{x_n/N-1}{\Gamma_n}.\quad}
 \tag{4}
\]

In particular, for an actual word,

\[
 y_n<N\quad\Longleftrightarrow\quad
 \mathscr D_N(n)>1\quad\Longleftrightarrow\quad R_n(-N)<-z.
 \tag{5}
\]

This places the original-target boundary inside the same affine family as the
periodic completions. It does **not** make \(-N\) a periodic center. Nor do the
positive-center \(S\)-unit results automatically apply to it.

The one-step change is particularly transparent:

\[
 \boxed{\quad
 R_{n+1}(c)-R_n(c)
 =\frac{t_n}{3}\bigl(1+c(2^{a_{n+1}}-3)\bigr).\quad}
 \tag{6}
\]

For \(c=1\), this vanishes exactly at an all-one step and is positive at
\(a\ge2\): it is the all-one plateau coordinate. For \(c=-N\), \(N>1\),
it increases at \(a=1\) and decreases at \(a\ge2\): it tracks the
descent boundary. Two such coordinates contain exactly the information in
\((Q_n,t_n)\):

\[
 t_n=\frac{R_n(1)-R_n(-N)}{N+1},\qquad
 Q_n=\frac{NR_n(1)+R_n(-N)}{N+1}.
 \tag{7}
\]

Equations (4)--(7) are finite algebraic identities. They require neither an
infinite orbit nor a real limiting target.

## 3. A wrong source bit freezes all integral-center approximations

Define the source-congruence defect

\[
 E_n=3^nz+B_n-2^{S_n}.
\]

The complete source condition through checkpoint \(n\) is
\(E_n\equiv0\pmod{2^{S_n+1}}\). This is exactly the requirement that
the formal endpoint be an odd integer, with the report's finite-cylinder
theorem supplying every intermediate exact valuation.

**Lemma (persistent first source error).** Suppose for some checkpoint \(j\)
that \(m=v_2(E_j)\le S_j\). Under any further positive formal valuations,

\[
 v_2(E_k)=m\qquad(k\ge j).
 \tag{8}
\]

Once \(S_k>m\), the formal endpoint is nonintegral and

\[
 v_2(x_k)=m-S_k,
 \qquad v_2(Q_k+z)=m,
 \qquad
 \boxed{v_2(R_k(c)+z)=m\quad(c\in\mathbb Q\cap\mathbb Z_2).}
 \tag{9}
\]

The last statement applies to every fixed odd-denominator periodic center and
to \(c=-N\). In fact it is pointwise valid for any dyadically integral
center, even if chosen after seeing the endpoint.

*Proof.* The recurrence is

\[
 E_{k+1}=3E_k+(4-2^{a_{k+1}})2^{S_k}.
\]

The second summand has valuation at least \(S_k+1>m\); hence the first
nonzero bit of the defect persists. If \(S_k>m\), then
\(3^kz+B_k=E_k+2^{S_k}\) also has valuation \(m\), which gives the
first two equalities. The exact relation
\(R_k(c)+z=t_k(x_k+c)\), together with
\(v_2(x_k)<0\le v_2(c)\), gives the third. At \(c=0\) use the
convention \(v_2(0)=+\infty\). ∎

**J71 application.** The shared actual prefix has length 16 and total 51. At
checkpoint 17 the formal word chooses \(a_{17}=1\), although the actual next
valuation is 2. Its endpoint is therefore an even integer. At checkpoint 18,
the next formal letter 1 yields a half-integer. From then on, \(m=52\)
and every center in (9) has exactly 52 bits of source precision. At terminal
\(S_{346}=639\), the endpoint has reduced denominator exactly \(2^{587}\).
The growing formal total and its real near-hit do not improve the dyadic
approximation. This is why the extra source bit matters before integrality
alone notices a failure.

At checkpoint 17 specifically, \(v_2(Q_{17}+z)=53\), because the formal
endpoint is even; the two odd centers \(1,-N\) already have precision 52.
Thus the frozen-precision statement for arbitrary integral centers is stated
only after \(S_k>m\), rather than silently extending it to that boundary.

## 4. Two fixed centers have complementary arithmetic

For an actual positive odd state \(y\ne N\), set

\[
 a^+=y+1,\qquad a^-=y-N,
 \qquad e^\pm=v_2(a^\pm),\quad v^\pm=v_3(a^\pm).
\]

Valuations and gcds of negative integers mean those of their absolute values.
The Mersenne target supplies

\[
 a^+-a^-=N+1=2^L.
 \tag{10}
\]

Therefore:

1. The odd parts of \(a^+\) and \(a^-\) are coprime. Their parts prime to
   six are also coprime.
2. \(\min(v^+,v^-)=0\). Thus the completions at \(1\) and \(-N\)
   cannot both cancel a factor of three from their denominators.
3. Exactly one of the following alternatives holds:
   \[
   e^+=e^-<L,\qquad e^+=L<e^-,\qquad e^-=L<e^+.
   \tag{11}
   \]
   In particular, if the exponents are unequal their minimum is exactly
   \(L\), and \(\min(e^+,e^-)\le L\).

*Proof.* Every common divisor divides \(2^L\), proving the odd-part and
ternary assertions. For the dyadic assertion, unequal valuations make the
valuation of the difference equal their minimum. If the valuations agree at
\(e\), the difference has valuation at least \(e+1\), so \(e<L\).
These exhaust the possibilities. ∎

For completeness, the reduced denominators of the two completions are

\[
 D_n^\pm=3^{n-\min(n,v^\pm)}.
\]

At least one is exactly \(3^n\). Their dyadic error precisions are
\(S_n+e^\pm\); at least one is at most \(S_n+L\). The fixed difference
thus prevents both centers from simultaneously receiving large improvements
of the same kind. This is a compatibility restriction between two existing
approximation views, not a proof that either individual one must be poor.

For arbitrary rational centers \(u_1/d_1,u_2/d_2\), the same argument starts
from
\[
 d_2(d_1y+u_1)-d_1(d_2y+u_2)=d_2u_1-d_1u_2.
\]
The special advantage of the pair \(1,-N\) is that its constant is a pure
power of two.

## 5. Slack is the exact dyadic height above the original target

**Proposition (guarded height band).** Assume the residual range
\(r\ge4\), \(1\le n\le3L-2\), \(\Gamma_0>1\), the prefix guards
\(S_i\le U_i\), and put \(D_n=U_n-S_n\ge0\). For the resulting
formal endpoint,

\[
 \boxed{2^{D_n}N<x_n<2^{D_n+1}N,
 \qquad D_n=\left\lfloor\log_2(x_n/N)\right\rfloor.}\tag{12}
\]

The same statement holds at \(n=0\) when \(\Gamma_0>1\). At the critical
total \(S_n=U_n\), this specializes to \(N<x_n<2N\). An actual critical
endpoint is consequently an odd integer satisfying
\(N+2\le y_n\le2N-1\). This gives the slack a direct height meaning,
instead of merely interpreting it through the coefficient.

*Proof.* The guards keep all full original-source prefix coefficients above
one. At the endpoint,
\(2^{D_n}<\Gamma_n<2^{D_n+1}\), so its nonnegative affine offset gives
\(x_n>2^{D_n}N\). Append \(D_n+1\) **formal** even letters. The last is
the first coefficient crossing: before it the coefficient is above one, and
after it the coefficient is below one. These appended letters are not claimed
to be actual parities of \(x_n\).

Put \(K=A+n\le4L\) and
\(t=\lceil K\log_2 3\rceil=T_0+S_n+D_n+1\). The proof of report theorem
`approx:crossing` is an affine-word argument: its numerator offset is at most
\(K3^{K-1}\), whether or not the final letter is an actual parity. Report
lemma `carryprune:budget` gives
\(N>K3^{K-1}/(2^t-3^K)\). Hence the appended formal endpoint satisfies

\[
 \frac{x_n}{2^{D_n+1}}
 \le\frac{3^KN+K3^{K-1}}{2^t}<N.
\]

This proves the upper bound without an exact-source assumption. ∎

**Scope.** This adds an exact endpoint interpretation derived by combining two
existing results. The first-crossing budget counts odd inputs, so appending
formal even letters does not increase that budget. The height identity does
not prove that an actual path visits a critical
checkpoint. The actual \(r=4\) control does not: it jumps from slack 2 to
slack \(-2\) at its first descent. The \(r=5\) control does visit slack 0
at checkpoint 660, before descending at 661.

## 6. A rational-approximation obstruction at the same target band

This subsection assumes a hypothetical **nonrepeating positive odd orbit**
from the fixed residual source \(z\). The report then gives

\[
 Q_n\longrightarrow\alpha>0,\qquad t_n\longrightarrow0,\qquad
 T_n=\frac{\alpha-Q_n}{t_n}>1.
\]

For the fixed center \(-N\), let \(R_n^-=Q_n-Nt_n\). At an actual
critical endpoint from (12), put
\(e^-=v_2(y_n-N)\), \(v^-=v_3(y_n-N)\), and assume
\(v^-<n\). A sufficient condition is \(3^n>N\), since
\(0<y_n-N<N\). This condition holds automatically at the current target
horizon \(n=\lfloor17L/8\rfloor\).

The same primitive-vector calculation as report `chrono:product`, now with
fixed denominator 1 and negative numerator \(-N\), gives the exact natural
three-place product

\[
 \mathcal P_n^-
 =2^{-e^-}3^{-v^-}(T_n+N)
 >\frac{N+1}{y_n-N}
 \ge\frac{N+1}{N-1}>1.
 \tag{13}
\]

Here \(2^{e^-}3^{v^-}\le y_n-N\) and \(T_n>1\). Thus the target-centered
completion cannot supply even a product below one, much less a positive
height-power gain, at these critical checkpoints. This is an obstruction for
this specific completion and these natural forms. It is not a general
obstruction to rational approximation or a contradiction to the existence of
the hypothetical orbit.

The finite normalized expression
\(D_n^-|\alpha-R_n^-|\,|R_n^-+z|_2\) has an analogous lower bound even
when \(v^-\ge n\), but it is not then the complete natural three-place
product: the reduced numerator can contribute an extra ternary factor.
Equation (13) deliberately excludes this boundary case, as does the report's
eventual formula for periodic centers.

The fixed center matters: this calculation does not discard denominators of
moving periodic centers. Nor does it assume that \(\alpha\) is algebraic.
It does not assign a real tail \(T_n\) to the finite J71 formal witness or
to a finite actual control.

At a guarded endpoint with larger slack and \(v^-<n\), the same calculation
gives
\[
 \mathcal P_n^->\frac{N+1}{y_n-N}
 >\frac{N+1}{(2^{D_n+1}-1)N}
 >\frac1{2^{D_n+1}-1}.
\]
This lower bound decays on the scale \(2^{-D_n}\); the conclusion
\(\mathcal P_n^->1\) is specific to slack zero and is not extended to
arbitrarily high endpoints.

## 7. Infinite slack escape reconciles the global and finite pictures

Under the same hypothetical nonrepeating positive orbit assumption, (1) and
the report's real convergence give

\[
 \sum_{i\ge0}\Gamma_i^{-1}=\frac{3\alpha}{\Gamma_0}<\infty.
 \tag{14}
\]

Therefore \(\Gamma_i\to\infty\), and, since
\(\Gamma_i=2^{D_i+\theta_i}\) with \(0<\theta_i<1\),
\(D_i\to+\infty\). Every fixed slack strip is eventually abandoned.
This is a necessary global shape for a divergent orbit, rather than a signed
slack drift or a contradiction.

If every state additionally stays at least \(N\), the correction-product
estimate from report `orbit_code_separation.tex` yields

\[
 \sum_{i\ge0}\Gamma_i^{-1}
 \le\frac{3z}{\Gamma_0}
 \left(\exp(B_{\rm orb}N^{-1/40})-1\right).
 \tag{15}
\]

Since \(z/\Gamma_0=2^L(1+c_r/3^A)\), this is of order
\(N^{39/40}\), with the report's large fixed constant. It does not by
itself control the current \(O(\log N)\) horizon usefully. In particular,
it would be incorrect to infer finite critical-carry exclusion from global
slack escape without a uniform effective rate.

For a fixed \(h\), every visit \(D_i\le h\) contributes more than
\(2^{-h-1}\) to (14). The global number of such visits is therefore
strictly less than \(2^{h+1}3\alpha/\Gamma_0\), or the corresponding
bound from (15). This is the infinite-orbit counterpart of the report's
finite slack-occupation estimates.

## Recommended report presentation

The strongest explanatory sequence is: one chronological prefix and exact
dictionary (1)--(4); actual/formal split at the first source bit (8)--(9);
then the genuine additional restrictions (10)--(13). Place the infinite
slack observation afterward, with the absence of an effective rate explicit.

The main worked comparison should use the existing J71 witness alongside its
actual \(r=4\) prefix. Use the actual \(r=5\), checkpoint 660 control only
to show that the critical target band is attained by an actual surviving
prefix. No finite control is an actual counterexample. Proofs and source
references above can live behind a compact expository main section.
