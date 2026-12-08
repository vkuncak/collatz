# Long switch prefixes cannot reach the critical central band

Date: 8 December 2026. Baseline: 81b9d1d63d1ec969c6fcbf0633e3c300237d70cd.

## Result and scope

Retain the prescribed residual progression, the actual sixteen-valuation
prefix, the critical total, and the central band from the current workplan.
If the continuation begins with sufficiently many consecutive slots of
type \((1,2)\) or \((2,1)\), **every formal completion at the critical total
lies strictly below the central band**. All remaining positive valuations
are allowed; no suffix is fixed. Every compatible suffix is included as
a subset.

An explicit sufficient number of slots is
\[
\boxed{\quad
q_*(m)=\left\lceil
 \frac{36341(m-1)+1545000}{108477}
\right\rceil,\qquad m=n-16.
\quad}                                                     \tag{1}
\]
Its slope is approximately \(0.335011108345548\). The exact asymptotic
threshold of this formal endpoint argument is \(m/3\); Section 4 proves
both sides with their proper quantifiers. Formula (1) is the effective
all-length certificate, without an ineffective cutoff.

The proof computes an **attained sharp maximum over the entire declared
family**, then places it below the band. It does not test the minimum of
one interpolated example against one integer. Nor does it assume that
actual survivors belong to the slot family. Its actual-word consequence
is a necessary restriction: a critical-total survivor ending in this
central band must leave the pair language before completing \(q_*(m)\)
slots. Exiting the language is not descent.

For every nonbase member of the certified progression, the exclusion is
visible before the workplan's predeclared cut \(p+\lfloor3m/4\rfloor\).
The base \(r=4\) has its separate established actual-infeasibility
certificate. Other carries, deficient totals, and residual parameters
remain outside this result.

## 1. Retained data and established rotation bounds

The prescribed data are
\[
\begin{gathered}
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,\\
z=(3^{L+2}+13)/2^7,\quad T_0=L+7,\quad \kappa=\log_2 3,\\
U_i=\lfloor(L+i+2)\kappa\rfloor-T_0.
\end{gathered}
\]
The actual retained valuation prefix is
\[
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\qquad p=16,\quad t=51,
\]
with odd endpoint \(x\). Put
\[
\begin{gathered}
n=\lfloor17L/8\rfloor,\quad s=U_n,\quad m=n-p,\quad u=s-t,\\
\Lambda=3^m/2^u,\qquad
\Gamma=3^{L+n+2}/2^{T_0+s}\in(1,2),\qquad
\Gamma_p=3^{L+p+2}/2^{T_0+t}.
\end{gathered}
\]
The certified prefix retains every original-target guard, \(U_p-t\ge1\),
and
\[
\Gamma_p\ge3^{181}/2^{221}>2^{50}>56,\qquad
\Lambda/\Gamma=1/\Gamma_p,\qquad \Lambda<1/12.          \tag{2}
\]
The stronger elementary estimate follows from
\(3^{181}>3\cdot2^{270}\). The weaker estimates
\(\Gamma_p>24\) and \(\Lambda<1/12\) already appear in the
certified progression source.

Define
\[
f_i=2^{-\{(L+i+2)\kappa\}}\in(1/2,1),\qquad
H=\sum_{i=p+1}^{n-1}f_i,\qquad
A=\Lambda/3+(\Gamma/3)H.
\]
Here \(A\) is the sharp unrestricted offset after the retained prefix.
Keep
\[
k=9,\quad a=1+\Lambda,\quad c=62\Gamma/3,\quad W=A-c-a>0
\]
and write the unchanged central band as
\[
B_-\le Y-\Lambda x\le B_+,\qquad
B_-=a+W/3=A/3-c/3+2a/3,\quad B_+=a+2W/3.            \tag{3}
\]
Every candidate \(Y\) is odd, not divisible by three, and at least the
original \(N\); all previously stated band feasibility conditions remain
in force.

The formal words below retain length \(n\), total \(s\), the actual
prefix, and every barrier \(S_i\le U_i\). When the full source filter
also holds, these are the established actual original-target guards in
the applicable range \(r\ge4,\ n\le3L-2\). Formal attainment is never
identified with prescribed-source actualness.

We use the proved phase-uniform calibration from
[AGGREGATE_LOSS_CALIBRATION.md](../source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md),
equation (4):
\[
\alpha h-\frac35\le
 \sum_{i=0}^{h-1}2^{-\{v+i\kappa\}}
 \le\beta h+\frac35,\qquad
\alpha=\frac{7159}{10000},\quad
\beta=\frac{36341}{50000},                            \tag{4}
\]
for every real starting phase and every integer \(h\ge0\).
Its proof computes exact phase extrema through length 53 and then uses
block decomposition; it is not a statement inferred from orbit samples.

## 2. Sharp maximum over all remaining completions

Fix
\[
1\le q\le\left\lfloor\frac{m-1}{2}\right\rfloor,\quad
d=p+2q,\quad \ell=m-2q\ge1,\quad \rho=(8/9)^q.         \tag{5}
\]
Immediately after \(P\), place \(q\) consecutive slots, each \((1,2)\)
or \((2,1)\). The remaining \(\ell\) positive valuations are arbitrary,
subject to total \(s=U_n\) and every prefix barrier. This is a union
over all trailing words, not one fixed trailing word.

Put
\[
H_{\rm pre}=\sum_{i=p+1}^{p+2q}f_i,\qquad
H_{\rm tail}=\sum_{i=p+2q+1}^{n-1}f_i,\qquad
H=H_{\rm pre}+H_{\rm tail}.                          \tag{6}
\]

### Theorem 1. Attained formal maximum

The family in (5) is nonempty. Its exact maximum endpoint is
\(\Lambda x+C_q\), with
\[
\boxed{\quad
C_q=7\Lambda-\frac{20}{3}\Lambda\rho
             +\frac{\Gamma}{3}H_{\rm tail}.
\quad}                                                     \tag{7}
\]
It is attained formally by all \((2,1)\) slots followed by
\(S_i=U_i\) for \(d<i\le n\). Equivalently,
\[
\boxed{\quad
A-C_q=\frac{\Gamma}{3}H_{\rm pre}
      -\frac{20}{3}\Lambda(1-\rho).
\quad}                                                     \tag{8}
\]

**Proof.** After \(j\) completed slots the cumulative total is \(t+3j\).
The inequalities \(U_p\ge t+1\), \(U_{i+1}-U_i\ge1\), and
\(U_{i+2}-U_i\ge3\) show that both choices obey every barrier.
For a \((2,1)\) slot, its intermediate sum \(t+3j+2\) is at most
\(U_{p+2j+1}\); the other choice is smaller. The final pair boundary
has \(S_d=t+3q\le U_d-1\).

Taking \(S_i=U_i\) thereafter gives positive increments, joins the
pair boundary, and ends at exactly \(s=U_n\). Thus the entire proposed
upper profile is feasible.

Each nonterminal cumulative sum contributes an independently increasing
term \(3^{n-1-i}2^{S_i}\) to the ordered numerator. All \((2,1)\)
choices maximize the odd slot positions, while pair boundaries do not
depend on the choices. Every remaining sum is simultaneously maximized
by \(U_i\). This proves global formal maximality.

The numerator of \((2,1)^q\) is \(7(9^q-8^q)\), contributing
\(7\Lambda(1-\rho)\) to the final normalized offset. The first
remaining numerator term is \(\Lambda\rho/3\). All its subsequent
terms at their upper positions are \((\Gamma/3)f_i\). Adding gives
(7); subtraction from \(A\) gives (8).
The hypothesis \(\ell\ge1\) is essential for the separate boundary
term. No assertion is made here for a word consisting of slots alone. ∎

For one particular pattern \(\epsilon_i\in\{0,1\}\), its sharp maximum
is
\[
C_{q,\epsilon}=C_q-
 \frac{2\Lambda}{9}\sum_{i=0}^{q-1}(1-\epsilon_i)(8/9)^i,       \tag{9}
\]
so
\[
0\le C_q-C_{q,\epsilon}\le2\Lambda(1-\rho)<1/6.               \tag{10}
\]
Thus a bound on \(C_q\) applies to all \(2^q\) choices, not only the
maximizing pattern. If a suffix is fixed separately, its allowed words
form a subset; the maximum (7) remains an upper bound, though attainment
with that suffix is not asserted.

## 3. Uniform central-band exclusion

### Theorem 2. Effective exclusion at a growing number of slots

Under the retained hypotheses and (5), if \(q\ge q_*(m)\) from (1),
then \(C_q<B_-\). No word in the entire formal family reaches the
central band. This includes every exact-source word and every
restriction to a compatible suffix.

**Proof.** The strict upper-endpoint exclusion is
\[
A-C_q>c+2W/3.
\]
Using (8) and the unchanged band definition, and multiplying by
\(3/\Gamma\), this is equivalent to
\[
H_{\rm pre}-\frac23H
 >\frac{62}{3}-\frac2\Gamma+
       \frac{56/3-20\rho}{\Gamma_p}.                         \tag{11}
\]
The right side is strictly less than
\[
\frac{62}{3}-1+\frac13=20,                                  \tag{12}
\]
because \(1<\Gamma<2,\ \Gamma_p>56,\ \rho>0\).

Retain the overlap in \(H=H_{\rm pre}+H_{\rm tail}\). Applying (4)
to the two disjoint intervals gives
\[
\begin{aligned}
H_{\rm pre}-\frac23H
 &=\frac13H_{\rm pre}-\frac23H_{\rm tail}\\
 &\ge\frac23\bigl[(\alpha+2\beta)q-\beta(m-1)\bigr]-\frac35.
\end{aligned}                                                     \tag{13}
\]
Now \(\alpha+2\beta=108477/50000\), so \(q\ge q_*(m)\) is exactly
\[
(\alpha+2\beta)q-\beta(m-1)\ge309/10.
\]
The last line of (13) is at least \(20\), strictly greater than (12).
This proves (11) and \(C_q<B_-\). ∎

The coefficient
\[
\frac{\beta}{\alpha+2\beta}=\frac{36341}{108477}
\]
improves on separate estimates of two overlapping intervals. The
improvement comes from the exact split (13), not from a new independence
or equidistribution premise.

### Corollary 2.1. Conditional growing-length decoder restriction

If the actual trajectory survives every original-target guard through
odd index \(n\), has total \(s=U_n\), and ends in the declared central
band, then after \(P\) it cannot complete \(q_*(m)\) slots all belonging
to \(\{(1,2),(2,1)\}\).

Indeed, its actual trailing valuations would make it a member of the
excluded formal family. Hence at least one of those slot tests must
reject. This conclusion is conditional on the full critical-total,
central-band survivor hypothesis; it is not an unconditional rejection
deadline for the source.

There is no conflict with every fixed pattern occurring on an infinite
parameter cylinder. The new hypotheses select an entire continuation
and its endpoint, rather than just its fixed initial source digits.

### Corollary 2.2. The exclusion fits the declared aggregate cut

For every integer \(m\ge383\),
\[
2q_*(m)\le\lfloor3m/4\rfloor.                               \tag{14}
\]
Also \(q_*(m)\le\lfloor(m-1)/2\rfloor\) for every \(m\ge330\).
For the certified progression, \(j\ge1\) implies \(r\ge6\) and hence
\(m\ge3084\), so (14) applies.

**Proof.** Write
\[
q_*(m)=\lceil A_0m+B_0\rceil,\qquad
A_0=\frac{36341}{108477},\quad B_0=\frac{1508659}{108477}.
\]
The sufficient inequality
\[
2(A_0m+B_0+1)\le3m/4-3/4
\]
holds as soon as
\[
m\ge\frac{2B_0+11/4}{3/4-2A_0}
  =\frac{13262519}{34703}<383.
\]
Use \(\lceil y\rceil<y+1\) and
\(\lfloor3m/4\rfloor\ge3m/4-3/4\) to obtain (14).
The inequality \(A_0m+B_0+1<(m-1)/2\) holds at \(m=330\)
and is preserved because \(A_0<1/2\). This proves the domain bound.
Finally \(m\) is increasing in \(r\), and its value at \(r=6\) is
\(3084\). ∎

For the base \(j=0\), \(m=330\) and \(q_*=125\), giving 250
slot positions, whereas the declared cut retains 247 positions after
\(P\). We do not claim (14) there. The established exact base trajectory
becomes infeasible at odd index 216, before the declared cut
\(p+247=263\); that is a separate finite certificate.

The new exact endpoint control also resolves the base within this slot
family at \(q=123\), using only 246 positions after \(P\). If
\(Y_0\) is the first admissible odd, nonmultiple-of-three candidate
in the band, the exact rational comparisons give
\[
\begin{aligned}
0.135890788357&\le C_{123}-B_-<0.135890788358,\\
-0.568199836433&\le C_{123}-(Y_0-\Lambda x)<-0.568199836432.
\end{aligned}
\]
Thus the formal maximum is above the real band bottom but below every
eligible integer endpoint. This finite integer-spacing exclusion fits
the cut and must not be reported as exclusion of the whole real band
at \(q=123\). The real-band exclusion already holds at \(q=124\)
in this exact base control; formula (1) conservatively gives 125.

If an actual prefix retains the slots through \(q_*\), its upper loss
already exceeds the contract threshold there. At every later feasible
cut, upper loss is nondecreasing. Thus for \(j\ge1\) this entire
restricted family meets the aggregate-loss exclusion before the
predeclared cut. If the actual prefix leaves the pair language earlier,
this theorem makes no claim about its loss or descent.

## 4. The formal threshold is asymptotically one third

The next statements concern the relaxed formal endpoint calculation,
not actual survival probabilities or exact prescribed-source endpoints.
Put
\[
\mu=\int_0^1 2^{-v}\,dv=\frac{1}{2\log2}.
\]

### Lemma 3. Uniform rotation averages

For \(f(v)=2^{-\{v\}}\) and irrational \(\kappa=\log_2 3\),
\[
\sup_v\left|
 \frac1h\sum_{i=0}^{h-1}f(v+i\kappa)-\mu
 \right|\longrightarrow0\qquad(h\to\infty),                 \tag{15}
\]
and consequently
\[
\sup_{v,\ 0\le h\le m}
 \left|\sum_{i=0}^{h-1}f(v+i\kappa)-\mu h\right|=o(m).        \tag{16}
\]

**Proof.** For nonzero integer \(a\), the geometric-series identity gives
\[
\sup_v\left|
 \frac1h\sum_{i=0}^{h-1}e^{2\pi ia(v+i\kappa)}
 \right|\le\frac{2}{h|1-e^{2\pi ia\kappa}|}\longrightarrow0.
\]
The denominator is nonzero by irrationality. By linearity the claim
holds for every trigonometric polynomial. Every continuous periodic
function is uniformly approximated by such polynomials: convolve with
the nonnegative Fejer kernels
\[
K_M(v)=M^{-1}\left|\sum_{a=0}^{M-1}e^{2\pi iav}\right|^2.
\]
Their integrals equal one; their mass outside a fixed neighborhood of
zero tends to zero by the geometric-series bound. Uniform continuity
proves uniform convergence of the convolutions. Thus rotation averages
of every continuous periodic function converge uniformly in the phase
to its integral.

For the jump of \(f\), fix \(\delta>0\). A continuous periodic minorant
replaces \(f\) on \([0,\delta]\) by the line from \(1/2\) to
\(f(\delta)\), retains \(f\) on \([\delta,1)\), and assigns the
minorant value \(1/2=f(1^-)\) at the identified endpoints. This line
lies below \(f\). A continuous periodic
majorant retains \(f\) up to \(1-\delta\) and then joins
\(f(1-\delta)\) to \(1\), lying above \(f\). Their integrals differ
from \(\mu\) by at most \(\delta/2\). Apply the continuous result and
let \(\delta\) tend to zero to obtain (15).

For a prescribed error tolerance, (15) bounds the errors at all lengths
above a fixed threshold by the tolerance times the length. At smaller
lengths the errors are uniformly bounded. Dividing by \(m\), then
letting \(m\) grow, proves (16). ∎

### Theorem 4. Both sides of the one-third threshold

Fix \(\varepsilon>0\). For sufficiently large members of the certified
progression, uniformly over integers \(q\) in (5):

1. If \(q\ge(1/3+\varepsilon)m\), every endpoint of the formal slot-prefix
   family lies below the central band.
2. If \(q\le(1/3-\varepsilon)m\), there is an admissible odd \(Y\) in
   that band such that **every** switch pattern has a formal completion,
   preserving total and all barriers, with
   \[
   0\le X-Y<\Gamma/6<1/3.                                  \tag{17}
   \]

The second statement asserts near-completions, not exact equality,
complete source compatibility, or actualness of the selected slots.
No assertion at \(q=m/3+o(m)\) is made.

**Proof.** Uniformly over (5), (16) gives
\[
A=\frac{\Gamma\mu}{3}m+o(m),\qquad
B_-=\frac{\Gamma\mu}{9}m+o(m),\qquad
C_q=\frac{\Gamma\mu}{3}(m-2q)+o(m).
\]
Here \(1<\Gamma<2\), and \(\Lambda,a,c\) are uniformly bounded.
Thus
\[
C_q-B_-=\frac{2\Gamma\mu}{9}(m-3q)+o(m).                    \tag{18}
\]
The negative linear margin proves the first assertion.

For the second, choose the least odd integer not divisible by three
that is at least \(\Lambda x+B_-\). The allowed residues \(1,5\bmod6\)
have maximum spacing four, so
\[
0\le Y-(\Lambda x+B_-)<4.
\]
The band width \(W/3\) tends to infinity, so this \(Y\) lies in the
band eventually. Moreover \(\Lambda x>N\): its original-source term
is \(3^nz/2^s>\Gamma(N+1)>N\), and its retained prefix offset is
positive. The original endpoint target is therefore retained.

Fix any switch pattern. Its maximum differs from \(C_q\) by less
than \(1/6\), by (10), so the positive linear margin in (18) puts
that maximum above \(Y-\Lambda x\). For its minimum, take all
remaining valuations except the last equal to one, letting the last
absorb the rest of the total. This is feasible: intermediate sums
increase by one from \(S_d\), and the final sum remains \(U_n\).
Its offset is at most
\[
7\Lambda(1-\rho)
 +\Lambda\rho\bigl(1-(2/3)^\ell\bigr)<7\Lambda<1<B_-.
\]
Thus the two feasible profiles bracket the selected \(Y\).

Starting at the upper profile, lower each free cumulative coordinate
in increasing index order, one unit at a time, until it reaches its
minimum. Predecessors are already minimal and successors remain
larger; every barrier, positivity, the slots, and the terminal total
are preserved. A unit decrease at index \(i\) changes the final
offset by
\[
3^{n-1-i}2^{S_i-1-s}<\Gamma/6,
\]
using \(S_i\le U_i\) and strict inequality between the relevant powers
of two and three. Stop at equality or just before crossing \(Y\)
from above. This proves (17), for every pattern with the same \(Y\),
without imposing the complete source congruence. ∎

Formula (1) remains the effective all-length certificate. Theorem 4
identifies the asymptotic boundary of this relaxation and supplies no
numerical cutoff for a given \(\varepsilon\). Its near-completions are
not actual residual counterexamples.

## 5. Consequence and remaining obligations

This is a new endpoint restriction on a growing family: roughly two
thirds of the remaining odd positions cannot consist of these initial
valuation pairs if the actual critical-total endpoint is in the declared
central band. The patterns may have arbitrarily many runs and arbitrary
combinatorial complexity. No fixed prime support, sparse description, or
missing recovered theorem is assumed.

A survivor can still leave the pair language early, end in another carry
interval, or have total below \(U_n\). This theorem supplies no cover of
those cases, no polynomial crossing bound, no residual-family descent,
and no universal Collatz coverage.

## 6. Verification and source references

The accompanying verifier and receipt check sharp maxima and minima by
independent exhaustive small composition enumeration, fixed-pattern
maxima and coordinate paths, exact constants and cut inequalities, and
one complete \(r=4\) endpoint calibration across the exclusion threshold.
No enormous ordinary source outside \(r=4\) is materialized. Uniform
claims rest on the proofs above.

The recorded driver passes **9,461 exact assertions**. It enumerates
6,614 compositions, of which 4,522 satisfy the barriers, in 48 slot
families and 176 fixed-pattern classes. It independently checks 828
unit steps on the stated interpolation paths. The new \(r=4\) control
uses \(q=120\) all-\((2,1)\) slots and 350 coordinate decreases to
produce a formal completion with
\[
0.073176255596\le X-Y_0<0.073176255597.
\]
All formal original-target guards pass by direct rational evaluation.
The word agrees with the prescribed source through exactly 55 bits,
checked both from the full numerator difference and from the inverted
source representative, and fails the complete 640-bit source condition.
It is not an actual surviving word. The same receipt contains the
\(q=123\) integer-spacing and \(q=124,125\) real-band exclusions,
with exact rational numerators and denominators. It binds the new proof,
driver, and frozen dependency files by SHA-256.

Established sources retained:

- research_report/sections/interior_cell_arithmetic.tex:
  cellround:band and the certified progression paragraph.
- research_report/sections/residual_carry_pruning.tex:
  carryprune:source, carryprune:barrier, and the fixed-total maximum.
- research_report/sections/residual_parameter_appendix.tex:
  paramcarry:small-step.
- research_report/sections/critical_reassessment.tex:
  reassess:contract and reassess:three-bit.
- research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md:
  equations (1)–(4), including the uniform 53-term rotation bounds.
- research_directions/source-contract-tests-2026-12-08/FINITE_DECODER_OBSTRUCTION.md:
  fixed-pattern cylinders and the local source decoder.

No historical source or receipt is modified, no historical Lean suite
is replayed, and no external peer review is claimed.
