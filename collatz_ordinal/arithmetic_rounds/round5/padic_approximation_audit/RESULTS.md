# What rational approximation would have to prove at the boundary

This audit yields an exact reformulation and a gap theorem for the
boundary deficit `K=r`. It also identifies a quantitative obstruction
to transferring general irrationality estimates to that reformulation.
This rational-truncation route alone does **not** prove uniform
exclusion of the boundary, and the literature search is not claimed
to exhaust all available results. The subsequent algebraic-root
transfer in `../algebraic_boundary/RESULTS.md` does exclude `K=r`
for every residual index: it applies Yu directly to the quartic root
and retains the full exponential source-depth requirement.

The verified applications of Rhin and Yu in earlier rounds remain
valid. In particular, the corrected Yu coefficient and its hypotheses
were independently checked against the original rendered pages; the
Round 4 varying-height specialization and effective polynomial cutoff
also pass review. The distinction below concerns an additional
inhomogeneous approximation problem, beyond those applications.

## 1. Exact boundary inverse and its logarithmic form

Write `M=3^r`, `L=2M+1`, and consider a smaller two-complete-phase
source at the residual second checkpoint. Use the exact classification
in `../../round1/variable_phases/NOTE.md`. At the boundary `K=r`, it
forces

\[
b=2\cdot3^{r-1}.                                      \tag{1}
\]

Indeed, `b` is even with `v_3(b)=r-1`, while `a<=L-1=2M` and
`3^a>2^{a+b}`. Since `27<32`, cubing the latter inequality gives
`3b<2a<=4M`. Thus `b` is a positive multiple of `2M/3` strictly below
`4M/3`, proving (1).

Put

\[
x=3^{r-1},\qquad A=12x/2^r,\qquad
u=4^x,\qquad \lambda=\log_3 4.
\]

Here `log_3` means the convergent ternary logarithm, not the real
logarithm to base three. The first inverse numerator is exactly

\[
E_r=A u^4-u+1.                                       \tag{2}
\]

For example, its intermediate endpoint is
`Z=4(3/2)^r 4^{3^r}-1`, and multiplying by `2^b=4^x` gives (2).
Let `h_0(r)` be the least positive integer satisfying

\[
3^{h_0}>2^{h_0-1}3^{r+1}.
\]

The established source bound requires

\[
v_3(E_r)\ge a\ge r+h_0(r).                           \tag{3}
\]

Since `v_3(A)=r`, the map `z -> 1+A z^4` is a strict contraction on
`1+3 Z_3`. It has a unique fixed point `eta_r` there. The factorization

\[
A u^4-u+1=(u-\eta_r)
\bigl(A(u^3+u^2\eta_r+u\eta_r^2+\eta_r^3)-1\bigr)
\]

has a ternary unit as its second factor. The logarithm is an isometry
on `1+3 Z_3`; therefore, on defining

\[
\lambda_r=\frac{\log_3\eta_r}{x},
\]

we obtain the exact identity

\[
\boxed{v_3(E_r)=r-1+v_3(\lambda-\lambda_r).}          \tag{4}
\]

Thus the boundary needs the specific approximation

\[
v_3(\lambda-\lambda_r)\ge h_0(r)+1.                  \tag{5}
\]

This reformulation retains the ordered inverse numerator. It does not
replace the inverse condition by a homogeneous logarithm form.

## 2. Rational truncations, including their exact error orders

Lagrange inversion applied to `eta=1+A eta^4` gives

\[
\log\eta(A)=\sum_{n\ge1}
 \frac1n\binom{4n-1}{n-1}A^n.                         \tag{6}
\]

For completeness, set `w=eta-1=A(1+w)^4`. The coefficient of `A^n`
in `log(1+w)` is
`[w^(n-1)](1+w)^(4n-1)/n`, proving (6). The series converges at our
`A`, since the coefficient has valuation at least `-v_3(n)` and
`nr-v_3(n)` tends to infinity.

Dividing by `x` yields the following rational truncations:

\[
\begin{aligned}
R_1(r)&=12/2^r,\\
R_2(r)&=12/2^r+168\,3^r/4^r,\\
R_3(r)&=12/2^r+168\,3^r/4^r+3520\,3^{2r}/8^r.
\end{aligned}                                       \tag{7}
\]

The first four coefficients of (6) are `1,7/2,55/3,455/4`. Hence

\[
\begin{aligned}
v_3(\lambda_r-R_1(r))&=r+1 &&(r\ge2),\\
v_3(\lambda_r-R_2(r))&=2r &&(r\ge1),\\
v_3(\lambda_r-R_3(r))&=3r+1 &&(r\ge1).
\end{aligned}                                       \tag{8}
\]

There is no unstated numerical error in these identities. In (6)
divided by `x`, the nth term has valuation at least
`(n-1)r+1-v_3(n)`. After the displayed leading terms, every remaining
term has strictly larger valuation. In particular, for `n>=5`,
`n-v_3(n)>=5`, so its valuation is at least `3r+2`.

The logarithm satisfies `lambda/3 == 1 (mod 3)`. For odd `r`, (7)--(8)
give `lambda_r/3 == 4*2^(-r) == -1 (mod 3)`, so (4) gives

\[
\boxed{v_3(E_r)=r\quad\text{for every odd }r.}        \tag{9}
\]

Thus every boundary candidate has even `r`.

For `r>=2`, the definition of `h_0` gives `h_0>=2r+3`. For `r>=4`
it also gives `h_0<=3r`: the required inequality at `h=3r` is
`(9/8)^r>3/2`, which already holds at `r=4` and increases. Combining
(5) with the exact tails (8) proves that any boundary candidate must
satisfy

\[
\boxed{
\begin{aligned}
v_3(\lambda-R_1(r))&=r+1,\\
v_3(\lambda-R_2(r))&=2r,\\
v_3(\lambda-R_3(r))&\ge h_0(r)+1 &&(r\ge4).
\end{aligned}}                                     \tag{10}
\]

The first two equalities hold for every possible even boundary index
`r>=2`. At `r=2`, the last inequality is replaced by the safe bound
`v_3(lambda-R_3)>=min(h_0+1,3r+1)`.

## 3. An exact gap theorem for two hypothetical boundary indices

**Theorem.** If `r<s` both admit smaller sources at their respective
boundary deficits, then

\[
\boxed{r,s\text{ are even},\qquad
v_3(s-r)=r-1,\qquad s-r\ge2\cdot3^{r-1}.}            \tag{11}
\]

**Proof.** By (10), the two errors `lambda-12/2^r` and
`lambda-12/2^s` have different exact valuations `r+1` and `s+1`.
Their difference therefore has valuation `r+1`. On the other hand,
the elementary lifting identity, using the even integer `s-r`, gives

\[
v_3(12/2^r-12/2^s)
=1+v_3(2^{s-r}-1)=2+v_3(s-r).
\]

This proves the exact valuation in (11). The difference is even and
divisible by `3^(r-1)`, proving the size bound. `square`

This is a sparsity restriction, not finiteness. It permits a sequence
of candidate indices with rapidly increasing gaps. In particular, it
does not exclude an arbitrarily sparse subset of the even integers.

## 4. Why a generic irrationality estimate does not finish this route

Let `H(R)` denote the maximum absolute numerator or denominator of a
rational number in reduced form. For the three rational truncations,
the following are consequences of their explicit integer numerators:

| Approximation | `log H`, as `r -> infinity` | Precision forced by a candidate | Required exponent relative to `H` |
|---|---|---|---|
| `R_1` | `r log 2 + O(1)` | exactly `r+1` ternary digits | `log 3/log 2`, approximately `1.585` |
| `R_2` | `2r log 2 + O(1)` | exactly `2r` ternary digits | `log 3/log 2`, approximately `1.585` |
| `R_3` | `2r log 3 + O(1)` | at least `h_0(r)+1` ternary digits | `log 3/(2 log(3/2))`, approximately `1.355` |

For example, the reduced denominator of `R_3` is `2^(3r-6)` for
`r>=4`, and its numerator is asymptotic to `55*9^r`; the numerator
therefore determines its height. Also
`h_0(r)=r log 3/log(3/2)+O(1)`.

Consequently, even a hypothetical general estimate

\[
|\lambda-p/q|_3\ge c\,H(p/q)^{-2-\varepsilon}
\]

would not contradict the precision required in (10). The necessary
approximations are weaker than that lower bound would forbid. No such
exponent-two estimate for `lambda` is asserted here; the comparison
shows that even this strong generic estimate would not suffice.

In particular, it would be incorrect to take only the leading term
`12/2^r` and require it to agree to `h_0(r)+1` digits. The omitted
second term already has exact valuation `r+1`. The precise target is
the moving expression `lambda_r`, or rational approximations with
their changing heights and all required corrections included.

A potentially useful theorem would need to exploit the restricted
powers of two in the denominators, the particular numerators in (7),
or the algebraic relation (2). Mere nonvanishing or irrationality gives
no upper bound on these valuations. A general finite irrationality
exponent with a large constant is also insufficient without the
quantitative comparison above.

## 5. Literature audit and its limits

Yu's verified theorem bounds a nonzero product of algebraic powers
minus one. The form `2^r log_3(4)-12` includes a rational additive
constant. Making that constant into a logarithm would require
`exp_3(12)`, for which the theorem's algebraic-base hypothesis has not
been established. Thus the prior Yu application does not transfer
directly to this expression.

Palojärvi--Seppälä's explicit theorem does address forms with a
constant term. Its precise admissibility condition fails at the
straightforward encodings of `log_3(4)`; details and primary links are
in `SOURCES.md`. Fuchs--Pham's reviewed general group theorem assumes
disjointness from the additive group, so appending an additive
coordinate is not an authorized direct application. An older
one-logarithm paper was located behind a subscription preview; no
unread theorem from it is used. These are statements about the
audited routes, not a claim that no suitable theorem exists anywhere.

## 6. Independent exact controls

`verify_audit.py` imports no repository modules. It reconstructs the
first sixteen coefficients of (6) from `eta=1+A eta^4` and an
independent formal logarithm recurrence. It computes `log_3(4)` to
820 ternary digits in two ways: the alternating series at `3`, and
`2*atanh(3/5)`.

For `r=1,...,200`, it independently solves the quartic by a contraction,
checks (4), and checks all applicable exact tail valuations in (8).
There are 599 tail checks. None of these 200 boundary indices passes
the necessary valuation (3). That finite observation does not prove
uniform exclusion. The receipt records the range, exact outputs, and
checker digest separately from the uniform proofs above.
