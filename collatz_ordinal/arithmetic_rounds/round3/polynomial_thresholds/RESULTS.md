# Round 3: first coefficient contraction and exceptional-size bounds

## Results and provenance

A first crossing of the affine multiplier below one gives actual descent whenever the start exceeds an explicit threshold. Rhin's theorem makes that threshold polynomial in the odd-step count. Continued fractions give much sharper exact bounds for finite odd-count budgets.

The basic offset bound, threshold, Rhin deduction, and record interpretation also appear in Ruud H. G. van Tol's 2026 draft, *Collatz, but stop at the drop; A game with two letters: the proofs*, Chapter 7:

https://oeis.org/A122442/a122442_14.pdf

We credit that existing related derivation. The arguments, algorithms, and finite checks below were independently derived and run; no formal-verification assertion, large trajectory check, or numerical table from that draft is assumed.

This round adds an exact application to the residual family, a proof and implementation of the finite-budget maximum, and the sharp ordered-offset bound. The central limitation remains: none of these results proves that an actual trajectory has a coefficient crossing.

## 1. The first coefficient crossing

For a chronological word \(Q\), write
\[
F_Q(N)=\frac{3^sN+\beta_Q}{2^t}.
\]
Call \(Q\) a **first coefficient-crossing word** if its full multiplier is below one and every proper prefix has multiplier at least one.

The final bit must be zero. If \(s\ge1\), its total length is forced:
\[
2^{t-1}\le3^s<2^t,\qquad
t=t_s=\lceil s\log_2 3\rceil=\operatorname{bitlength}(3^s). \tag{1}
\]
The inequalities use the previous prefix and the last even step. Equality between a positive power of three and a power of two is impossible.

Let \(i_j\) be the zero-based position of the \(j\)-th odd step. The exact ordered offset is
\[
\beta_Q=\sum_{j=1}^s3^{s-j}2^{i_j}.
\]
Before that step, the multiplier has not crossed:
\[
2^{i_j}\le3^{j-1}.
\]
Consequently,
\[
\beta_Q\le s3^{s-1}.                                       \tag{2}
\]

**Exceptional-size theorem.** Define, for \(s\ge1\),
\[
\tau(s)=\frac{s3^{s-1}}{2^{t_s}-3^s}.
\]
If an actual trajectory from \(N\) has a first coefficient crossing with \(s\) odd steps and \(N>\tau(s)\), then
\[
C^{t_s}(N)<N.                                              \tag{3}
\]
Moreover, no earlier step was below \(N\), because its multiplier was at least one and its additive offset was nonnegative. Thus the first coefficient crossing is its first actual descent.

Proof: (2) gives \((2^{t_s}-3^s)N>\beta_Q\), exactly the inequality \(F_Q(N)<N\).

If \(s=0\), the first crossing is the one-letter word 0 and every positive integer realizing it descends immediately. For \(s=1\), \(t_s=2\) and \(\tau(1)=1\); the exceptional start \(N=1\) returns to itself under 10. The strict size condition in (3) is necessary for this example.

The theorem is conditional on an actual crossing. It does not replace the actual parity sequence by a freely chosen word.

## 2. The sharp ordered-offset bound

There is a computable improvement to (2):
\[
B(s)=\sum_{j=0}^{s-1}3^{s-1-j}2^{\lfloor j\log_2 3\rfloor}. \tag{4}
\]
For every first coefficient-crossing word with \(s\) odd steps,
\[
\beta_Q\le B(s).
\]
This is sharp over formal first-crossing words.

Indeed, the preceding argument bounds the \(j\)-th odd position by
\[
i_j\le\lfloor(j-1)\log_2 3\rfloor.
\]
All upper bounds can be attained simultaneously. Place the \(j\)-th odd step at precisely that position, and fill the remaining positions up to \(t_s\) with zeroes. These positions increase by one or two. Between the \(j\)-th and \((j+1)\)-st odd steps, every prefix length is at most \(\lfloor j\log_2 3\rfloor\), so the multiplier stays at least one. After the last odd step it stays at least one through length \(t_s-1\), then crosses at \(t_s\). The resulting word attains (4).

No logarithmic rounding is needed to compute (4):
\[
B(0)=0,\qquad
B(s+1)=3B(s)+2^{\operatorname{bitlength}(3^s)-1}.            \tag{5}
\]
Thus \(N>B(s)/(2^{t_s}-3^s)\) is a sharper sufficient descent condition.

Sharpness here refers to the affine offset among formal words. It does not assert that some positive integer in the associated parity class lies below the threshold or fails to descend. Those integrality constraints are part of the remaining width problem.

## 3. A global polynomial threshold from Rhin

We use the universal version of Rhin's bound explicitly verified in Round 2:
\[
|u_0+u_1\log2+u_2\log3|\ge H^{-13.3},
\quad H=\max(|u_1|,|u_2|)\ge2.
\]
The external statement and its access limitations are documented there; it is also printed in Siefken, Proposition 31, page 27:

https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf

For \(s\ge1\), put
\[
\Lambda=t_s\log2-s\log3>0.
\]
Here \(t_s\ge2\), \(t_s>s\), and the coefficient height is exactly \(H=t_s\), so the hypothesis is satisfied. Since \(e^\Lambda-1>\Lambda\),
\[
2^{t_s}-3^s
 =3^s(e^\Lambda-1)
 >3^st_s^{-13.3}.
\]
Therefore
\[
\tau(s)<\frac{s\,t_s^{13.3}}3
 \le\frac{s(2s)^{13.3}}3
 <\frac{2^{14}s^{15}}3.                                   \tag{6}
\]
The inequality \(t_s\le2s\) follows from \(3^s<4^s\). The cases \(s=1,2\) are included; there is no unstated large-height restriction.

The fractional exponent in (6) can be retained using only integer arithmetic. If \(S\ge1\) and
\[
2^{133}S^{143}\le(3N)^{10},                               \tag{7}
\]
then every first coefficient crossing with at most \(S\) odd steps gives actual descent. Indeed, (7) is exactly \(S(2S)^{13.3}/3\le N\), while the first inequality in (6) is strict.

Define the largest budget supplied by this uniform estimate:
\[
S_{\mathrm R}(N)
 =\left\lfloor
   \left(\frac{(3N)^{10}}{2^{133}}\right)^{1/143}
  \right\rfloor.                                         \tag{8}
\]
The checker computes this root by integer arithmetic and verifies the two adjacent inequalities. A value zero means that this particular bound gives no positive odd-count budget; it does not mean no crossing exists.

## 4. Exact maximum over an odd-count budget

Set \(\alpha=\log_2 3\). Start with Stern--Brocot neighbors
\[
L=1/1<\alpha<U=2/1.
\]
Repeatedly replace the lower or upper neighbor by their mediant, according to which side of \(\alpha\) it lies on. For a prescribed integer budget \(S\ge1\), stop when the denominator sum exceeds \(S\). Let the terminal upper neighbor be \(p/q\).

**Exact envelope theorem.**
\[
\max_{1\le s\le S}\tau(s)=\tau(q),                         \tag{9}
\]
and \(q\) is the unique maximizing odd count. The upper neighbors encountered by the walk are exactly the strict record indices of \(\tau\).

### Independent proof

Write the terminal neighbors as
\[
L=p_\ell/q_\ell<\alpha<p_u/q_u=U,
\quad
p_uq_\ell-p_\ell q_u=1,
\quad
q_\ell+q_u>S.
\]
Both denominators are positive. The upper error
\[
\epsilon_u=p_u-q_u\alpha
\]
starts in \((0,1)\) and decreases whenever the upper neighbor is replaced, so \(p_u=\lceil q_u\alpha\rceil\). The lower error \(\epsilon_\ell=p_\ell-q_\ell\alpha\) is negative.

For any \(1\le s\le S\), unimodularity gives integers \(a,b\) with
\[
(t_s,s)=a(p_u,q_u)+b(p_\ell,q_\ell).
\]
Its error \(t_s-s\alpha\) is positive. Hence \(a\ge1\): if \(a\le0\), positivity of the denominator forces \(b>0\), making the error negative. Also \(b\le0\), since \(a,b\ge1\) would give \(s\ge q_u+q_\ell>S\).

It follows that
\[
s\le aq_u,\qquad t_s-s\alpha\ge a\epsilon_u.
\]
For the positive integer \(a\), Bernoulli's inequality gives
\[
2^{a\epsilon_u}-1\ge a(2^{\epsilon_u}-1).
\]
Consequently,
\[
\tau(s)
 =\frac{s}{3(2^{t_s-s\alpha}-1)}
 \le\frac{aq_u}{3(2^{a\epsilon_u}-1)}
 \le\tau(q_u).
\]
Equality requires \(a=1,b=0\), hence \(s=q_u\). Every replacement of the upper neighbor increases its denominator and decreases its positive error, so its \(\tau\) value strictly increases. This proves both assertions.

This proof is independent of Rhin. For finite budgets, only certified comparisons with \(\alpha\) are required.

### Recomputed envelope examples

| Odd-count budget \(S\) | Maximizing odd count \(q\) | \(t_q\) | \(\lfloor\max_{s\le S}\tau(s)\rfloor\) |
|---:|---:|---:|---:|
| 10 | 5 | 8 | 31 |
| 100 | 94 | 149 | 3,326 |
| 1,000 | 971 | 1,539 | 330,587 |
| 10,000 | 9,616 | 15,241 | 7,795,714 |
| 1,000,000 | 190,537 | 301,994 | 984,572,779,224 |
| 10,781,273 | 190,537 | 301,994 | 984,572,779,224 |
| 10,781,274 | 10,781,274 | 17,087,915 | 294,401,822,513,350 |

The values for 190,537 and its next record also appear in van Tol's draft. Here they were independently certified; no claimed exhaustive check of starting integers from that source is used.

## 5. Application to the residual family

For
\[
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1,
\]
the envelope gives the largest budget certified by the coarse threshold \(\tau\): find the first upper-record denominator \(q_*\) with \(\tau(q_*)\ge N_r\). Every first coefficient crossing with at most \(q_*-1\) odd steps then gives actual descent.

| \(r\) | \(L_r\) | Largest budget certified by the exact \(\tau\) envelope |
|---:|---:|---:|
| 1 | 7 | 16 |
| 2 | 19 | 1,635 |
| 3 | 55 | 397,573,378 |
| 4 | 163 | 8,698,648,824,056,032,456,078,192 |

At the next record, the coarse threshold ceases to certify descent. This is not an actual exception: the trajectory may have a smaller offset, may already have crossed earlier, or may still descend.

For example, at \(r=3\), the previous record \(s=171,928,773\) has
\[
\lfloor\tau(s)\rfloor=32,030,557,096,917,146
 <N_3=36,028,797,018,963,967.
\]
The next record is \(s=397,573,379\), with
\[
\lfloor\tau(s)\rfloor=1,252,079,477,191,397,300>N_3.
\]
The complete exact comparisons, including the larger \(r=4\) values, are in receipt.json.

The uniform Rhin budgets are less sharp but apply symbolically at every parameter. Some exact values from (8) are
\[
S_{\mathrm R}(N_2)=1,\quad S_{\mathrm R}(N_3)=8,\quad
S_{\mathrm R}(N_4)=1530,\quad
S_{\mathrm R}(N_5)=10121546325.
\]
A particularly simple sufficient budget, for \(L\ge14\), is
\[
s\le 2^{\left\lfloor(10L-133)/143\right\rfloor}.             \tag{10}
\]
To verify it, substitute this power of two into (7):
\(2^{133}s^{143}\le2^{10L}<(3(2^L-1))^{10}\).
For \(r=6,7,8\), (10) respectively permits \(2^{101},2^{305},2^{916}\) odd steps.

### The precise remaining milestone

A uniform proof that \(N_r\) has a coefficient crossing within (10) would imply descent for that residual family. In particular, any fixed polynomial bound in \(L_r\) for the odd count before a crossing would suffice for all sufficiently large \(r\), because \(2^{L_r}\) eventually dominates the polynomial threshold in (6).

Neither the polynomial estimate nor the continued-fraction envelope proves that a crossing occurs. The unresolved trajectory question is whether the actual parity sequence eventually satisfies \(2^t>3^s\) within the stated budget. The additive offset has been controlled conditionally on that event.

## 6. Finite actual-trajectory controls

These are eight explicit computations, not an induction in \(r\).

| \(r\) | First coefficient-crossing length \(t\) | Odd count \(s\) | Actual descent at that step |
|---:|---:|---:|:---:|
| 1 | 15 | 9 | yes |
| 2 | 56 | 35 | yes |
| 3 | 135 | 85 | yes |
| 4 | 604 | 381 | yes |
| 5 | 1,823 | 1,150 | yes |
| 6 | 5,870 | 3,703 | yes |
| 7 | 17,075 | 10,773 | yes |
| 8 | 50,085 | 31,600 | yes |

The checker follows the actual integer map, verifies every earlier coefficient is at least one, checks the affine offset identity at the crossing, and verifies \(N_r>\tau(s)\). Parity-byte hashes make the finite prefixes reproducible without storing long digit strings.

## 7. Certification and reproduction

Run the adjacent thresholds.py. It uses only the Python standard library, imports no repository implementation, and performs no floating-point arithmetic. Its receipt includes the script hash.

Independent controls include:

- All 4,404 formal first coefficient-crossing words with at most 12 odd steps. Each word is realized by a positive integer above its sharp threshold and replayed. The observed maximum offsets equal (4) at every checked odd count.
- Direct integer-power evaluation of every \(\tau(s)\) for \(1\le s\le20,000\). Its 34 record indices agree with the Stern--Brocot walk, both with exact power comparisons and with rational logarithmic enclosures.
- Independent interval and integer-power evaluations of every record floor in that range.
- The eight actual residual prefixes above.

Large denominators are handled without constructing \(3^s\). For \(x=2,3\), use \(z=(x-1)/(x+1)\) and
\[
\log x=2\sum_{j=0}^{n-1}\frac{z^{2j+1}}{2j+1}+R,\qquad
0<R<\frac{2z^{2n+1}}{(2n+1)(1-z^2)}.
\]
These rational intervals certify every side comparison in the mediant walk. They also enclose
\(\Lambda=t_s\log2-s\log3\). Positive Taylor series with a geometric remainder bound then enclose \(e^\Lambda-1\), hence
\[
\tau(s)=s/[3(e^\Lambda-1)].
\]
A floor is accepted only when both rational endpoints have the same integer floor. All reported large budgets were resolved with 400 terms in the logarithm series. The code refines the enclosure if necessary.

The finite-envelope certificates do not use Rhin. The symbolic all-parameter polynomial bound does. This distinction is retained in both the proofs and the receipt.
