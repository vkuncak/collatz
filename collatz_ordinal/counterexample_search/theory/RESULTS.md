# Compressed period tests and exact exits from repeated parity patterns

Date: 6 December 2026.  This is a new, standalone investigation in the
counterexample-search directory.  It changes none of the frozen cycles 1–12.

## Result

No positive integer counterexample was found by these period tests.
We constructed exact, replayable exclusions for **21 specified enormous
parity periods**, including three nonbalanced words.  Their lengths range
from 217,976,794,617 to 139,694,794,708,741,478,486,001,936,819 shortcut steps.
The fixed point of every word lies strictly between consecutive integers.
The calculations also certify that every state of each corresponding
positive *rational* cycle exceeds `2^71`; exclusion is therefore by
nonintegrality, not by a small cycle minimum.

The 18 balanced words are controls: Knight's published theorem already
excludes nontrivial integer high/Christoffel cycles.  The three deliberate
nonbalanced perturbations are separately checked and have pairwise distinct
cyclic `00` counts.  No literature novelty, general new cycle bound, or
coverage of arbitrary words with the same counts is claimed.

A separate exact theorem determines how long an integer can follow any
fixed repeated parity word.  It prevents a long expanding prefix from being
mistaken for perpetual repetition.  Six finite critical-prefix integers,
with 1,000, 10,000, or 100,000 guaranteed steps before any first descent,
are supplied for independent complete trajectory evaluation.

## 1. Periods have an exact integer obstruction

Use the shortcut map `C(n)=n/2` for even `n` and `(3n+1)/2` for odd `n`.
For a nonempty chronological parity word `w`, let its length be `k`, its
number of odd symbols be `s`, and its nonnegative affine offset be `B`.
Set `A=3^s`, `D=2^k`.  On the exact parity cylinder,

\[
C^k(n)=F_w(n)=\frac{An+B}{D}.
\]

The unique candidate periodic point is

\[
\xi_w=\frac{B}{D-A}.
\]

For a word with an odd symbol, `B>0`.  If `A>D`, the fixed point is negative,
so that word cannot be a positive integer period.  If `A<D`, it is a
positive rational, and the word is a positive integer period precisely
when `D-A` divides `B`.  To justify sufficiency as well as necessity, note
that `A` is odd: integrality of `(An+B)/D` fixes a unique residue modulo
`D`, and the parity-cylinder lemma identifies that residue with `w`.
The positive integer fixed point therefore follows the asserted parities.
The word consisting only of zeroes has fixed point zero and is irrelevant
to a positive counterexample.

This also gives an especially small modular certificate.  If some integer
`m>1` satisfies

\[
A\equiv D\pmod m,\qquad B\not\equiv0\pmod m,
\]

then `(D-A)n=B` has no integer solution.  Primality of `m` is unnecessary.
The record contains such an additional obstruction for 12 of the balanced
controls.  For example, `upper_convergent_7` has `A=D=2` and `B=3` modulo 5.

These facts are the usual affine cycle formula; their derivation here uses
the repository's existing parity-cylinder algebra rather than a new
assumption about convergence.

## 2. Exact exit time from a repeated word

**Theorem.** Fix a nonempty word `w` and a positive integer `n`.  Put

\[
T=(D-A)n-B.
\]

If `T` is nonzero, the number of initial parity symbols of the unrestricted
orbit of `n` that agree with `www...` is exactly

\[
\boxed{v_2(|T|)}.
\]

Consequently the exact number of full consecutive copies of `w` is
`floor(v2(|T|)/k)`.  If `T=0`, `n` is the integer fixed point just discussed.

**Proof.** For `r>=1`, the repeated word has affine coefficients

\[
A_r=A^r,\quad D_r=D^r,\quad
B_r=B\sum_{j=0}^{r-1}A^{r-1-j}D^j.
\]

The geometric-sum identity gives

\[
A^r\bigl((D-A)n-B\bigr)
=(D-A)(A^r n+B_r)-BD^r.
\]

Both `A` and `D-A` are odd.  Thus `D^r` divides `T` if and only if it
divides `A^r n+B_r`, which by the parity-cylinder lemma is equivalent to
the first `rk` symbols being `w^r`.  Reducing the unique cylinder for a
sufficiently large `r` modulo `2^ell` proves, for every `ell`, that the
first `ell` symbols agree exactly when `2^ell` divides `T`.  This yields
the stated first mismatch without assuming an infinite integer orbit
realizes the desired pattern.

For an expanding word `A>D`, the positive quantity `(A-D)n+B` is nonzero,
so the number `r` of repeated blocks necessarily obeys

\[
kr\le v_2((A-D)n+B)\le
\left\lfloor\log_2((A-D)n+B)\right\rfloor.
\]

For example, `w=110` has `(A,D,B)=(9,8,5)`, so its exact matching length is
`v2(n+5)`.  For every `r>=1`,

\[
n=2^{3r}-5
\quad\stackrel{(110)^r}{\longmapsto}\quad 9^r-5,
\]

and the next parity is zero, so the next `110` block does not start.  This
constructs arbitrarily long expanding prefixes while proving exactly where
their periodic pattern ends.  The behavior after that endpoint remains a
separate trajectory question.

The stopped-at-one convention can only terminate earlier; using the
unrestricted arithmetic map in this theorem cannot create a counterexample
to stopped execution.

`pump_exit_checks.py` independently compares the theorem with actual
step-by-step arithmetic on 67,320 word/input pairs: every word through
length eight, 128 small inputs and four large inputs per word.  It also
checks the displayed family directly through `r=1000`.  The eight
zero-defect controls belong to the familiar integer cycle on 1 and 2.

## 3. A rigorous necessary ratio interval

Let a positive integer cycle have `s` odd states, total shortcut length `k`,
and every state at least `M`.  Multiplication of the odd-to-odd identities
gives

\[
\frac{2^k}{3^s}=\prod_{i=1}^{s}\left(1+\frac1{3x_i}\right),
\]

and hence

\[
0<k\log2-s\log3<\frac{s}{3M}.
\]

Thus `k/s` lies in the very narrow interval

\[
\log_2 3<\frac{k}{s}<
\frac{\log3+1/(3M)}{\log2}.
\]

All logarithmic enclosures in the program are rational.  For
`z=(x-1)/(x+1)`, it uses

\[
2\sum_{j=0}^{J-1}\frac{z^{2j+1}}{2j+1}
<\log x<
2\sum_{j=0}^{J-1}\frac{z^{2j+1}}{2j+1}
+\frac{2z^{2J+1}}{(2J+1)(1-z^2)}.
\]

At `M=2^71`, the outward interval is inside the Farey-neighbor interval

\[
\frac{103768467013}{65470613321}
<\frac{k}{s}<
\frac{10439860591}{6586818670}.
\]

The cross determinant is one.  Every rational strictly between these
neighbors has denominator at least

\[
65470613321+6586818670=72057431991.
\]

This gives a replayed elementary necessary bound `s>=72,057,431,991`.
It is intentionally presented as a validation calculation, **not an
improvement on the stronger published cycle restrictions**.  Hercher's
paper obtains the `1.375*10^11` odd-state threshold from a verified interval
smaller than `2^71`.  The structured period tests start beyond that stronger
threshold, at `s=137,528,045,312`.

The use of `M=2^71` is conditional on the external published verification;
this program does not reproduce the verification of all integers below it.
The ratio inequality cannot eliminate all periods: it is only a necessary
condition, and increasingly accurate rational approximants continue to
pass it.

## 4. Exact interval evaluation of a gigantic compressed word

The straight-line grammar has only three constructors: a bit, chronological
concatenation, and a positive integer repetition count.  Coefficients of
the normalized affine map `a*n+b` are enclosed in dyadic intervals with a
fixed scale `S=2^p`.  The interval calculation uses integers throughout.

If two successive blocks have intervals `(a,b)` and `(c,d)`, their composed
map is

\[
(c,d)\circ(a,b)=(ca,cb+d).
\]

All quantities are nonnegative.  Multiplication of lower endpoints is
rounded down by integer division by `S`; multiplication of upper endpoints
is rounded up.  Addition is exact on the scaled integer endpoints.
Repetition is evaluated by binary powering, so its cost depends on the
bit length of the repetition count rather than the expanded word length.

For final bounds `a_l<=a<=a_u<1` and `b_l<=b<=b_u`, monotonicity gives

\[
\frac{b_l}{1-a_l}\le\xi_w\le\frac{b_u}{1-a_u}.
\]

If the ceiling of the lower endpoint exceeds the floor of the upper
endpoint, no integer fixed point exists.  The file stores the exact
integer affine endpoints, precision, rational fixed-point endpoints and
the two resulting adjacent integers.  No numerical floating-point
comparison is used for rejection.

We additionally enclose the minimum of every prefix multiplier.  For
successive blocks `P,Q`, this minimum is

\[
m_{PQ}=\min(m_P,a_Pm_Q),
\]

including the empty prefix.  The same integer interval operations provide
a rigorous lower bound.  Every state of a positive rational cycle is
`a_prefix*xi+b_prefix>=m*xi`.  This is how the records certify a lower
bound for **all cycle states**, rather than only the displayed fixed point.

## 5. Candidate families and exact outcomes

The balanced controls use upper convergents `k/s` to `log_2(3)`, starting
with `217976794617/137528045312`.  A Stern–Brocot concatenation procedure
constructs the lower Christoffel word with `s` ones and `k-s` zeroes.
The first control needs only 39 grammar nodes; the last needs 90.

For the first control, its rational fixed point satisfies

\[
110393341975658992675347
<\xi_w<
110393341975658992675348.
\]

The three nonbalanced words retain the entire suffix after the first ten
symbols but replace the prefix `0101101101` as follows.  Every replacement
has the same six ones and four zeroes, preserving both total counts.

| Name | Replacement prefix | Cyclic `00` pairs | Floor of rational fixed point | Certified cycle minimum exceeds |
|---|---|---:|---:|---:|
| `nonbalanced_prefix_1` | `0011011011` | 1 | 110393341977646416644616 | 27598335494411604161154 |
| `nonbalanced_prefix_2` | `0001101111` | 2 | 110393341982317320904191 | 13799167747789665113023 |
| `nonbalanced_prefix_3` | `0000111111` | 3 | 110393341987262984237858 | 6899583874203936514866 |

For each row the fixed point is strictly below the next integer.  The
original balanced word has zero cyclic `00` pairs.  Cyclic pair counts are
rotation-invariant, so these three are pairwise nonconjugate and none is
a rotation of the balanced control.  Their coprime length/odd-count pair
also prevents any of them from being a nontrivial word power.  The exact
interval calculation excludes each word directly; no conclusion about all
nonbalanced words is drawn.

The general balanced-cycle exclusion was found during the literature check:
Kevin Knight, *Collatz high cycles do not exist*, Discrete Mathematics
349(3), article 114812 (2026),
[publisher page](https://www.sciencedirect.com/science/article/pii/S0012365X25004200),
[DOI](https://doi.org/10.1016/j.disc.2025.114812).
Its publisher abstract and indexed sections identify the high-cycle words
with Christoffel words and exclude their nontrivial positive integer cycles.
We therefore treat the 18 balanced cases as controls, not new exclusions.
The three perturbations have a length-two imbalance (`00` and `11` both
occur), so they are not balanced words.

The conservative published cycle-size context is Christian Hercher,
*There are no Collatz-m-Cycles with m<=91*, Journal of Integer Sequences
26 (2023), article 23.3.5,
[author's arXiv record](https://arxiv.org/abs/2201.00406).
Its abstract states the sufficient verification threshold for the
`1.375*10^11` odd-state lower bound.

## 6. Finite critical-prefix candidates for trajectory testing

`critical_prefix_candidates.py` uses the exact rational parameters
`K=137528045312`, `L=217976794617` and the upper-mechanical rule

\[
w_j=\left\lceil\frac{(j+1)K}{L}\right\rceil-
\left\lceil\frac{jK}{L}\right\rceil.
\]

It generates prefixes of 1,000, 10,000 and 100,000 symbols.  For every
positive prefix it verifies with exact integer powers that `3^s>2^k`.
Consequently **every positive integer realizing the prefix stays strictly
above its initial value throughout those steps**.  This is a finite
no-first-descent certificate, stronger than merely selecting a long word.

For a prefix's affine coefficients, its least residue is

\[
r\equiv-B(3^s)^{-1}\pmod{2^k},\qquad0\le r<2^k.
\]

The record supplies `r` and `r+2^k`, all greater than `2^73`, as exact
hexadecimal integers, with exact affine endpoints.  The first 256 parities
are also replayed directly during generation.  Complete trajectory results
are intentionally left to the independent trajectory evaluator; the
prefix certificate makes no assertion after its endpoint.

## 7. Reproduction and evidence boundary

From the repository root:

```sh
python collatz_ordinal/counterexample_search/theory/compressed_cycles.py
python collatz_ordinal/counterexample_search/theory/compressed_cycles.py --replay collatz_ordinal/counterexample_search/theory/compressed_period_results.json
python collatz_ordinal/counterexample_search/theory/pump_exit_checks.py
python collatz_ordinal/counterexample_search/theory/critical_prefix_candidates.py
```

The period generator directly cross-checks 8,190 binary words through length
12 against exact expanded affine arithmetic, including actual integer-cycle
replays.  It cross-checks 1,156 short compressed Christoffel words, modular
evaluation, serialization, splitting, circular pair counts and all-prefix
slope bounds.  The exact recorded period replay passes all 21 cases.
The separate pump-exit check passes 67,320 cases.

These are exact integer executable checks and elementary mathematical
proofs.  They are not new Lean declarations.  They do not prove universal
termination, rule out all positive integer cycles, or certify a divergent
orbit.  Their useful output is an auditable method for rejecting enormous
compressed candidate periods and an exact way to delimit repeated-pattern
growth before proceeding with further actual arithmetic.
