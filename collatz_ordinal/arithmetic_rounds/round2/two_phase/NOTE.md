# Complete compressed two-phase decision after Round 1

This component depends on the complete classification, exact slope criterion,
and surplus-depth theorem in `../../round1/variable_phases/NOTE.md`.
The variables and parameter range are exactly those defined there.

## 1. At most one candidate even exponent per deficit

Let \(h_0(r)\) be the smallest positive integer satisfying (9).
For each of the \(r\) possibilities \(1\le K\le r\), put

\[
c=L+1-K,\quad a_0=K+h_0(r),\quad
Z=2^c3^K-1.
\]

Any successful first even length must satisfy

\[
2^b Z\equiv-1\pmod{3^{a_0}},\qquad 1\le b\le L-2.       \tag{10}
\]

Two generates the units modulo \(3^{a_0}\), so (10) is a single
exponent class of period \(2\cdot3^{a_0-1}\). Since
\(h_0(r)\ge r+2\), this period exceeds \(L-2\). Thus there is
**at most one candidate \(b\) for each \(K\)**.

The class is lifted exactly, one ternary digit at a time. Neither
\(N\), \(W\), nor \(Z\) needs to be materialized: all required
residues use

\[
Z\bmod3^A=(3^K2^c-1)\bmod3^A,
\]

computed by modular exponentiation. If a bounded class has only one
exponent left, that exponent can be tested directly at precision
\(a_0\).

For a surviving \(b\), compute

\[
a_* =\min\bigl(v_3(2^bZ+1),L-1\bigr),
\qquad h_*=a_*-K.
\]

Increasing the first odd length decreases the source, so \(a_*\)
is the only length needed for the existence decision. The exact test
is (7) at \(h_*\). A passing pair supplies an actual two-phase
source; if all \(K\) fail, no smaller two-phase source exists at
\(W_r\). This is completeness for this endpoint and two-phase
language, not for longer inverse words or later checkpoints.

The same condition can be written as a 3-adic logarithm. As \(b\)
is even and \(K\ge1\),

\[
\frac b2\equiv
-\frac{\log_3(1-2^c3^K)}{\log_3 4}
\pmod{3^{a-1}}.                                \tag{11}
\]

Here \(\log_3\) denotes the 3-adic logarithm on \(1+3\mathbb Z_3\),
not a real logarithm to base three. The code uses finite exponent
lifting, so it does not rely on numerical evaluation of (11).
This gives the requested simultaneous approximation problem with
all size and integer guards retained.


## 2. Checks and limits

Run `python3 resonant_two_phase.py` in this directory to emit a JSON receipt.
The default tests a stated finite collection of residual parameters,
uses complete exponent classes rather than a bounded scan of b, and
compares r=1,...,8 with the earlier complete two-phase implementation.
It also runs the Round 1 exact algebra controls, including successful
resonant paths for general odd L outside the residual family.

A further result must exhibit a surviving exponent class whose exact valuation
passes the strict slope test, prove that none can pass uniformly in r,
or use more inverse phases. Finite exact gaps do not prove that all r fail.
No new infinite reduction family is asserted.

## 3. Recorded exact outcome

The checked parameters are r=1,...,32 and r=48,64,96,128: 36 complete
two-phase decisions and 864 possible K-classes. All are gaps. In fact no
bounded exponent class survives even the required-depth congruence (10),
so none reaches the final strict slope test. The first eight decisions
agree with the earlier complete implementation at the same W_r checkpoint.

The largest exponent is

```
L_128 = 23580369155477166343041745722825037331356423184551682218193923.
```

The corresponding input has L_128 binary digits. The computation stores
L_128 and small modular residues, not that input or its checkpoint.

Implementation controls compare 816 bounded exponent classes against plain
modular enumeration; 200 nonempty classes also receive independent exact
valuation checks. A general-L positive control has L=2449, K=1, a=11,
b=4, c=2449 and passes the source bound. This exercises successful lifting,
valuation continuation and contraction, even though the residual scan itself
has no successful cases. The full receipt also includes the Round 1 algebra
controls and states explicitly that no uniform absence theorem is claimed.
