# Independent review of the long-ascent transfer calculation

Date: 8 December 2026. Reviewer role: charge_potential / expanding
direction. Status: **accepted with stated hypotheses**.

## Sources and review scope

I read `ascent/LONG_ASCENT_TRANSFER.md`, its complete exact checker,
its report fragment and its canonical receipt. I also independently
retrieved the primary HTML for Manuel Inselmann's
[arXiv:2402.03276v3](https://arxiv.org/html/2402.03276v3#S2), dated
13 August 2024, and read Definition 2.6 and the statement of Lemma
2.13. The definition uses an ambient exceptional count of order
`X^(1-D)`. The lemma treats all translates `3^k M+i` in its stated
range simultaneously; its parameter restriction and resulting exponent
match the author's transcription. This is a check of those hypotheses
and that statement, not an audit of the complete preprint or its proof.

The canonical primary receipt has 626 controls. I did **not** rerun its
million-input calibration. The separate independent suite uses small
exact samples, a parity-cylinder construction, rational exponent checks
and analytic boundary controls; its count is reported separately.

## Accepted mathematical claims

The sample endpoints are exact: for `N=2^(b-h)`, the integers
`n=2^h a-1` in `[2^b,2^(b+1))` have `N+1<=a<=2N`, including
the cases `h=0` and `h=b`. This supplies exactly `N` starts, not an
approximately sized interval. Their initial `h` bits are one.

Parity coding through time `b` makes the conditional binomial law
exact. The additive affine remainder has the stated recurrence and is
nonnegative and less than one. Below the fixed strict threshold
`alpha=2/kappa-1`, an upper binomial tail and the factor-two affine
bound prove descent at time `b` for all but an exponentially small
relative fraction. Above that threshold, every possible descent time
after the forced run requires a lower tail with a uniform linear gap.
The union over at most `b` times preserves exponential decay. This
does not assert the same parity law beyond the free-digit window, nor
does it make a statement at the threshold itself.

For the secondary proposal `h=floor(b/3)`, I independently derive

\[
\log_2 m=\frac{2+\kappa}{3}b+O(1),\qquad
q=\frac53b+O(1),
\]
\[
\log_2(T^q(m)/n)
\le\left(\frac{7\kappa-12}{6}
+\epsilon\frac{2+\kappa}{3}\right)b+O(1).
\]

Thus the error threshold in the note is correct, including its strict
inequality. Bounding ambient exceptions at the largest translated
value and dividing by the exact sample size gives
`gamma=[D(2+kappa)-kappa]/3`. Its positive range is exactly the
displayed condition for this particular counting bound to decay.
It is not a necessary condition for every possible relative theorem.

For the literal simultaneous-translate lemma, the choice
`M=a-1` gives the correct nonnegative translate `i=3^h-1` and
`log_3 M=(2/(3kappa))b+O(1)`. Choosing `eta>kappa/2` is safe;
combining it with the strict upper restriction from the cited lemma
gives `D>2kappa/(2+kappa)`. In fact `eta=kappa/2` already covers
these exact floors because `3h<=b`; this harmless boundary refinement
does not change the strict condition on `D`.

The new uniform-growth obstruction is valid. For every fixed
`theta>2epsilon/kappa`, the `2^(B-ceil(theta B))` starts with that
many forced odd bits violate the proposed uniform upper approximation
for all sufficiently large `B`. Their size comparison uses the single
constant `C_0` for the entire good set and times within
`floor(log_2 m)`. Comparing their count with the ambient exceptional
bound gives `D<=theta`, and then `D<=2epsilon/kappa`.

The final strict gap is also correct. At every error allowed for the
deadline, `2epsilon/kappa` is below `kappa/(2+kappa)`, since
`kappa^2+7kappa-12>0`; already `kappa>3/2` suffices. Consequently
this uniform-in-time growth set cannot possess the exponent needed by
the specified ambient-count transfer. A longer uniform approximation
window includes the shorter window used for the obstruction.

The note correctly leaves open a tailored progression estimate, an
estimate only at the relevant deadline, and other methods using the
prescribed run. It does not assert that the desired relative descent
limit is false, or that all methods in the cited paper fail.

## Controls and limitations

The independent checker reconstructs parity residues from affine words,
checks exact small sample endpoints and initial ascents, tests the
additive remainder identity, and checks all exponent identities using
rational parameters and exact integer witnesses. It includes a small
example where first descent occurs before a later return above the
start, so final-height testing cannot replace the stated first-descent
event. No large calibration counts are independently replayed here.

No mathematical correction was needed. The bounds, their quantifiers
and the report fragment are accepted. The 626 primary controls remain
separate from the focused review count in `ascent_controls.json`.
No Lean replay, external peer review or universal Collatz proof is
claimed.
