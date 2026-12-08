# Independent review of moving source precision and long windows

Date: 8 December 2026. Reviewer: source-arithmetic subagent, separate from
the occupation component's author.

## Verdict and reviewed scope

The complete `SOURCE_PRECISION_AND_LONG_WINDOWS.md` and its corresponding
LaTeX subsections were read. The inverse-parameter precision, finite
source cylinders, two divisibility directions, and tagged long-window
injectivity are correct under their stated hypotheses. No correction is
requested. The distinction between guards through the selected cut and
the unrestricted actual continuation used for future words is explicit
and mathematically sufficient.

The relevant source-evaluation, inverse-lifting, complete-cylinder,
divisibility, base-source, and window-length parts of the occupation
driver were also inspected. This review does not claim review of every
carry/ramp assertion in that driver or a fresh suite execution.

## Mathematical checks

1. **The two isometry valuations have the correct shifts.** The inner
   exponent difference has valuation `3+v2(r_j-r_k)`. The outer
   power difference adds two; division by 128 subtracts seven.
   Since `v2(r_j-r_k)=54+v2(j-k)`, the final shift is exactly 52.
   The induced map on each finite dyadic ring is well-defined and
   bijective. A complete word extending `P` agrees with its source ball
   modulo `2^52`, so total `S` leaves exactly `S-51` parameter bits.

2. **Terminal oddness is retained.** The complete source modulus is
   `2^(S+1)`, not `2^S`, and the residue numerator is `2^S-B(W)`.
   This matches the inherited complete-word criterion. Every fixed
   finite word has arbitrarily large nonnegative parameter
   representatives; taking them large also preserves the original
   target at those finitely many fixed indices. No moving-horizon
   frequency claim follows or is asserted.

3. **The shallow precision floor is correct.** From
   `S_i>L/2+35/2` and odd `L`, integral rounding yields
   `S_i-51>=(L-65)/2`. The comparison `2^49>163`, propagated in
   steps of two, gives `2^((L-65)/2)>L` for the full relevant range.
   Since `j<=r<L`, the least residue of the actual parameter is indeed
   the ordinary integer `j`. This is a necessary source condition,
   not a proof that heavy occupation forces a nonzero high inverse bit.

4. **The extra dyadic bit in future divisibility is genuine.** On
   subtracting equal-word affine identities, both terminal states are
   odd. Therefore their difference is even, giving
   `2^(w+1)|(y-y_tilde)`. In the past direction, the divisor is
   `3^k` in the terminal-state difference. These statements use
   different endpoints, as required by the two assignments.

5. **All tagged windows fit the retained horizon.** A past assignment
   begins after the certified prefix. The bound
   `k_-<(2L+11)/3` puts every future ending index below
   `(5L+65)/3<=17L/8-1<=n`; the sufficient integer condition
   `11L>=544` holds for `L>=163`. Actual distinctness is required
   only for the selected states through the guarded cut. Endpoint
   oddness for the future words does not require later guards or a
   specified actual future critical total.

6. **The size comparison proves injectivity, not a short-word result.**
   Selected-state differences have absolute value below `16N`.
   The past modulus is at least that size, and the future modulus is
   at least `2^(L+4)>16N`. Thus the nonzero differences cannot be
   divisible by them. The tags are counted separately, giving exactly
   one dictionary member per selected state. The note correctly
   declines to infer a growing short return alphabet or an upper
   bound on the selected long-word dictionary.

## Driver checks

`source_mod(j,bits)` uses the exact order of 3 modulo `2^(bits+7)`.
It reduces the inner power modulo `2^(bits+4)`, doubles it, adds three,
and reduces the outer exponent modulo `2^(bits+5)`. This is precisely
the needed exponent modulus; division of the reduced numerator by 128
then returns `z_j mod 2^bits` without constructing the huge source.

The inverse routine exposes one parameter bit at a time. At bit `b`
it tests source precision `53+b`, and its final comparison uses
`S+1`, matching the isometry shift and terminal-odd modulus. The
permutation checks and pairwise valuations are performed below a
modulus large enough to preserve every compared valuation. Positive
word-cylinder replays check exact intermediate valuations, not merely
an integral terminal affine expression.

The long-window controls use exact integer powers and bit lengths.
The actual base replay distinguishes the first failed barrier from the
subsequent actual continuation and labels its selected pre-failure
window evidence correctly. It asserts no full guarded base survivor.
No imported theorem or nonbase full trajectory is numerically verified.

## Stable bindings

Paths are relative to this component's `occupation/` directory.

| File | SHA-256 |
|---|---|
| `SOURCE_PRECISION_AND_LONG_WINDOWS.md` | `47c1dcefa6275e8bd708de46a1fc7511ff2f2c53a8fbbe98b5bb8d4376e25284` |
| `verify_occupation.py` | `c3454f6086fc060e7ac18ad8f3e86fb93ae706b4b5fc968cd542c2bf15b4642e` |
| `report_fragment.tex` | `f99a607b3caf1287be5b67be377b448822acbbea8ecca62b1726c4168fe9c455` |

The fragment binding includes the subsequent layout-only change that
places the four cofactor identities on two aligned display lines. Those
identities and the unchanged precision/window subsections were inspected
again before refreshing this binding.

The occupation receipt is deliberately not bound here while its shared
cover dependency is being finalized. The aggregate validation records
that receipt separately. This is an internal proof/code review, not
external peer review or formal verification.
