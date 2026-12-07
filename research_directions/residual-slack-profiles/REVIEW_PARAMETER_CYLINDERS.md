# Independent review of parameter cylinders and seven formal witnesses

Reviewer: residual-slack-profiles component. Date: 7 December 2026.

## Scope and verdict

**Passed.** Reviewed the sibling proof note, exact driver, and all seven
stored witnesses in `collatz-residual-parameter-cylinders/`
`research_directions/residual-parameter-cylinders/`. No correction is
requested in the reviewed versions. No sibling file was edited.

The exact file hashes are recorded in `parameter_witness_review_receipt.json`.
The proof note hash at review was
`e0fb978a55e968a4ca55e1ce5eecef99cdcd62d8c600986141b1d86756ed408d`.

This review checks finite algebra, domains, statement scope, and the stored
controls. It does not assert an all-index residual descent result.

## Inverse domains and finite precision

The checkpoint formula is correct after writing `r=2u+epsilon`:
`3^{L+2}=27*9^{3^epsilon*9^u}`. The inverse of exponentiation by nine
has exactly the stated domain `1+8 Z_2`. The congruences
`-13/27=9 mod64` and `-29/27=9^3 mod64` ensure that the first inverse
exponent is `3^epsilon mod8`, so division by that odd unit places the
second argument in `1+8 Z_2`. Both nested inverses are legal for every
dyadic input checkpoint.

The precision calculation retains the two three-bit losses in the logarithms
and the six-bit gain supplied by multiplying the input by 64. It therefore
recovers exactly the input precision, consistent with the baseline isometry.
The finite logarithm routine and independent value-bit lift implement this
same calculation without real logarithms or floating arithmetic.

## Normalization and the first failed bit

The complete normalized word requires `s+1` source bits, including terminal
oddness. Multiplication by `2^b` changes the checkpoint modulus to
`2^{b+s+1}`. The parameter class in equation (2), and equivalences (3)–(4),
retain that normalization cost exactly.

When the complete filter fails, the first discrepancy occurs below this
full modulus. The isometry then gives
`e=b+v2(R-z)` exactly. For any odd candidate endpoint `Y`, the exact
representative term minus `2^s Y` is divisible by `2^{s+1}`; the other
summand has strictly lower valuation. Consequently
`e=b+s+v2(X-Y)` has no hidden cancellation exception. Equations (5)–(7)
are valid with the stated failed-filter and partial-precision domains.

The conditional height selector explicitly assumes smallness of the inverse
representative as well as of the prescribed parameter. Its conclusion is
not inferred from the small parameter alone. The note correctly distinguishes
a modular inverse checkpoint from an ordinary real residual checkpoint.

## Fixed-end interpolation

The lower and upper cumulative middle profiles in equation (8) are feasible
under the listed conditions, including the fixed suffix barriers and the
requirement that the middle length is positive. Decreasing coordinates in
increasing order preserves positivity: the predecessor is already at its
minimum and the following valuation only increases. The endpoint cumulative
sum and every suffix valuation remain fixed.

The exact step is `3^{n-1-i}2^{S_i-1-s}`. Its ratio to `Gamma_n` is
`2^{T0+S_i}/(6*3^{L+i+2})<1/6`, so the uniform strict interpolation
bound is correct. A singleton interval or a target equal to a path value
is handled by the zero-error case. At `s=U_n`, `Gamma_n<2` gives the
stated error below one third.

The fixed actual prefix implies its full cylinder modulo `2^{t+1}`. It
does not imply integrality of later checkpoints. The fixed suffix implies
the ternary endpoint residue, while the independently lifted odd suffix
is actual from its own reconstructed predecessor. The proof and examples
explicitly retain the missing equality between that predecessor and the
formal middle endpoint.

All formal original-target height guards are justified by the coefficient
barriers and nonnegative affine offsets. Calling these guards formal is
essential and is done consistently. Intermediate even divisions are also
safe because each chosen block decreases from its first odd update to its
terminal formal checkpoint, while both endpoint checkpoint bounds hold.

## Independent replay of all seven stored witnesses

The new read-only reviewer `review_parameter_witnesses.py` decodes the
stored run-length words and independently recomputes their cumulative sums,
numerators, complete source representatives, exact gaps, and modular
checkpoint images. It does not import or run the sibling verifier.

For every witness the replay checked:

- The prescribed residual source, objective, deficient total, actual
  initial word, and all formal original-target checkpoint guards.
- The least odd endpoint phase, carry range, suffix-selected residue,
  and uniqueness of the carry at the stated suffix depth.
- Every odd state in the backward suffix, including its lower-target guard.
- The demanded middle numerator and both sharp fixed-end extrema.
- The positive gap below both `1/3` and `Gamma_n/6`, with the exact
  millionth enclosure from the stored receipt.
- The full inverse representative by forward evaluation of the nested
  parameter map, and the exact equality between matched source bits and
  parameter bits after charging `b`.
- Failure of the complete source filter and actual first descent before
  the fixed objective.

All seven controls passed, including the depth-nine witness with the actual
16-valuation prefix, carry 71, 52 matched source bits, and 53 matched
parameter bits. The independent replay confirms the first odd descent at
216 for `r=4` and at 661 for `r=5`.

## Scope conclusion

The note proves that the listed relaxed intervals and congruences admit
close formal completions; it does not produce an actual deficient survivor.
Its recommendation to target discrete full-source or demanded-numerator
membership is supported by both the exact precision identity and the seven
fully specified controls. No broad impossibility claim about all source
arithmetic or all modular sieves is needed or made.
