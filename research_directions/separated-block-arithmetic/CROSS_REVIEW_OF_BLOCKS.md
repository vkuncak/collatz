# Independent review of the separated-block certificates

**PASS.** I reviewed the written proofs and independently recomputed the
two exact first exclusions before reading the production implementation.
I then replayed the production driver through its 31,741-check snapshot,
including the zero-carry location control, and independently checked the
final three suffix-scope assertions. No necessary correction remains.

## Reviewed snapshot

- `SEPARATED_BLOCK_ARITHMETIC.md`:
  `8e8804dc4187cabc6c784068d4a26b6f8c4062c70f980a9cc6b0fe93ec20f5b3`
- `verify_separated_blocks.py`:
  `0a3aaff0bde590fd56e5c1ec64d377619395603779625d73e9f0e387c3ca42ff`
- `r4_j71_short_certificates.json`:
  `dd98b460e9c3947c73d007faa654a429ff43eb391a15e24125fedd41d7908376`
- `separated_blocks_receipt.json`:
  `23eecfc45f1a657da5d8fcad391920257f81b307115f88471f7620227375d075`

Independent full replay output is in this review directory's
`block_replay/`. At the 31,741-check snapshot its certificate and receipt
were byte-for-byte identical to the production outputs. The final
production snapshot has **31,744 exact checks**: its three added checks
clarify fixed versus unfixed suffix scope for J0. I independently
recomputed those bounds by direct sums; the final scope review and hashes
are recorded in `J0_SCOPE_REVIEW.json`. The certificate remains unchanged.
The earlier 31,562-check run preceded seven zero-carry location checks;
the 31,569-check run preceded 170 canonical survival checks, one
all-switches guard-envelope check, and the exact displayed width bound.
Those earlier runs are not the final recorded run. I inspected and
replayed the additions; they strengthen verification of the same claims.

## 1. Sharp extrema and first exclusions

I replayed the actual prefix directly from
`z=(3^165+13)/128`, computed each `U_i` by the integer bit length of
`3^(165+i)`, and computed the full numerator independently as

    sum_(i=0)^345 3^(345-i) 2^S_i.

For a fixed suffix, the free upper coordinates are correctly
`min(U_i,sigma-m+i)`. Every term of the numerator is increasing in its
own cumulative coordinate. The reported extremal words have positive
valuations, the required ends and total, and every original barrier.
Thus the coordinate maximum is attained and bounds every possible
middle in the defined class, regardless of whether it is actual.

The independent computation gives:

- Nine-step fixed suffix: first exclusion at p=19, `S_19=55`, with
  `0.175428320893 < Y-M_19 < 0.175428320894`.
- No fixed suffix: first exclusion at p=32, `S_32=82`, with
  `0.280532995893 < Y-M_32 < 0.280532995894`.

The preceding p=18 and p=31 intervals contain Y between their sharp
minimum and maximum. This is interval nonexclusion, not a claim that an
actual or even discrete formal word attains Y. Nested prefix classes
justify calling these the first exclusions by the stated interval test.

The first certificate excludes every guarded middle for the specified
endpoint AND its fixed nine-step suffix. The second excludes the endpoint
for every suffix at the same fixed length 346 and total 639. Neither
excludes every carry or every terminal total. The normalized source
precision counts 56 and 83 correctly include the terminal oddness bit;
56 is four bits beyond the original 52-bit prefix condition.

The exact loss formula has the correct inclusive upper index q: fixing
`S_q` changes the q-th numerator summand because the full horizon is
strictly longer than q. The fixed center term cancels when comparing
equal lengths and totals, so the signed-defect comparison really is the
same nonnegative upper-headroom loss, not an independent estimate.

## 2. Modular saturation and its limits

The swap `(1,2)->(2,1)` changes the local numerator from 5 to 7.
Embedding it after pair j therefore gives exactly

    delta_j=2^(t+3j+1)3^(n-p-2j-2).

The increments are additive because each pair has the same length and
total. For a modulus coprime to 6 they are units. A proper nonempty subset
of a finite cyclic group cannot be invariant under translation by a
unit, so the subset-sum set gains at least one residue at each stage
until full. This proves the M-1 threshold without a distribution premise.

The real diameter is correctly

    2 Lambda (1-(8/9)^q),  Lambda=3^(n-p)/2^(s-t).

For the concrete family, the 160 pair slots precede the valuation-89
buffer. That order is essential to the guards and is correctly retained.
The maximum first coordinate within each pair is guarded, and its end
coordinate is unchanged by switching. The fixed actual prefix, fixed
suffix, total and all coefficient barriers therefore hold for all
`2^160` choices, not only the modular witness choices that were replayed.

The finite DP and backtracking verify every residue for all tested
coprime moduli through 161, plus 385, 5005 and 85085. The last reaches
full coverage after 26 pair slots. Larger-modulus coverage is explicitly
a finite result; the written general theorem only asserts q>=M-1.

The family's interval lies about 141.2985572622 BELOW Y, and its diameter
is below `5.565e-20`. These facts are compatible. The added location
control identifies the original zero-carry endpoint `Y_0=Y-142` and puts
the family about 0.7014427378 above it. But Y_0 is already below the sharp
prefix-16 lower interval **with the fixed J71 suffix**, and fails that
suffix congruence. The unrestricted-suffix prefix-16 interval DOES retain
Y_0: its lower endpoint minus Y_0 lies between
`-0.108304958127583` and `-0.108304958127582`, and its upper endpoint is
above Y_0. Hence this is not saturation near an endpoint retained by the
full fixed-suffix class. The note correctly avoids claiming that fixed
congruences cannot help within a particular requested carry cell.

All these words retain the original 52-bit source cylinder, not the full
640-bit condition. The reported nonactualness check confirms the missing
condition rather than promoting the formal family to actual trajectories.

## 3. Order and shadow controls

The commutator identity

    C_AB-C_BA=d_B C_A-d_A C_B=d_A d_B(c_A-c_B)

has the correct sign and scale. Both d_A and d_B are odd. Finite parity
isometry therefore identifies its dyadic valuation with the first
different shortcut bit whenever the concatenated words differ. A common
prefix contributes its power of two; a fixed suffix contributes a power
of three. Equal affine maps give the commuting-word case already
established in the preceding report.

The actual `(1,2)^k` shadow controls are kept separate from the modular
formal family. They verify finite survival and the following valuation 3,
without asserting source-independent bounds or termination of the whole
family.

## Scope of this review

This is an independent ordinary proof/code review with exact finite
replay. It is not proof-assistant certification, external peer review,
or a proof of the uniform residual objective. No source files in the
reviewed component were changed.
