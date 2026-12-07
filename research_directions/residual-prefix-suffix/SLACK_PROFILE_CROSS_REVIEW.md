# Independent review of sparse slack and the formal spike family

**Status: passed. No correction requested.**

Reviewed source, read only:

`/workspace/scratch/bfca78c554f6/collatz-residual-slack-profiles/research_directions/residual-slack-profiles/SLACK_OCCUPATION_AND_CARRY.md`.

Scope: Section 4's sparse-slack theorem and Sections 5–7's formal family,
factor-complexity construction, and modular saturation. The reviewed version
includes the requirement `p+k+1<=n` and starts the cycle contradiction at
the cycle's minimum state. This is an independent proof review; the root
is separately running the production driver.

## 1. Sparse-slack theorem

If there are at most `Q` interior positive-slack checkpoints, the first
zero occurs at a checkpoint `p<=Q+1`. The stated length hypothesis ensures
this checkpoint exists before the end. At zero slack, `Gamma_p<2`, and the
retained residual affine formula plus the established offset cap gives
`y_p<3N` throughout `L>=163`, `p<=3L-2`.

After that checkpoint, slack starts at zero, can rise by at most one, and
is positive at only `Q` checkpoints, so its maximum is at most `Q`.
Every relative multiplier is therefore strictly between
`2^(-Q-1)` and `2^(Q+1)`. The relative affine offset for `j` valuations
is less than `2^(Q+1) j/3`, by expressing each offset summand as one third
of a suffix multiplier.

The mechanical word has at most `m+1` length-`m` factors. A positive-slack
checkpoint affects only its two neighboring valuations; at most `m+1`
factor starts meet either affected valuation. Thus at most
`(Q+1)(m+1)` distinct factors occur in the remaining word. The displayed
horizon leaves that many plus `m` valuations after `p`, giving one more
factor occurrence than the number of types. The two equal factors imply
agreement through the later start plus `m`, including when they overlap.

The periodic seed's numerator and denominator are correct. Writing relative
prefix multipliers as `alpha_i` and offsets as `F_i`, their normalized
forms can also be checked directly as

`D_*/2^sigma_j = alpha_i-alpha_j`,

`Z_*/2^sigma_j = F_j-F_i`.

These identities imply bounds at least as strong as the stated, deliberately
looser `K^2` bounds. The denominator is odd and nonzero. Agreement of the
odd valuation code includes the terminal odd bit and gives divisibility
by `2^(sigma_(j+m)+1)`. Combining this with the bounded multiplier yields
exactly the strict contradiction

`3^m < 2^(L+3Q+4)`

against the theorem's opposite weak inequality.

If the integer difference is zero, the actual seed equals the eventually
periodic seed, so the actual orbit repeats across the identified period.
The positive cycle lies in the guarded prefix. Starting at its minimum
state is the correct final step: its positive offset forces a contracting
full-cycle multiplier, and the first coefficient crossing within the cycle
would descend below that minimum because the existing threshold is below
`N`. This contradicts minimality. Using an arbitrary cycle point in that
last sentence would not suffice; the reviewed version correctly uses the
minimum.

The specialization `Q=1`, `m=ceil((L+7)/kappa)` has the claimed horizon
for all `L>=163`. The strict carry cap and its ceiling-minus-one rounding
are correct. The note also correctly states that an observed prefix already
having two positive slacks subsumes this count premise.

## 2. Source-conditioned spike construction

The condition `h+ceil(log2 n)<=U_0` forces every retained prefix slack to
be at least the chosen strip depth. Its first new cumulative division total
is at least `h`, so it retains the censored source cylinder modulo `2^h`.
It does not claim the next valuation is exact.

The new condition `p+k+1<=n` separates the retained prefix, first censored
transition, and fixed suffix. A three-transition block lies after checkpoint
`p+1` and before the suffix. Since two consecutive mechanical increments
cannot both equal one, a spike can be placed at a position with increment
two in the first two transitions. Its incoming valuation becomes one; its
following valuation increases by one. Both remain positive, and the slack
returns to its base value at the block boundary. This proves independence
of the choices and shows that the fixed suffix is not modified.

Every interior slack remains at least `d`, so the occupation identity gives
the stated strict offset bound below `4/3`. If such a word were actual its
carry would be zero, but the offset bound alone does not match the phase
`delta`. The note states this qualification explicitly.

The normalization assertion on the infinite subfamily is also correct:
`r=2 mod4` gives `L+2=21 mod32`, hence `3^(L+2)+13=64 mod128` and `b=0`.
At the fixed growing objective this permits a linear source precision and
a linear number of spike blocks.

## 3. Complexity and fixed-modulus saturation

The de Bruijn decisions yield distinct sampled slack factors because each
bit is recovered from the presence of a spike in its three positions.
Given a mechanical factor, a valuation factor, and the fixed starting
slack, the recurrence reconstructs the whole slack factor. Dividing the
number of distinct slack factors by the at-most `3t+1` mechanical types
therefore gives the claimed valuation-factor lower bound.

Equal slack at the two ends of each sampled word makes its division total
one of `floor(3t kappa)` or `ceil(3t kappa)`. A parity readout of the common
length `ceil(3t kappa)+1` includes all valuations and their terminal odd
marker. The extra reserved block covers the possible one-bit extension;
distinct valuation words cannot collapse to the same parity factor. The
scope is a failure of a uniform low-complexity inference for the formal
family, not an inference about the actual residual word.

Each toggle changes exactly one cumulative-sum contribution, by the stated
integer `g_i`. Its selected location and the source-depth inequality give
`2^h | g_i` and `3^k | g_i`. It is a unit modulo every integer coprime to
six. A proper nonempty subset of a cyclic group cannot be invariant under
translation by a unit, so adjoining each independent toggle grows the
attainable residue set by at least one until it is full. Thus `M-1` toggles
suffice; the cases of a common fixed modulus and a least common multiple are
valid with the stated count requirement.

The note's limitations are appropriate: this saturation concerns additive
numerator/endpoint congruences in a formal family, not arbitrary intermediate
state conditions, growing moduli beyond the toggle supply, or the exact
source/carry lattice. No source-exact surviving counterexample is claimed.

No sibling or production file was edited during this review.
