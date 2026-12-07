# Independent review: orbit sparsity and integer-code gap

Reviewer: conditional-offsets agent. Date: 2026-12-07.

Reviewed in full:

- `UNIFORM_ORBIT_SPARSITY.md`
- `INTEGER_CODE_GAP_RECONSTRUCTION.md`

## Verdict

Both notes pass. No mathematical correction is required.

The orbit argument concerns one distinct forward orbit set (or a subset), not a union of unrelated orbits. The bound of `k+1` on each `C^k` fiber holds in both the nonperiodic and eventually periodic cases. The parity-word affine bound, common endpoint interval for each fixed odd count, and large-deviation split are correct. The exact integer comparisons `3^24 < 2^39` and `3125^8 < 2^39*108^8` were checked. They give the claimed power strictly below one, and the geometric-series estimate absorbs the factor `k+1` with the displayed constant.

Dyadic shells give the uniform reciprocal tail with exponent `1/40`. When it is used on an ordered segment, the odd inputs must be distinct; repeated visits are not discarded inside the product. For a short segment of length `O(log N)`, the direct `m/(3N)` estimate remains stronger than the power tail, as the note states.

The integer-code note correctly fixes the outermost-first convention. Its 3-adic integer hypothesis gives ordinary positive odd inverse states, exact Syracuse predecessor relations, and the finite correction-product identity. If the root is nonperiodic, inverse states are distinct. Every finite inverse prefix belongs to one forward orbit, which is sufficient for the uniform reciprocal estimate; a single forward orbit containing the entire infinite inverse path is not needed.

At a periodic root, a backward code confined to the cycle has real limit equal to the root. If the code exits the cycle, it can neither return nor repeat afterwards: either event would place the exit state on a cycle whose forward image is the original root. The finite pre-exit product and the uniform post-exit bound give a strictly positive real gap. The example at source `5`, with chronological valuations `(4,2,2,...)`, has outer-code value `1/4` in both the real and 3-adic completions, exactly as stated.

Optional expository addition only: the final observation that no uniform gap holds over all codes at a periodic root can mention why indefinite off-cycle continuation exists. For every positive odd unit modulo 3, infinitely many exponents produce positive odd unit predecessors `(2^e x-1)/3`; choose the required parity and avoid the one residue class modulo 6 that makes the numerator divisible by 9. Only one predecessor lies on the fixed cycle. This supplies a continuation after arbitrarily many backward circuits.

The positive-root integer-code theorem does not identify a chronological forward code with a fixed-root outer code, and it does not establish forward coefficient drift. That limitation is retained correctly.
