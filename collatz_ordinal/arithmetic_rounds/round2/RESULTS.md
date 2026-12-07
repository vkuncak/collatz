# Round 2: approximation, compressed decisions, and fixed pumps

This round uses the classifications of Round 1 in three different ways.
It does not assume that the unmerged branch has been accepted into main.

## An actual application of a logarithmic-form theorem

The audited universal Rhin inequality, together with 126 exact small
exponent checks, proves `2^a-3^b > (3/2)^b` whenever `b>=2` and
`2^a>3^b`. This makes the cofactor criterion exact throughout `t<=L`:
an integral inverse word of length t and odd count q at
`3^k*2^L-1` starts below `2^L-1` exactly when `3^k*2^t<3^q`.
Positivity and every parity follow from the same hypotheses. This is a
proved use of rational approximation. It supplies no word or coverage
theorem. The original Rhin proof was inaccessible; the exact statement
was verified in Siefken's primary research application, Proposition 31.
See `approximation/RHIN_TRANSFER.md`.

## Complete decisions without expanding the starting integer

For each residual index r, the two-phase classification leaves at most r
even-length candidates. Ternary exponent lifting determines them using
small modular residues. The 36 checked values `r=1,...,32,48,64,96,128`
all have no smaller two-phase source at the second checkpoint. These are
complete decisions at the listed endpoints, over every allowed exponent;
they are not a universal-in-r exclusion. The calculation never expands
the starting integers. See `two_phase/NOTE.md`.

## Repeated blocks do not fix the fixed-prefix obstruction

For fixed words P,U,R, nonempty U, and fixed anchor k, the family
`P U^t R` can cover only finitely many residual indices. At k=1 this
extends to any bounded expression whose variable blocks each contain
an odd bit, with an effective recursive cutoff. In particular, allowing
all five odd runs of the known positive word to vary, while retaining
its even runs, gives no source for r>=5. Repeating the entire old word
gives no source for r>=3. These are uniform theorems with finite cutoff
certificates, not finite searches over repetition counts. Pure-even
variable blocks are outside the multi-pump theorem. See
`pumping/PUMPING.md`.

## Review and next dependency

The root reviewer checked all three proofs and the distinction between
the external universal inequality and the finite power-gap checks. The
pump theorem also received an independent mathematical review. Exact
controls include 4,990 replayed integral cofactor paths, 816 lifting
classes compared with direct enumeration (200 nonempty), and 61,740
direct single-pump inversions. All receipts pass. No new Lean proof is
claimed.

Round 3 follows the remaining ternary digit condition, tests variable
even-run parameterizations, and applies the approximation theorem to
the ordered offset at a first forward coefficient crossing. This avoids
interpreting a finite gap or a multiplier estimate as a coverage result.
