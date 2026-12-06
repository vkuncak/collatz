# Independent mathematical audit of the new uniform pattern certificates

Date: 6 December 2026.

## Finding and scope

The universal quantifiers in the repeated-motif and fixed-defect arguments
are justified. I found no mathematical scope error in the checked source
and certificate summaries. The conclusions are **first descent for every
positive nonterminal member of each certified family**. Consequently those
families cannot contain a least counterexample. The arguments do not by
themselves prove convergence of every member, because the smaller endpoint
need not belong to an already proved convergence class.

This review inspected `../pattern_search/uniform_motifs.py`,
`fixed_defects.py`, `search_patterns.py`, `verify_patterns.py`, both
compressed certificate inventories and their summaries. The component's
final prose report had not yet been written at the time of this review.
The parent investigator separately performs arithmetic replay; this audit
concentrates on proof logic, complete parameter ranges, and interpretation.
No files in the pattern-search component were modified.

## Why one finite prefix covers infinitely many motifs

Write

\[
 N_r=a\frac{2^{wr}-1}{2^w-1},\qquad D=2^w-1.
\]

For every `wr>=k`, the identity

\[
 DN_r+a=a2^{wr}
\]

shows that `N_r=-a/D (mod 2^k)`, with the division interpreted using the
inverse of the odd integer `D`. A shortcut parity prefix of length `k`
depends only on the input modulo `2^k`. This remains an exact modular
statement even though the stable center is a negative rational number.

For its recorded prefix, the affine map is

\[
 F(n)=\frac{3^s n+b}{2^k},\qquad b\ge0.
\]

When `3^s<2^k`, the strict-descent condition is exactly

\[
 n\ge\max\left(2,\left\lfloor\frac{b}{2^k-3^s}\right\rfloor+1\right).
\]

The selected threshold `r0` satisfies both `wr0>=k` and this lower cutoff.
Since `a>0`, `N_r` is strictly increasing in `r`, so every `r>=r0` satisfies
the same parity guard and cutoff. Each stored finite exception list is
exactly `r=1,...,r0-1`; there is no unexamined gap between the finite and
infinite portions.

### Leading zeros and omitted motifs

Leading zeros in a width-`w` motif cause no problem. They are significant
between repetitions; the integer formula retains exactly those positions.
The inventory includes 32,767 odd motif/width pairs whose highest width bit
is zero. It does not silently replace their supplied width by bit length.

The 65,519 certificates cover exactly all pairs
`1<=w<=16`, odd `1<=a<2^w-1`. These are indexed families and need not be
disjoint: different widths or repeated submotifs can describe overlapping
sets. Every nonzero even motif gives an even positive integer and therefore
immediate first descent in one step; it needs no stored odd-motif
certificate. The zero motif gives zero, outside the positive-input problem.
The all-ones motifs are deliberately excluded; they are Mersenne families.

There are 15 stored terminal-one exceptions, one for `a=1,r=1` at each
width `2,...,16`. The code handles them separately and does not attempt the
impossible strict descent of one.

## Fixed defects and the exponent threshold

For `N_L=2^L-c`, a positive integer occurs precisely when
`L>=c.bit_length()` for positive integer `c`. Thus the starting exponent
in the finite exception loop is exact, including `c=1`; no smaller positive
member is omitted. A member equal to one is handled separately.

For all `L>=k`, `N_L=-c (mod 2^k)`. The selected `L0` is at least both `k`
and `c.bit_length()`, and is increased until the exact affine cutoff holds.
Monotonicity of `2^L-c` then covers every `L>=L0`. The shorter-exponent
records exactly fill the interval from `c.bit_length()` through `L0-1`.

The inventory covers all 32,768 positive odd defects through 65,535.
Exactly 32,765 receive a uniform prefix. The other three are `c=1,5,17`.
As with motifs, positive even defects give even positive inputs and have a
trivial one-step descent.

## What the negative-cycle obstruction proves

The three residual centers are the negative shortcut cycles rooted at
`-1`, `-5`, and `-17`. Every recorded initial prefix has multiplier greater
than one, and each complete cycle has multiplier greater than one.

In general, suppose a center has a finite preperiod followed by a cycle
with multiplier `g>1`. Every prefix ending at a given position in a later
cycle has the corresponding first-cycle multiplier multiplied by a power
of `g`. Therefore checking all prefixes through the first cycle, together
with `g>1`, proves that no later prefix can have contracting slope. This
justifies the classification even beyond the present records, whose
preperiods are all zero.

For a positive lift, a prefix with multiplier at least one and offset
`b>=0` cannot descend. Consequently no single finite prefix common to all
sufficiently large exponents can certify these residual families. The same
observation rules out a finite catalog of such fixed prefixes, by taking
its largest length. It does **not** rule out a prefix whose length depends
on `L`, more elaborate symbolic arguments, or convergence of every positive
member. A negative cycle is not a positive Collatz counterexample.

## Inventory and finite-exception checks performed

I independently decompressed the two certificate files and verified their
SHA-256 values against the summaries. I checked exact coverage of all
motif/width pairs and all odd defects in scope, uniqueness of the inventory
keys, contiguity and completeness of every shorter-parameter list, and the
presence of a positive integer first-descent time in every nonterminal
finite exception record. The resulting finite check counts agree with the
summaries:

| Component | Infinite-family certificates | Nonterminal finite exception checks | Structural residuals |
|---|---:|---:|---:|
| Repeated odd motifs, width at most 16 | 65,519 | 7,596 | All-ones motifs excluded |
| Odd fixed defects through 65,535 | 32,765 | 35,384 | `c=1,5,17` |

The finite counts are parameterized checks, not necessarily distinct
integers. The independent replay program uses the elementary shortcut
recurrence, verifies every listed finite exception, checks each infinite
certificate on its least covered representative, and verifies the stable
residue prerequisites. Its saved `verification.json` records matching
counts. This audit did not rerun that full arithmetic replay, because it is
being independently replayed by the parent investigator.

The strongest justified concise statement is: **every positive
nonterminal repetition of every non-all-ones binary motif of width at most
16 has first descent; likewise every positive nonterminal `2^L-c` with
`1<=c<=65535`, except the three odd defects `1,5,17`, has first descent.**
The statement includes the trivial even cases. It establishes neither
universal Collatz convergence nor a new contiguous verification bound.
