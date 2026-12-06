# Independent review: sharpened families and generalized terminal ladders

## Scope and conclusion

This review concerns the mathematical guards, finite parsing bounds,
fixed-hierarchy tier claim, and finite parameter minima in the new
`sharpened_families`, `sharpened_dependencies`, `terminal_ladders`, and
`terminal_ladder_arithmetic` modules. The reviewed code and reports
required no concrete mathematical correction. This file is independent
of the Lean build receipt; executable behavior is not claimed to be
extracted from the formal modules.

## Cycle 6: lowering the terminal threshold to three

The frozen bank has 58 proper suffix words, 36 starting odd. Every odd
bank word ends in `00`; no bank word contains `10101010`; its maximum
initial alternating prefix is six. A family word has no `00` and does
contain `10101010`. These facts exclude prefix comparability in both
directions, including cases where a bank word is longer than the new
family word.

The remaining frozen-source exclusions continue to hold for `h>=3`.
In particular, the final phase followed by a single `10` source has
multiplier `3^(h+1)/2^(h+3)>1` and positive offset. The exceptional
pumped-seed comparison at `h=5` is resolved by the concrete differing
prefixes `1111101011` and `1111101010`.

The input-derived parsing budget remains sound. The conservative family
budget gives `n+5>2*9^h`, `t<2h`, and preliminary length `A+t<6h`.
These imply that `2*bit_length(n+5)` bounds the preliminary phase list.
No unproved Collatz hitting time enters this bound.

The minimum enumeration safely prunes a failed multiplier budget because
every appended phase increases the multiplier; increasing the run
length increases it by an additional factor `3/2`. Independent counting
of ordered compositions gives 2, 3, 8, 18, and 32 eligible parameter
lists with at least three preliminary phases at `h=3,4,5,6,7`, totaling
63. The lower bound `n+5>2*9^h` excludes all `h>=8` from improving the
reported minimum 23,379,963. This is the least newly covered input of
that grammar outside frozen `S_3`.

Independent semantic probes also checked 146 representatives/lifts from
73 admissible parameter cases: the exact certificates, incompatible
bank prefixes, failures at tier `t`, successes at tier `t+1`, and returned
prefixes all agreed with the theorem.

## Cycle 7: arbitrary terminal ladders and exact cutoffs

For a terminal entry `u>1`, the maximal available number of `10` pairs is
`qmax=floor(v2(u-1)/2)`. Every guarded endpoint is
`1+(3/4)^q*(u-1)` and strictly decreases with `q`. Therefore some admitted
`q>=4` closes the original target exactly when the maximal tail does.
Once a positive tail is available, the next odd run has length one, so
the parser cannot skip that delimiter as another preliminary run of
length at least two.

The complete pre-tail segment must include the final `h+1` phase in its
budget. The code does so. If `ell` is that length and `Lambda` the
product of all expanding-phase multipliers, an actual original-target
descent implies

\[
(9/8)^\ell\le\Lambda^3<(4/3)^{3q}.
\]

The exact integer comparison `3^12>2^19` gives both
`(4/3)^6<(9/8)^15` and, from `3^q<n<2^B`, `19q<12B`. Hence

\[
2\ell<15q,\quad \ell<5B,\quad
2k=2\ell+4q<19q<12B,\quad k<6B.
\]

The parser's tightened budget `5*bit_length(n)` is therefore complete
for the displayed grammar and independently finite on every input.
The phase-count estimate includes the final phase and yields
`t+1<2B`. These are grammar bounds, not universal Collatz bounds.

The cutoff `max(2, b//(2^k-3^s)+1)` is exactly the strict descent boundary
for a contracting affine word. Checking membership of the recognized
input is necessary and is present. A valid class can have its least
eligible representative above its modulus. The maximal-tail choice may
produce a longer word on a lifted input; this does not invalidate any
fixed-word cutoff class.

The frozen minimum-tier argument retains the original target. Every
preliminary checkpoint increases; therefore a full endpoint below the
initial input is also below each suffix's initial checkpoint. This
supplies the hereditary suffix certificates previously obtained from
the sufficient multiplier budget. Bank and pumped-seed exclusions use
only the grammar, `h>=3`, and the `q>=4` alternating separator. They do
not require `q=2h`.

The three inputs 455, 1,136,635, and 6,602,747 were independently replayed
bit by bit, with all states above one, exact endpoints below their
original inputs, failure of the older raw recognizer, and exact frozen
tiers 1, 4, and 5 respectively. The second input has maximal tail length
five, although it also belongs to a family displayed with four pairs.

The reset obstruction needs the new original-target estimate; the old
failure of `q=2h` is insufficient after generalization. The new report
does provide the stronger maximal-tail endpoint inequality. Its
comparison `(6561/1024)^j>4` is valid for every `j>=1`.

## Independent minimum enumeration

At fixed `q`, the integer bound is
`ell <= floor((15*q-1)/2)`. The generator ranges cover exactly the
allowed lengths. Its slope pruning is hereditary under deleting a
phase and monotone in either `a` or `h`.

An independent binomial-composition count, separate from the generator's
depth-first traversal, yields the following numbers of contracting
classes with at least three preliminary phases:

| q | Classes |
|---:|---:|
| 4 | 3 |
| 5 | 14 |
| 6 | 40 |
| 7 | 105 |
| 8 | 295 |
| 9 | 755 |
| 10 | 1,855 |
| 11 | 4,515 |
| **Total** | **7,582** |

The initial all-two witness is obtained within the proved finite tail
bound. Once the witness 305,147 is found, `n>3^q` excludes all `q>=12`
from improving it. The reported minimum is the least terminal-ladder
grammar member outside frozen `S_3`. It is not a minimum over arbitrary
inputs where `S_3` fails.

The density argument has a separate review by the arithmetic and
rewriting agents. The conclusions here do not assert global coverage,
optimality of the ordinal call rank, or a proof-theoretic lower bound.
