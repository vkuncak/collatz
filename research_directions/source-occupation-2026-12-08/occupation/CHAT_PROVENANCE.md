# Occupation continuation: recovered chat deductions

Date: 8 December 2026. Research baseline: merged main
`913aeaf033f797d4ae8affca5af1586c51fec18e`.

This records the strategic memo delivered by the internal dynamics agent
after the source-cover report was completed, and before the user authorized
the present parallel continuation. The memo was chat-only. Its statements
are not promoted to established results by being recorded here: the status
of each item is explicit below, and any result used in the new note receives
a complete proof there. This is internal assistant work, not external peer
review or a formal proof replay.

## 1. Proposed weighted potential — unproved target

For the retained source, target, prefix, horizon and cut, put
`omega(delta)=15,7,3,1,0` at slack `0,1,2,3,>=4`. The inherited necessary
weighted occupation is

    W > (233093/600000)m - 324055155/1000000.

The chat proposed the source-dependent upper bound

    W <= d/2 + B(r),    B(r)=o(m),

for example `B(r)=C r^c` with fixed constants. Since `d<=3m/4`, it would
contradict the necessary lower bound once

    (8093/600000)m >= B(r)+324055155/1000000.

A sufficient potential certificate would have
`omega(delta_i)<=1/2+V_i-V_(i+1)` and total boundary at most `B(r)`.
Neither the potential nor its boundary bound was proved. An unspecified
`O(L)` boundary is not enough. This was a proposed quantitative research
target, not a new theorem or experimental result.

## 2. Source precision — deduction from an inherited isometry

Writing `r_j=4+2^54 j` and
`z_j=(3^(2*3^r_j+3)+13)/128`, the chat derived

    v2(z_j-z_k)=52+v2(j-k).

This is a rescaling of the already established checkpoint/source isometry.
A complete terminal-odd word extending the certified prefix, of total
valuation `S`, therefore specifies one parameter class modulo
`2^(S-51)`. Every fixed such word occurs for arbitrarily large parameters.
The proposed use was the different, moving-horizon observation: at a
shallow visit `S=Theta(L)`, whereas the ordinary integer `j` has only
`O(log r)` bits, so its inverse parameter residue must equal `j` itself.
All higher inverse bits must be zero. No theorem forcing a nonzero high
bit for a heavy occupation profile was proved.

## 3. Long-window injectivity — elementary candidate deduction

For distinct selected states in `[N,17N)`, equal complete future words of
total `w` force their difference to be divisible by `2^(w+1)`. Equal past
words of odd length `k` force divisibility by `3^k`. Thus define

    k_minus=min{k:3^k>=16N},    k_plus=L+3.

At a selected index `i>=p+k_minus`, use the preceding `k_minus` valuations;
at earlier selected indices use the following `k_plus` valuations. The chat
asserted that these windows fit the declared horizon for `L>=163`, and
that words in each tagged class are pairwise different, using the inherited
actual-state distinctness theorem. Consequently the two tagged dictionaries
have at least `E_3` members. This requires a full proof and exact controls
in the present component before reliance.

The memo explicitly warned that small program length for the source is
not a bound on factor complexity. No source-dependent upper bound on the
long dictionaries was claimed. Fixed short-word divisibility permits
exponentially many near-target states and does not by itself contradict
the required linear number of visits.

## 4. Scope of the new work

The present continuation investigates these proposals and their obstructions.
Frozen predecessor notes and receipts are preserved. New finite checks are
controls on stated identities and constructions; they do not prove uniform
actual-source occupation bounds, the imported Rhin or Yu estimates, or a
new coefficient crossing.
