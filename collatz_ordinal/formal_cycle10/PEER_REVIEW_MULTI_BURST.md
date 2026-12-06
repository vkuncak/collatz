# Independent review of the Cycle 10 finite-burst extension

## Outcome

The reviewed generic parser, exact program compiler, and named-subclass tier argument are sound within their stated scope. No code correction was required. One report correction was requested and applied: the persistent reset family now quantifies over **even `j>=2`**, excluding the invalid `j=0` negative input.

Reviewed sources: `multi_burst/parser.py`, `multi_burst/program.py`, `multi_burst/REPORT.md`, the corresponding tests, `multi_burst_arithmetic/arithmetic.py`, its tests, and the inherited frozen source/closure code needed to assess the claimed minimum tier. This review is separate from the Lean audit and does not turn these Python results into kernel-checked theorems. The separate density modules are outside this review.

## 1. Generic length bound and budget rounding

Let `r` be the actual number of bursts, `ell` the total expanding-phase length, `Q` the total number of alternating pairs, and `K=ell+2Q`. The proof correctly uses positive affine offsets to infer contraction of the full multiplier from an actual descent. The exact inequality `3^12>2^19` then gives `2*ell<15*Q` and `2*K<19*Q`.

At a tail with entry `u=1+4^q*b` and endpoint `x=1+3^q*b`, the positive integer `b` gives

\[
u<(4/3)^q x,\qquad (4/3)^{3q}<3^q<x,
\]

so `u^3<x^4`. A nonempty expanding prefix gives the previous endpoint strictly below `u`. Backward substitution from the final `x_r<n` therefore yields

\[
3^Q<\prod_{i=1}^r x_i
<n^{3((4/3)^r-1)}.
\]

Combining the inequalities with `n<2^B` proves

\[
K<18((4/3)^r-1)B.
\]

The argument does not require every proper tail to fail the original target. It therefore applies to full generic certificates even if the operational parser would stop earlier.

The integer budget `floor(18*(4^R-3^R)*B/3^R)` is sufficient for every success with `r<=R`. An integer `K` strictly below the rational bound is at most its floor. The runtime success check uses the stronger strict inequality with the actual burst count by exact integer cross multiplication. No ceiling error or floating-point assumption occurs.

## 2. Guard preservation, completeness, and minimum burst count

Each accepted expanding phase has an actual maximal odd run of length at least two and exactly one even step before its next odd value. The parser tests this before consuming its bits. Its tail entry is strictly greater than one, so the valuation of `entry-1` is defined.

A nonfinal alternating tail is forced to have its maximal length. Stopping it earlier would leave a next odd run of length one, incompatible with the following expanding phase. A maximal tail ending even cannot be followed by another admitted burst. Both conditions are enforced in the code.

Extending a successful final tail to its actual maximum keeps lowering its endpoint and preserves descent. The resulting successful word still satisfies the proved budget, so a smaller advertised final tail cannot create a missed success through an oversized maximalization. Every charged prefix fits the same bound.

The original target is retained throughout. Before the reported successful burst, each maximal tail fails that target. Shorter tails have larger endpoints, and an admitted next phase cannot bypass the actual alternating delimiter. Thus the parser's first successful tail establishes the **minimum raw burst count for that input**. It does not establish a minimum frozen source tier for an arbitrary generic family.

Every continuing parser step consumes positive budget. All closed arithmetic computations have finite integer inputs. The totality argument is independent of eventual Collatz descent. Stop-at-one is respected: expanding phases increase positive sources above one, and each admitted tail endpoint is at least `1+3^q`.

## 3. Named subclass: exact frozen tier and adaptive bound

The stronger named theorem requires every phase list to be nonempty, every run to be at least two, each list's last run to be at least three, every nonfinal tail to have one pair, and the final tail to have at least four pairs. The full exact cutoff must also hold.

For `h>=3`, the boundary `P_h T_1` has multiplier at least `81/64>1` and positive offset. Preliminary phases likewise increase. Hence every proper burst endpoint stays above the retained original input. The following phase makes its one-pair tail exactly maximal.

The finite odd-bank and pumped-word exclusions are valid in both prefix directions: the new words avoid `00` and contain `10101010`, whereas the excluded words end in `00` and avoid that alternating substring. The fixed seed plus the periodic pump junction audit covers arbitrary pump counts, including the formerly delicate run-five case.

Stripping a preliminary phase reduces the named phase count by one. Stripping a burst-final phase first forces the inherited `10` source, whose endpoint still exceeds the original target, and then reduces to the next named suffix. Every suffix retains a full-endpoint descent because its start exceeds the original input. Lower source tiers therefore fail by induction; the next tier succeeds, with any remaining final-tail work performed by the inherited `10` sources. This supports exact frozen tier `M`, where `M` is the total phase count, as well as minimum raw bursts `R`.

The stronger input bound is also correct. With `nu=9/8`, the multiplier before the final tail is at least

\[
nu^{M+R-2}(27/16).
\]

Its contraction, `nu^6>2`, `(27/16)^6>16`, and the final tail's `3^q<n` give

\[
2^{M+R+2}<n^2<2^{2B}.
\]

Thus `M+R<=2B-3`; since `M>=R`, also `B>=R+2`. The adaptive cap `max(3,B)` therefore covers every named-subclass member. The report correctly leaves containment of the whole union of generic fixed-cap languages unproved.

The strict fixed-cap witness `Q^R P_2^t P_3 T_(R+t+2)`, with `t=max(0,3-R)`, is contracting, needs `R+1` bursts, and has frozen tier at least four. It lies beyond both the old raw cap and the common `S_3` fallback. The claimed strict fixed-cap inclusions follow.

## 4. Focused independent probes

Twelve additional lift probes were executed, using lifts `0`, `2`, and `7` of each of these four named classes:

| Phase lists | Final pairs | Minimum bursts | Exact frozen tier |
|---|---:|---:|---:|
| `(2,3); (3,5); (2,2,4)` | 13 | 3 | 7 |
| `(5); (3); (4,3); (2,3)` | 16 | 4 | 6 |
| `(3); (3); (3); (3); (3)` | 8 | 5 | 5 |
| `(2,2,5); (2,4); (5)` | 14 | 3 | 6 |

For each probe, the independent flat certificate, actual guarded replay, parser recognition, preceding-cap failure, preceding-tier failure, asserted-tier success, adaptive acceptance, strict budget inequality, and decreasing dependency trace agreed. Several lifts had a longer actual maximal final tail than the nominal class word; the parser correctly extended those tails without changing the minimum burst count.

These finite checks are corroboration of the arguments above, not the proof of the infinite class statements. No earlier audited formal source, log, or receipt was changed during the review.
