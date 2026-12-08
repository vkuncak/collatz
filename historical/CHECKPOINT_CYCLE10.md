# Cycle 10 checkpoint: adaptive burst counts and actual internal phases

Date: 6 December 2026. This milestone proves a finite burst hierarchy,
an input-derived adaptive extension with uniform new coverage, exact
density bounds for named subsets, and an internal actual-phase bridge
to the natural call rank.

## Recognition bounds and strict fixed-cap hierarchy

For every supplied finite burst cap R>=1, a successful word satisfies

\[
K<18\big((4/3)^R-1\big)B,
\qquad B=\operatorname{bitlength}(n).
\]

The parser uses the floor of this exact rational bound, charges every
phase and tail, preserves the original target, and reports explicit
gaps. Greedy maximal-tail parsing is complete for the admitted language.
The first successful tail gives the minimum raw burst count. The default
fixed cap is three; cap two has precisely the cycle-9 public accepted set.

For the named subclass, every phase list ends with a run of at least
three, all other runs are at least two, proper tails have one pair,
and the final tail has at least four pairs. The full exact affine cutoff
is required. On every admitted class member,

\[
\text{minimum bursts}=R,\qquad
\text{minimum frozen tier}=M,
\]

where M counts all expanding phases. Uniform witnesses prove that every
fixed public burst cap is strictly weaker than its successor, even with
the common cycle-7/S_3 fallback. Generic family certificates do not carry
an unsupported tier claim.

Three complete 27-bit cylinders already extend the public cap from two
to three. Their least members are 10,444,635, 57,393,223, and 46,435,143.
The smallest displayed member reaches 10,049,509 in 27 steps and has
exact cutoff79, minimum three bursts, and frozen tier four. No global
minimum-new-input theorem is claimed.

## A single independently total adaptive selector

Every admitted member of the named subclass satisfies

\[
M+R\le2B-3,\qquad B\ge R+2.
\]

The separate adaptive API therefore sets its cap to max(3,B) and accepts
the entire named subclass, including unbounded required burst counts
and tiers. Its budget remains input-derived and finite, with exponential
growth in input bit length. This proves neither efficient Collatz
termination nor universal coverage.

The adaptive accepted set contains the fixed-three accepted set and is
not contained in any fixed-cap set. It is not proved to contain the
union of all generic fixed-cap languages. The named-subclass bound
cannot be silently extended to arbitrary burst words.

## Exact density accounting for proved subsets

With S expanding odd steps, M phases, and R bursts, the number of phase
groups is

\[
\binom{M-1}{R-1}\binom{S-M-R-1}{M-1},
\qquad M\ge R,\quad S\ge2M+R.
\]

The first contracting final tail is found by bounded exact arithmetic.
Canonical cylinders are disjoint; a uniform no-00 prefix bound proves
natural-density existence and controls all finite-cutoff exceptions.
Exact sums through S=256 with rigorously bounded infinite tails give:

| Named subset | Approximate natural density |
|---|---:|
| Two bursts, frozen tier at least four | 3.1587563046196673e-7 |
| Three bursts, frozen tier at least four | 2.8886411399834086e-8 |
| All burst counts at least four | 5.3244501422175414e-10 |

The last two rows are strict new subsets for fixed-three and adaptive
coverage, respectively. These are subset densities and rigorous lower
bounds for public gains, not densities asserted for whole selectors.
No trajectory sample estimates them.

## Actual maximal phases are now kernel checked

Lean constructs unique internal factorizations x=2^e*a with odd positive
a, using induction on a strictly smaller half. It then derives every
odd-run and even-run parity guard and actual iterate identity.

For each positive odd n>1, the canonical maximal odd run followed by
the maximal even run has a positive finite length and an odd positive
endpoint y satisfying y<n². The phase identities formerly supplied to
cycle 9 are now conclusions of actual internal execution.

The actual maximal-phase setup edge belongs to the bounded dependency
graph and decreases its natural rank. A four-scheme actual-reset
interface is internally well founded. Source and continuation choices
remain an overapproximation; Python implementation refinement, clipping,
and certificate coverage remain separate obligations. Classical choice
selects unique internal factors; executable extraction is not claimed.

## Verification and continuation

`python3 verify_cycle10.py` passed **21 new groups**: eight parser/compiler,
eight independent arithmetic, and five density groups, plus three exact
experiment jobs. It preserves recorded cycle-9 dependencies. Independent
reviews checked guards, complete bounds, tier induction, adaptive scope,
counting, and infinite tails.

The full pinned Lean replay passed **55 declarations: 42 theorems and
13 definitions**, with all 55 representation roots audited. All 139
hashes recorded by formal cycles 1–9 are preserved. The only reported
kernel axioms remain propext, Classical.choice, and Quot.sound under
the explicit ambient SetTheory V hypothesis and bootstrap assumptions.

Cumulative totals: **186 Python groups; 425 audited Lean declarations,
comprising 344 theorems and 81 definitions**.

The infinite even-endpoint obstruction remains. A reviewed next-step
lemma permits a maximal even connector of length b<=B with full bound
K<14B+25b<=39B. Its grammar implementation and fresh frozen-base audit
are not completed. [The handoff notes](NEXT_CYCLE11_NOTES.md) give the
proof and exact remaining work; no live cycle-11 implementation is left.

Component reports:

- [Parser and fixed/adaptive coverage](collatz_ordinal/multi_burst/REPORT.md)
- [Independent arithmetic](collatz_ordinal/multi_burst_arithmetic/RESULTS.md)
- [Exact densities](collatz_ordinal/multi_burst_density/DENSITY.md)
- [Actual internal maximal phases](collatz_ordinal/formal_cycle10/FORMAL_RESULTS_CYCLE10.md)
- [Independent parser review](collatz_ordinal/formal_cycle10/PEER_REVIEW_MULTI_BURST.md)

The current report and revised plan supersede earlier plans. Universal
Collatz coverage remains the principal open obligation.
