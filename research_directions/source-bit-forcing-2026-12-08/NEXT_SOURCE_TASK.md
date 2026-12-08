# Next source obligation after the first-block credit

Date: 8 December 2026. All notation and endpoint conditions are those in
[the first-block proof](dynamics/FIRST_BLOCK_VARIATION_CREDIT.md).

## Minimal sufficient mathematical task

Prove `W_(<=7)<=1500m` for the actual prescribed nonbase sources that
satisfy the complete retained feasible strict-loss contract. A theorem for
all actual prefixes guarded through q would suffice and would be stronger.
The stronger count `67 B_(<=7)<=m` also suffices, but the six weights may
permit a more efficient argument than counting every block at weight 100304.

This is an **open source-dependent statement**. The carry ledger is proved
formally; a guarded formal counterexample to the weight premise is recorded
in the dynamics controls. The marked family is now excluded by actual
source arithmetic, but that exclusion does not exhaust guarded profiles.

For an actual prefix guarded through q, retain the exact decomposition

\[
\mathcal W_{\le7}=C_q+w_{\rm tail},\qquad
w_{\rm tail}\in\{0,100304,79648,58048,44592,20652,12821\},
\]

where `C_q` counts completed charged crossings by q and the last term is
the weight of the unique final block, including a truncated block. No
guard at q+1 is used. The precise budget is
`C_q<=1500m-w_tail`; reserving 100304 for every final block gives a stronger
sufficient target.

The inherited first-overweight assertion can be restated with
`T=1500m-100304`. With `h=bit_length(j)` and canonical inverse `J(W)` at
the first trigger, it asks for

\[
J(W)\equiv j\pmod{2^h}\quad\Longrightarrow\quad J(W)\ge2^h.
\]

The bounded-entry trigger ensures inverse depth `K>=3^r-36>h`.
The source dictionary proves that this assertion is equivalent to excluding
actual barrier-admissible overweight prefixes through **any** t<=q. It can
therefore exclude prefixes that would lose their guard before q, and is
stronger than the final-cut source budget needed for the contradiction.
Neither version follows merely from existence or uniqueness of J(W).

## A concrete arithmetic route and its current limitation

At an actual shallow anchor the whole incoming inverse residue equals the
ordinary integer j. Every subsequent complete charged word, when its next
guard is available, has at most fourteen additional inverse bits. The new
common-slope formula computes those bits exactly from the entire incoming
checkpoint. A proof would need to show that too much completed charge forces
a nonzero lift, either in a charged word or in an intervening gap. Gaps may
be subdivided into certified precision-doubling stages, but those stages
cannot be treated as independent events.

The early-ramp theorem provides such a nonzero lift on the common ramp of
the entire marked family. Extending this certificate beyond a repeated
early ramp is the substantive remaining problem. At a general late clock,
the inherited logarithmic-form bound grows with the prefix height and may
be vacuous. One must control that height or supply another relation between
the evolving cofactor and accumulated charge.

The next checkpoint will also compare other entry cutoffs. A larger cutoff
reduces the deep carry rate but includes more charged anchors in the source
budget. Such conditions are alternatives; a larger numerical coefficient
does not by itself mean that the source theorem is weaker.

A successful retained-band contradiction is still a source-family result.
Other bands, totals, parameters, actual crossing, and exhaustive universal
certificate coverage remain separate obligations in the proof-completion
contract.
