# Source-arithmetic deductions carried forward from chat

Date: 8 December 2026. Recorded before using these deductions in the new
source-occupation component. Baseline: merged PR #30,
`913aeaf033f797d4ae8affca5af1586c51fec18e`.

## Provenance and status

The source-arithmetic subagent proposed the following argument during the
read-only next-step discussion after PR #30. It was not part of that PR's
frozen proof notes or verification receipt. The dynamics subagent checked
the shortcut clock and the comparison independently in the present round.
This file preserves the earlier announcement and its scope; the companion
proof note supplies the ordinary proof and any subsequent extensions.

The imported input is the already proved and audited late constant-run
inequality in
`research_directions/structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md`,
equation (4). It is a consequence of the separately attributed theorem of
Yu, not a theorem inferred from the new finite controls. If a run of
`k>=1` equal shortcut parity bits starts at time `t` of the canonical
source `H_r`, then, for `C=2*10^16`,

    t+k+6 < C(t+1)(r+1+ln(t+1)).

No new primary-source audit or proof of Yu's theorem was claimed in the
chat discussion.

## Immediate slack-one profile

On the retained class `r=4+2^54*j`, the actual odd source is
`z=(3^(L+2)+13)/128`, with `H_r=2z`, `L=2*3^r+1`, and the fixed
sixteen-valuation prefix `P` of total 51. The formal profile used in the
preceding cap obstruction has `S_(16+h)=U_(16+h)-1` at each new exposed
position. Its first next valuation would therefore be

    a_17 = U_17-52
         = floor((L+19)log_2(3))-L-59
         > 3^r-31.

The initial halving from `H_r` to `z` takes one shortcut step. The fixed
prefix ends at shortcut time 52. After the next odd step an even run of
length `a_17-1` begins at time 53, if that length is positive. The imported
inequality gives

    a_17+58 < 54*C*(r+1+ln54)
             < 1.08*10^18*(r+5).

The two requirements conflict for `r>=42`; the exact comparison at 42
has margin `58658989131512359178`, and exponential-versus-linear induction
propagates it. Every nonbase certified parameter lies in this range.
For the only base parameter `r=4`, an exact seventeen-valuation replay
gives `a_17=2`, while the formal profile requires 66.

Thus this particular immediate slack-one profile is source-incompatible
throughout the certified progression. The argument does not exclude a
delayed shallow entry, other profiles failing the cap score, the full
central band, or uniform coefficient survival.

## Announced next question

At a later odd checkpoint, the same inequality bounds the next valuation
using the elapsed shortcut time. Iterating it may yield a growing initial
window without shallow visits. The chat discussion explicitly left open
whether the elapsed-height charge could be amortized over later entries.
An `o(m)` initial window alone is not a central-band exclusion.
