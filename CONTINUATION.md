# Current continuation checkpoint

Date: **8 December 2026 — source carry, delayed entry, and multiplicative coverage**.
Branch: `research/source-occupation-2026-12-08`.
Parent main: `913aeaf033f797d4ae8affca5af1586c51fec18e`, after
[merged PR #30](https://github.com/vkuncak/collatz/pull/30).

## Read first

The latest component is
[source carry, delayed entry, and multiplicative coverage](research_directions/source-occupation-2026-12-08/README.md).
Read its [provenance](research_directions/source-occupation-2026-12-08/PROVENANCE.md),
[source-time theorem](research_directions/source-occupation-2026-12-08/source/SOURCE_TIME_AND_SHALLOW_ENTRY.md),
[bounded-ramp theorem](research_directions/source-occupation-2026-12-08/cover/DELAYED_BOUNDED_RAMP.md),
[carry identities and potential obstruction](research_directions/source-occupation-2026-12-08/occupation/CARRY_TELESCOPING_AND_OBSTRUCTIONS.md),
[source precision](research_directions/source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md),
[multiplicative coverage](research_directions/source-occupation-2026-12-08/arithmetic/MULTIPLICATIVE_COVERAGE.md),
and [internal review](research_directions/source-occupation-2026-12-08/REVIEW.md).
The user authorized these directions in parallel and authorized a PR.
Do not merge without corresponding authorization.

The mathematical component is frozen at research milestone
`dbaa9bfebbc7b42730317f28765969761b43614e`. Its complete ordinary proofs and
224,740 targeted exact controls are integrated into the **380-page report**,
Section 5, pp. 51–63. The report preserves all 767 parent sources and adds
29 component files (796 hashes; 312 cited paths), with source URLs pinned
to that milestone. Its build and visual validation are separate from the
mathematical suites; the preceding 367-page edition and metadata are preserved.

The immediate frozen dependencies are:

- [Actual survivor constraints](research_directions/source-cover-continuation-2026-12-08/README.md): exact cover algorithms, actual order and distinctness, prime escape, and support growth.
- [Interrupted envelopes](research_directions/switch-defect-continuation-2026-12-08/README.md): cumulative caps, restart score, weighted occupation, and full-span sign changes.
- [Source-contract tests](research_directions/source-contract-tests-2026-12-08/README.md): exact source isometry, complete word cylinders, and the fixed-pattern limitation.
- [Effective source run bounds](research_directions/structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md): the inherited Yu estimate, with full elapsed-time cofactor cost.

## The fixed mathematical contract

Retain

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,\quad H_r=2z.
\]

The original descent target is **`N`, not `z`**. The shortcut map is
`x/2` on even inputs and `(3x+1)/2` on odd inputs. Starting its clock at
`H_r`, `z` occurs at time one and the odd checkpoint `y_i` at time `1+S_i`.
The actual prefix is

    P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),
    p=16, S_p=51.

Use

\[
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\quad
\kappa=\log_2 3,\quad\delta_i=U_i-S_i,\quad
\Gamma_i=2^{\delta_i+\{(L+i+2)\kappa\}},
\]
\[
n=\lfloor17L/8\rfloor,\quad m=n-16,\quad
s=U_n,\quad d=\lfloor3m/4\rfloor,\quad q=16+d.
\]

The complete hypotheses remain those of
[INTERRUPTED_ENVELOPES.md](research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md):
positive valuations, all original-target guards/barriers, feasibility,
critical total, and the `k=9` no-suffix central band. With the frozen
`A, Lambda, Gamma, x`, put `a=1+Lambda`, `c=62Gamma/3`, `W=A-c-a>0`;
the endpoint has `Y` odd, `3` not dividing `Y`, `Y>=N`, and

    a+W/3 <= Y-Lambda*x <= a+2W/3.

Also retain `m>=64`, `u-m>=36`, and `Gamma_0>1`. The established
carry/guard equivalence applies only for `r>=4` and `n<=3L-2`.
The retained horizon satisfies this range. No suffix is fixed.

Necessary occupation and arithmetic conditions concern an **actual feasible
prefix failing the strict aggregate-loss test through `q`**. They do not
assert that its actual future attains `S_n=U_n` or the central endpoint.
Every full actual survivor of that endpoint class has this failure.
Formal real paths do not acquire actualness from positive integer valuations
or from retaining the source in the affine formula.

## What this round proves

### Actual early restriction

Put `C=2*10^16` and `V_i=S_i+3`. The inherited Yu theorem gives

    V_(i+1)+4 < C V_i (r+1+ln V_i),  V_p=54.

For `A_r=3^r+21`, `D_r=C(r+1+ln A_r)`, all next

    H_early = floor(ln(A_r/54)/ln D_r)

odd steps have `delta>=4`, with no future-guard assumption. An integer lower
certificate is

    h_r=floor((3r-12)/(112+2 bit_length(r))).

At `r=4+2^54`, it gives **243437817695702** further odd steps. The sharper
window is asymptotic to `(ln3)r/ln r` and is `o(m)`. It is not a linear
occupation upper bound. The immediate slack-one formal family is excluded
for every certified source, using the `r>=42` comparison and the exact
base check `a_17=2` versus the formal requirement 66.

### Bounded delayed formal obstruction

For `L>=3500`, any feasible prefix of at most `floor(L/6)` new positions
has a formal continuation using only valuations in `{1,2,3}` thereafter,
attaining the critical total and a real endpoint strictly inside the band,
but failing the optimal published interrupted score. It ramps to slack one,
then follows that tail. Every cap ending in the tail has length at most ten;
deleting it improves the score, even after gap costs. The best score equals
the score from blocks ending before the tail.

The protected prefix may be actual. Actualness is preserved only there;
full source congruence and terminal arithmetic are not supplied afterward.
This controls a potential inference from bounded valuations or growing
initial source information, not an actual nonbase orbit.

### Exact carry target and potential limitation

Define

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
 e_i=2^L C_i/3^{L+i+2}.
\]

Then `e_(i+1)-e_i=1/(3Gamma_i)` for real formal or actual words. Exact
actualness at a complete terminal checkpoint is

    v2(3^(L+i+2)+C_i)=S_i+7.

That terminal condition implies the earlier exact valuations by backward
induction. Positivity and integrality of `C_i` alone do not imply it.

Every feasible loss failure requires

    e_(q+1)-e_(p+1) > (34703m-12194703)/1800000.

The **unproved** source upper bound

    e_(q+1)-e_(p+1) <= m/60

would exclude the retained central band for `m>=2593`.
The alternative weighted target is `W_occ<=d/2+B(r)`, where
`B(r)=o(m)` and `W_occ=sum omega(delta_i)` with weights 15,7,3,1,0.
It would contradict the inherited lower bound once

    (8093/600000)m >= B(r)+324055155/1000000.

The formal ramp reaches slack one with `1/32<e_entry<7` and then has
linear carry growth. It defeats a precise class of potentials with
sublinear phase oscillation and a fixed locally bounded sublinear function
of `e`. It does not defeat potentials retaining the complete growing source
congruence. An unspecified `O(L)` boundary does not supply the needed margin.

### Arithmetic rank and partial coverage

The multiplicative rank of the group generated by all selected `Y+1`
satisfies the same rounded lower bound as the prior prime support:

    rho_sh >= max(0,floor((3r-866)/32)+1).

It is at least `floor(r/16)` at every nonbase parameter. A finite coset
extension permits arbitrary generators and representatives. For fixed
admissible centers and group rank `rho_m` with `K_m` cosets, the budget
`K_m^2*2^(16rho_m)=o(m)` forces at least a fraction `1/(R_C+1)` of selected
visits to escape. At center one, `R_C=7`; a source coverage lower bound
`(7/8+epsilon)E` would contradict it. Explicit finite inequalities and
thresholds precede this limit result. No contrary source coverage or rank
bound is proved.

## Most relevant next research

The broad objective remains an actual original-target coefficient crossing
inside the safe budget. For `L>=14`, the conservative odd-count budget is

    K_safe(L)=2^floor((10L-133)/143).

The proved crossing-to-descent implication does not prove that crossing
occurs. A fixed polynomial crossing bound in `L` would suffice eventually,
with finite cases and guards handled separately.

For the concrete retained critical-band problem, prioritize a **joint
source-carry or inverse-parameter precision estimate** that yields the
cofactor upper bound or another explicit strict-loss condition. The complete
word filter uses `S+1` bits of the odd source. After the certified prefix,
a continuation of total valuation `w=S-51` fixes `j` modulo `2^w`.
At a shallow checkpoint this precision exceeds the ordinary bit length of
`j`, so the least inverse residue must equal `j`, with all higher bits zero.
A proof forcing a nonzero forbidden high bit would be decisive. No such
forcing lemma is established.

Do not repeat these insufficient steps:

- Reapply the individual Yu inequality without amortizing its elapsed-height cost.
- Infer a small carry budget from initial cofactor 13, positivity, bounded valuations, or fixed-depth residues.
- Infer a moving-horizon restriction from fixed-word cylinder density; every fixed continuation occurs at infinitely many parameters.
- Infer low multiplicative rank or low long-word complexity from a short formula for the source.
- Replace a missing coverage lower bound by the proved escape lower bound, or a missing occupation upper bound by another lower bound.
- Reoptimize the already exact cap DP or repeat settled envelope maxima without a new source implication.

The cover target `H_def<=m/100`, `J<=m/250` is sufficient for `m>=2453`,
and `E_3<=m/40` is sufficient for `m>=24025`. These are recovered conditional
benchmarks, not proved actual source estimates. A new result must carry its
explicit exclusion or crossing transfer.

Even a complete critical-total central-band exclusion leaves other bands,
lower totals `n<=s<U_n`, and other residual parameters. Descent of each
residual below itself is also distinct from universal coverage, since a
smaller endpoint may leave that residual family.

## Verification, report, and repository organization

Run the new suites and frozen-dependency checks with

```sh
python research_directions/source-occupation-2026-12-08/validate.py
python research_report/check_sources.py
python tools/check_historical.py
```

The new aggregate receipt records exact counts and bindings. It checks all
767 prior frozen source hashes and 188 formal-artifact hashes. New ordinary
proofs, finite controls, and internal assistant reviews are separate.
No external peer review, new Lean replay, or nonbase full trajectory is
claimed. The report has its own build, preservation, reference, and visual
record; use its compiled labels rather than older page numbers.

The root reading route is `README.md`, `CONTINUATION.md`, and `AGENTS.md`.
The [historical archive](historical/README.md) preserves 150 files,
1,058,211 bytes, and the exact relocation ledger. The former root
`research_overview/`, `output/`, and verification directories remain retired.
Use `tools/replay_historical.py` for old cycles; never overwrite their frozen
receipts. The earlier cleanup replay of cycle 12 is not a replay in this round.

## Earlier obligations and resources to preserve

The [recovery record](research_directions/session-recovery-2026-12-08/RECOVERY.md)
contains late chat announcements whose complete proofs were not recovered:
an `r>=30` every-checkpoint result, variable-prime support-weight bound,
and residual constructions with two separated resets. **Do not use these
announcements as premises.** Their source and status remain separate from
the newly recovered deductions in this component.

The [related-work review](research_directions/related-work-dyadic-holomorphic-2026-12-08/README.md)
and [complex explorer](complex-explorer/README.md) retain their published-input
and numerical scopes. The inherited Rhin source-access limitation remains;
Yu and Beukers--Schlickewei are attributed inputs, not finite-test conclusions.

Follow [AGENTS.md](AGENTS.md): preserve complete statements and proofs,
record provenance before relying on chat-only results, use a branch and PR,
verify the remote commit, keep credentials out of files and receipts, and
keep the chat handoff concise once the work is recorded. Do not merge without
authorization.
