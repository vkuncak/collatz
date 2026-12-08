# Current continuation checkpoint

Date: **8 December 2026 — actual carry upper bounds**.
Branch: research/source-carry-upper-bound-2026-12-08.
Parent main: d0f5c28f4d1c4d38492347faa4603fc5eb983255, after
[merged PR #31](https://github.com/vkuncak/collatz/pull/31).
Frozen research milestone: **6b38fefe879e7e1cb4dbc23ab01ac1c27df682e8**.

## Read first

The latest component is
[actual carry upper bounds](research_directions/source-carry-upper-bound-2026-12-08/README.md).
Read its [provenance](research_directions/source-carry-upper-bound-2026-12-08/PROVENANCE.md),
[early carry theorem](research_directions/source-carry-upper-bound-2026-12-08/dynamics/ACTUAL_EARLY_CARRY_UPPER_BOUND.md),
[adaptive stopping and precision](research_directions/source-carry-upper-bound-2026-12-08/precision/PRECISION_STOPPED_CARRY.md),
[full-window transfer](research_directions/source-carry-upper-bound-2026-12-08/TRANSFER_AND_GAP.md),
[adjacent-cofactor certificate](research_directions/source-carry-upper-bound-2026-12-08/arithmetic/ADJACENT_COFACTOR_UPPER_CERTIFICATE.md),
and [internal review](research_directions/source-carry-upper-bound-2026-12-08/REVIEW.md).

The user requested **“Work on an upper bound.”** The actual initial-window
and adaptive-prefix bounds are proved. The desired uniform upper bound
through the exposed cut, \(e_{q+1}-e_{p+1}\le m/60\), **remains unproved**.
Continue on the later actual carry; an early estimate or conditional
certificate must not be presented as closure.

Earlier authorization covers research, report updates, and a PR, but
not merging a new PR. PR #31 was observed already merged on fetching main;
the present round did not merge it. The report integrates this component
in Section 6. Its [reading guide](research_report/README.md) and
[validation record](research_report/report_validation.json) give compiled
locations and validation. The preceding 380-page edition is preserved.

## Fixed mathematical contract

\[
r=4+2^{54}j,\ j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,\quad H_r=2z.
\]

The original target is **N, not z**. The shortcut map is x/2 on even
inputs and (3x+1)/2 on odd inputs. Its clock starts at \(H_r\);
z occurs at time one and \(y_i\) at time \(1+S_i\). The actual prefix is

    P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),
    p=16, S_p=51.

\[
\kappa=\log_2 3,\quad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad \delta_i=U_i-S_i,\quad \Gamma_i=3^{L+i+2}/2^{L+7+S_i},
\]
\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad s=U_n,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d.
\]

Retain the full feasibility, critical total, and k=9 no-suffix band of
[INTERRUPTED_ENVELOPES.md](research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md)
where invoked. With the frozen A, Lambda, Gamma, x, put
a=1+Lambda, c=62Gamma/3, W=A-c-a>0. The endpoint is odd, not divisible
by three, at least N, and satisfies

    a+W/3 <= Y-Lambda*x <= a+2W/3.

Retain m>=64, s-51-m>=36, Gamma_0>1, and the established guard/barrier
range r>=4, n<=3L-2. A feasible actual loss-failure prefix through q
does **not** assert its actual future critical total or central endpoint.

## Exact carry and the sufficient contradiction target

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
y_i=(3^{L+i+2}+C_i)/2^{S_i+7},\quad e_i=2^LC_i/3^{L+i+2}.
\]

Complete terminal oddness is \(v_2(3^{L+i+2}+C_i)=S_i+7\).
It implies all earlier exact valuations by backward induction.
Positive integral cofactors alone do not imply actualness.

    e_(i+1)-e_i = 1/(3Gamma_i).

Every feasible loss failure requires

    e_(q+1)-e_(p+1) > (34703m-12194703)/1800000.

The unproved upper bound at most m/60 contradicts this for m>=2593,
with exact threshold margin 4703*2593-12194703=176.

## What this round proves

### Actual early cumulative upper bound

Set A_r=3^r+21, D_r=2*10^16(r+1+ln A_r), and

    H=floor(ln(A_r/54)/ln D_r).

The inherited actual-source Yu envelope gives S_(p+J)<=A_r-8 for
1<=J<=H. Positive intervening valuations then give
S_(p+k)<=A_r-8-J+k. With no later-guard premise,

    e_(p+J+1)-e_(p+1)
      <= epsilon(L,J)
      := 2^(L+A_r-J)/3^(L+19) * (1-(2/3)^J).

For J>=1 this is less than both 2^(-(L+139)/12) and
2^(-(L+115)/12-J). The empty case is zero. This bounds the whole
sum; the final carry index does not establish the next target guard.

The integer certificate

    J_r=floor((floor(84r/53)-6)/bit_length(6*10^16*(r+1))) <= H

gives **259555656054285** further odd steps at the first nonbase
parameter. The window is still Theta(r/log r)=o(m). Reciprocal moments,
actual reciprocal-state sums, and logarithmic corrections are also bounded.

### Adaptive stopping prefix

Let tau=min{i>p:S_i>U_p}, ell=tau-p-1, and
f_p=2^(-{(L+p+2)kappa}). Every earlier original-target guard follows, and

    e_tau-e_(p+1)
      <= f_p*2^(1-ell)/3 * (1-(2/3)^ell)
      <= f_p/9 < 1/9.

Moreover ell>=H>=J_r, so this entire adaptive-prefix carry is
<2^(-H)<=2^(-J_r). The prefix may be longer than the fixed window;
the stopping time is still strictly before q.

An exact decoder from z mod2^(U_p+1) determines this prefix and tau,
but not the next valuation. It nevertheless determines e_tau, whose
last update uses only S_(tau-1). General relative budget B uses
52+B source bits, retaining terminal oddness. Modular powering avoids
constructing the full source; linear-in-L precision remains astronomical.

### Full-window upper bounds remain too large

Under actual guards through q,

    e_(q+1)-e_(p+1)
      <= epsilon(L,H)+(36341/150000)(d-H)+1/5.

Its leading coefficient is 0.181705m. For a full actual critical
central-band endpoint, additionally,

    e_(q+1)-e_(p+1)
      < (36341/225000)(m-1)-7183/540.

The latter leading coefficient is 0.16151555...m. Both exceed the
necessary lower coefficient 0.01927944...m and the sufficient target
m/60. The endpoint bound cannot be assigned to an arbitrary prefix.

For the exact-prefix-plus-phase-tail certificate to pass, at least

    d-floor((2500m-30000)/36341)

visits must be certified, asymptotic to
(99023/145364)m = 0.681207...m. This is a limitation of that certificate,
not a lower bound on every possible proof method.

### Adjacent-cofactor conditional certificate

Each edge gives an injective positive unit-equation pair

    3C_i/C_(i+1) + 2^(S_i+7)/C_(i+1) = 1.

The second coordinate has exact valuation S_i+7. A union of K cosets
of a rank-rho rational group covers **both** neighboring cofactors
at at most M=K^2*2^(16rho+24) edges. The pair-group rank is 2rho+2,
charging the variable power of two and the fixed coefficient vector.

If U shallow edges with delta<=3 are uncovered, then

    e_(q+1)-e_(p+1) <= beta*d/48+1/80+(5/16)(U+M),
    beta=36341/50000.

Thus U+M<=50977m/3000000-1/25 proves m/60. Any fixed positive
fraction of covered shallow cofactor pairs would suffice eventually
under K_m^2*2^(16rho_m)=o(m). **That source coverage is not proved.**
It differs from the preceding shifted-state coverage premise; the
additive cofactor formula supplies no small multiplicative rank.

## Next research and preserved obligations

Prioritize a prescribed-source bound for actual carry after the adaptive
stop. A useful extension must control later budget crossings with the
original coefficient retained and a total cost below the necessary
linear lower bound. Do not reset the coefficient at a new checkpoint
without proving the required entry estimate.

The cofactor certificate is an explicit alternative, with unsupported
coverage. Fixed-residue statistics, high inverse bits equal to zero,
and a short source formula do not supply a moving-horizon pointwise
bound. Retain the complete source filter where formal families still
admit heavy carry.

Preserve these earlier components and limitations:

- [Source carry and delayed entry](research_directions/source-occupation-2026-12-08/README.md): bounded formal ramps, specified potential obstruction, source inverse precision, long-window injection, intrinsic rank and shifted-state coverage. The ramp is not actual after its protected prefix.
- [Actual survivor constraints](research_directions/source-cover-continuation-2026-12-08/README.md): exact cover algorithms, actual order/distinctness, prime escape and support growth.
- [Interrupted envelopes](research_directions/switch-defect-continuation-2026-12-08/README.md): cumulative caps, restart scores, weighted occupation and full-span sign changes.
- [Effective source runs](research_directions/structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md): inherited Yu inequality with its full elapsed-time height cost; repeated pointwise application does not amortize it.

The broader objective is an actual coefficient crossing within
K_safe(L)=2^floor((10L-133)/143) for L>=14. The crossing-to-descent
implication does not prove a crossing. A complete critical central-band
exclusion still leaves other bands, lower totals, residual parameters,
and universal coverage.

## Verification and repository state

Run the current component and integrity checks:

    python research_directions/source-carry-upper-bound-2026-12-08/validate.py
    python research_report/check_sources.py
    python tools/check_historical.py

The four suites record **274985** exact assertions, plus **1143**
separate independent decoder-review assertions. Repeated runs are not
counted again. All **796** parent source hashes are preserved; the
report adds **25** new component files for **821** frozen hashes.
The **188** historical formal-artifact hashes and **464** recorded
declarations retain their previous scope.

No historical research suite or Lean proof is replayed. No nonbase full
trajectory is materialized; finite nonbase modular prefixes are tested.
The root remains README.md, CONTINUATION.md, and AGENTS.md.
All 150 relocated files, 1,058,211 bytes, and frozen receipts are
preserved. Root research_overview/ and output/ remain retired.

The [session recovery record](research_directions/session-recovery-2026-12-08/RECOVERY.md)
preserves older chat-only claims whose complete proofs were not recovered;
do not use them as premises. The inherited Rhin source-access limitation
and related-work/numerical scopes remain. Follow
[AGENTS.md](AGENTS.md): preserve milestones and credentials, verify the
remote commit, open a PR for proposed changes, and do not merge without
authorization.
