# Current continuation checkpoint

Date: **8 December 2026 — carry after the adaptive stop**.
Branch: research/post-stopping-carry-2026-12-08.
Parent main: **4a8096f4d986e6d04879616b3adec24a1005d384**, after
[merged PR #32](https://github.com/vkuncak/collatz/pull/32).
Frozen research milestone: **8826071c3d17f71c6be43c95e93ef6149323ce03**.

## Read first and continue here

The latest component is
[carry after the adaptive stop](research_directions/post-stopping-carry-2026-12-08/README.md).
Read its [synthesis](research_directions/post-stopping-carry-2026-12-08/POST_STOPPING_SYNTHESIS.md),
[provenance](research_directions/post-stopping-carry-2026-12-08/PROVENANCE.md),
[renewal upper bounds](research_directions/post-stopping-carry-2026-12-08/renewal/ORIGINAL_SCALE_RENEWAL_BUDGETS.md),
[source refinement](research_directions/post-stopping-carry-2026-12-08/precision/POST_STOPPING_PRECISION.md),
[actual residence bound](research_directions/post-stopping-carry-2026-12-08/arithmetic/CONSTANT_SLACK_RESIDENCE.md),
and [internal review](research_directions/post-stopping-carry-2026-12-08/REVIEW.md).

The latest user request was **“Merged PR. Proceed with the next task.”**
The earlier task was **“Work on an upper bound.”** This round pursued
carry after the first adaptive stop. The sufficient uniform bound
`e_(q+1)-e_(p+1)<=m/60` **remains unproved**.

The next concrete task is a prescribed-source upper bound on expensive
**changing-slack short renewals**, or a pointwise argument forcing enough
successful exact source refinements. The original-scale ledger proves
that `40*B_4<=m` suffices, and the sharper count `B_*` discounts short
blocks with large undershoot. Neither source count has been proved.
A long constant-slack tail is now excluded as actual, but that does not
control arbitrary switching among levels.

Earlier authorization covers research, report updates, and opening a PR;
it does not authorize merging one. PR #32 was observed already merged
when main was fetched; this round did not merge it. See the
[report reading guide](research_report/README.md) and
[validation record](research_report/report_validation.json) for the
integrated Section 7 and exact evidence scope.

## Fixed mathematical contract

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,\quad H_r=2z.
\]

The original target is **N, not z**. The shortcut map is x/2 on even
inputs and (3x+1)/2 on odd inputs. Its clock starts at H_r; z is at
time one, and y_i at time 1+S_i. The certified prefix is

    P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1), p=16, S_p=51.

\[
\kappa=\log_2 3,\quad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad\delta_i=U_i-S_i,\quad\theta_i=\{(L+i+2)\kappa\},
\]
\[
f_i=2^{-\theta_i},\quad\Gamma_i=2^{\delta_i}/f_i
=3^{L+i+2}/2^{L+7+S_i},
\]
\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad s=U_n,\quad
 d=\lfloor3m/4\rfloor,\quad q=p+d.
\]

Keep the full feasibility, critical total, and k=9 no-suffix band of
[INTERRUPTED_ENVELOPES.md](research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md)
where invoked. With the frozen A, Lambda, Gamma, x, set
`a=1+Lambda`, `c=62Gamma/3`, and `W=A-c-a>0`. The endpoint is odd,
not divisible by three, at least N, and satisfies

    a+W/3 <= Y-Lambda*x <= a+2W/3.

Retain m>=64, s-51-m>=36, Gamma_0>1, and the guard/barrier range
r>=4, n<=3L-2. A guarded actual loss-failure prefix through q does
**not** assert its future critical total or central endpoint.

## Carry and the contradiction target

\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
y_i=(3^{L+i+2}+C_i)/2^{S_i+7},\quad
e_i=2^LC_i/3^{L+i+2}.
\]

Complete terminal oddness is `v2(3^(L+i+2)+C_i)=S_i+7` and implies
all earlier exact valuations backwards. Integral positive cofactors
alone do not imply actualness. The exact identities are

    y_i = Gamma_i*(2^L+e_i),
    e_(i+1)-e_i = 1/(3Gamma_i).

Every retained feasible loss failure requires

    Delta_e := e_(q+1)-e_(p+1)
      > (34703m-12194703)/1800000.

The sufficient upper bound Delta_e<=m/60 would contradict this for
m>=2593, with exact numerator margin 176 at that threshold. It is still
open. Never reset Gamma or the incoming carry at a later checkpoint.

## What the new round proves

### Actual constant-slack residence and full-ramp exclusion

On an actual prefix guarded through b<=n, a constant integer slack
sigma>=0 interval a,...,b, p<=a, has at most

    v <= 2*k_sigma+1,
    k_sigma = ceil(12*(L+sigma)/19)

visits. More generally any k with 2*3^k at least the proved strip
diameter gives v<=2k+1. The proof uses the mechanical word's k+1
factor count, doubled ternary divisibility of equal-past-word odd
endpoints, and inherited actual distinctness on this horizon.

Its actual carry obeys

    e_(b+1)-e_a <= (beta*(2*k_sigma+1)+3/5)/(3*2^sigma),
    beta=36341/50000.

No guard at b+1 is inferred from that carry index. R disjoint same-level
intervals share one dictionary: sum(v_j-k)_+<=k+1 and
sum v_j<=(R+1)k+1. There is no bound here on R or on all changing-slack
carry. The level-one residence majorant is about 0.072007m, still above
m/60.

The earlier delayed bounded ramp has a slack-one tail of length
`v>35L/24-18`. Actualness would require
`v<24(L+1)/19+3`; these conflict once `89L>10152`, hence throughout
that construction's L>=3500 range. The full delayed ramp cannot be
actual through its tail. The frozen formal construction remains valid
and never asserted actualness after its protected prefix.

### Original-scale renewal upper ledger

At a guarded anchor a, set tau(a)=min{i>a:S_i>U_a}. Let
b=min(tau(a),q+1), ell=b-a-1, t=ell+1, u=U_a-S_(b-1), and
delta=U_a-S_a. The t visits are a,...,b-1, including a truncated last
block. Then

    e_b-e_a <= Q(a,b)
      := (f_a/3)*(2^(-delta)+2^(1-u-ell)*(1-(2/3)^ell))
      <= f_a*2^(-u)*phi_ell,
    phi_ell = 2^(-ell)-2/3^(ell+1).

At a completed crossing with Omega=S_b-U_a>=1,

    Gamma_b = 3^t/(f_a*2^Omega),
    delta_b = U_b-U_a-Omega.

Interior guards follow from the anchor budget; the next entry must
still be guarded or give the inherited crossing-to-descent conclusion.
Partition visits p,...,q and subtract 1/(3Gamma_p) to recover Delta_e.

Let B_4 count blocks of at most four visits. The exact sufficient ledger is

    Delta_e <= lambda*(d+1)+(1/3-lambda)*B_4-1/(3Gamma_p),
    lambda=211/19440.

If 40*B_4<=m, its upper bound is at most

    m/60-(361m-8440)/777600-1/(3Gamma_p) < m/60

for m>=24. One can replace B_4 by the smaller count
`B_* = #{blocks: ell<=3 and u+ell<=4}`. This criterion allows longer
renewals and discounts sufficiently large undershoots. The source
estimate on B_4, B_*, or the full weighted ledger is unproved.

After tau(p), the inherited scalar Yu inequality and the constant-parity
run inequalities starting after that stop are numerically automatic
under the retained guards. A crossing run beginning before the stop is
outside that redundancy claim. An improved joint source estimate is not
ruled out; simply iterating the old scalar envelope adds no restriction.

### Actual enlarged precision and exact-credit refinement

Let tau_0=min{i>p:S_i>U_p}, ell=tau_0-p-1, and choose 0<=h<=ell.
With R=floor(31h/53)+1 and tau_R=min{i>p:S_i>U_p+R},

    e_(tau_R)-e_(p+1) < (8/9)*2^(-h) < 2^(-h),
    tau_R < q.

Every completed original-target guard follows. Each newly completed
checkpoint has Gamma_i>3*2^(h-1). The actual extension contains a new
checkpoint iff Omega=S_(tau_0)-U_p<=R. One valuation may consume the
whole added budget; extra bits are not a proved count of extra odd steps.

Use the inherited integer certificate

    J_r=floor((floor(84r/53)-6)/bit_length(6*10^16*(r+1)))<=ell.

At the first nonbase parameter J_r=259555656054285 and
R=151815572409111. These integers are certified; the enormous moving
source residue has not been evaluated. This extra budget is still o(m).

For a fixed relative budget B, define

    ell_B=|W_B|, tau_B=p+ell_B+1,
    A_B=sum_(h=1..ell_B) 2^(S_(p+h)-51)/3^(h+1).

Then e_(tau_B)-e_(p+1)=A_B/Gamma_p. Source precision 52+B determines
W_B and that carry, but may not determine the next exact valuation.
A larger budget B'>B adds at most 2^B'/3^(ell_B+2) to A_B.
Exactly Omega extra bits resolve the crossing, including terminal
oddness. Fixed-cylinder counts are not a moving-horizon distribution.

The exact-credit algorithm fixes 2<=h<=ell_Delta, Delta=U_p-51, and
T=2^(Delta-h). Given A_B<T, it can refine up to
floor(log2((T-A_B)*3^(ell_B+2))). Every completed checkpoint remains
guarded and total carry stays below 2^(-h). With the maximal-budget
policy, no added visit causes halt. A declared finite cap also ensures
termination; no uniform success through q is proved.

At the base r=4, Delta=65, the old stop is 54 with ell=37. The one-stage
choice h=37 adds 14 checkpoints. The credit algorithm adds 66, certifying
through 119 and e_120-e_17<2^(-37), then halts at an unresolved crossing.
A separate replay finds the first odd checkpoint below N at 216,
shortcut time 436 from H_r. The first shortcut descent is at time 435
from H_r, at 2*y_216, with 2*y_216<N<4*y_216. These are distinct from
any clock starting at N.
No later carry is included in the 66-checkpoint certificate.

## Preserved results and limits

The [preceding upper-bound component](research_directions/source-carry-upper-bound-2026-12-08/README.md)
proves exponentially small actual initial carry over a window of size
Theta(r/log r)=o(m). Its whole-cut and full-endpoint majorants have
leading coefficients 0.181705m and 0.16151555...m, respectively, both
too large. The second requires the full actual endpoint. Its conditional
adjacent-cofactor certificate still needs unproved source coverage.

Preserve these frozen dependencies:

- [Source carry and delayed entry](research_directions/source-occupation-2026-12-08/README.md): formal bounded ramp, exact carry, potential obstruction, source inverse precision, long windows, and rank criteria.
- [Actual survivor constraints](research_directions/source-cover-continuation-2026-12-08/README.md): cover optimization, actual order/distinctness, prime support and escape.
- [Interrupted envelopes](research_directions/switch-defect-continuation-2026-12-08/README.md): cumulative caps, restart scores, weighted occupation and full-span sign changes.
- [Effective source runs](research_directions/structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md): the inherited Yu estimate with full elapsed-time cost.

Fixed residue frequencies, zero high inverse bits, a short source formula,
and a generic actual trajectory with changed normalization do not prove
a pointwise upper bound for the prescribed source. The inherited Rhin
source-access limitation remains attached to actual distinctness.

The broader objective remains coefficient crossing within
K_safe(L)=2^floor((10L-133)/143), L>=14. The transfer theorem does not
prove a crossing. Even a complete critical central-band exclusion leaves
other bands, lower totals, residual parameters, and universal coverage.
The [session recovery record](research_directions/session-recovery-2026-12-08/RECOVERY.md)
preserves earlier chat-only claims whose proofs were not recovered; they
remain unavailable as premises.

## Verification and repository state

    python research_directions/post-stopping-carry-2026-12-08/validate.py
    python research_report/check_sources.py
    python tools/check_historical.py

The three suites pass **275,437** exact assertions: renewal 182,784,
precision 1,432, residence 91,221. Independent internal proof and code
reviews are recorded; their focused checks and duplicate suite runs are
not added again. The 23 new files and 821 preserved parent hashes give
**844 frozen research sources**. The 188 historical formal-artifact
hashes and 464 recorded declarations retain their previous scope.

No historical research suite or Lean proof is replayed. No nonbase full
trajectory or moving-barrier residue is materialized. All 150 relocated
files, 1,058,211 archived bytes, and frozen receipts remain unchanged.
The root remains README.md, CONTINUATION.md, and AGENTS.md; the old
research_overview/ and output/ directories remain retired.

Follow [AGENTS.md](AGENTS.md): retain proof status and original guards,
preserve completed milestones, keep credentials out of artifacts, verify
the remote commit, and use a PR without merging it unless authorized.
