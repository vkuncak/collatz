# Current continuation checkpoint

Date: **8 December 2026 — research resumed with stacked PR checkpoints**.
Canonical baseline: **main** at
**8042f26e96133594af5ccc49a6105df9de6989e1**, after
[merged PR #41](https://github.com/vkuncak/collatz/pull/41).
That first stacked checkpoint, **research/source-bit-forcing-2026-12-08**,
was published and verified at **d47c63095e608ea2668aef52ec867f17a90574c1**.
Its ancestry in the fetched main was verified after the merge.
Second checkpoint: [PR #37](https://github.com/vkuncak/collatz/pull/37),
**research/entry-cutoff-envelope-2026-12-08**, published and remotely verified
at **6146085ec1b70d95f1de7d68700fbf9e4b517b67**. It was based on the exact
PR #36 head and is now merged. Its ancestry in fetched main was verified.
Third checkpoint: [merged PR #38](https://github.com/vkuncak/collatz/pull/38),
**research/source-cofactor-relations-2026-12-08**, based on the exact
published PR #37 head and targeting main after that parent merged.
Its published report head is remotely verified at
**0e3e9c06777035cccd206d6218cc34d20705dec0**. The mathematical component
is frozen and remotely verified at
**cba54f8743c93f79a779454a1b716afacc4784ce**. Its published report head
was verified as an ancestor of fetched main after the merge.
Fourth checkpoint: [merged PR #39](https://github.com/vkuncak/collatz/pull/39),
**research/precision-constrained-lattice-2026-12-08**,
based on that exact published PR #38 head. Its intended merge order is
after PR #38; its published head was verified as an ancestor of fetched
main after its own merge.
The mathematical component is frozen and remotely verified
at **7a4acf164a739e90bd93ccad589becfc690bde44**. It proves the exact
coefficient lattice at a specified dyadic precision and sharp unrestricted
odd-pair geometry. The preceding **461-page report** integrates it in
Section 13, pp. 131–137. Its report head is published and remotely
verified at **e4ab65c2c398290a80af00d5bc20d95e92cc721f**.
Fifth checkpoint: [merged PR #40](https://github.com/vkuncak/collatz/pull/40),
**research/endpoint-height-selection-2026-12-08**,
based on that exact published PR #39 head, with intended merge order
after PR #39; its exact published head was verified as an ancestor of
fetched main after its merge. The completed 28-file
endpoint component passes 8,648 primary controls and 500 independent
review controls with 47 bindings. Its frozen published head is
**b2d61acb1f47265f2baf3d47b491ecb544c8ed94**, verified remotely.
Sixth checkpoint: **research/sufficient-set-mergers-2026-12-08**, based on that
exact head. [PR #41](https://github.com/vkuncak/collatz/pull/41) targets main
after PR #40 merged, with the exact parent head ancestry verified.
The sufficient-set mathematics is frozen and remotely verified at
**dcfa08af6feeb24627ecd65fe17a7b12a8785b8a**. Its **479-page report** integrates both completed continuations:
sufficient-set research in Section 2, pp. 22–28, and the preserved
endpoint work in Section 15, pp. 146–154. No branch was rebased or force-pushed.

## Published residual and recursive checkpoints; active forward continuation

PR #41 is merged; its published head is remotely verified at
**cf12e99a0c3d66a4ac6e58bccc695c7a2d9aad0f**, including the 479-page
report. The residual branch, **research/sufficient-set-residuals-2026-12-08**,
starts from that exact head. Its PR follows #41 and targets main,
after the exact parent head's ancestry was verified in fetched main.
No rebase, force-push or assistant merge has been performed.

[PR #42](https://github.com/vkuncak/collatz/pull/42) is published and
remotely verified at **77fb8e8bf4b5afd451cbbc730577e7c3199c565e**,
including the 484-page report. The subsequent recursive branch is
**research/recursive-sufficient-set-2026-12-08**, based on that exact
published head. [PR #43](https://github.com/vkuncak/collatz/pull/43) is
published and remotely verified at
**36ef13203352be50d39c719149737ad2f9b93442**. It targets the #42
branch while that parent remains open.

The active next branch is
**research/annulus-forward-mergers-2026-12-08**, based on that exact
published #43 head. Its intended merge order is after #43. It starts
with a bounded forward/merger calibration on the exact annulus 17
stress class. A subsequent report integration must include the completed
recursive proofs; the current PDF remains the 484-page #42 edition.

The residual component proves a direct-ancestor depth obstruction,
an unbounded inverse family inside the prior common remainder,
descending even-run refinements for all 63 exit patterns, and a
necessary remaining merger-length bound. A common remaining class
with an explicit arbitrarily long no-descent prefix is retained.
The 28-file [residual component](research_directions/sufficient-set-residuals-2026-12-08/README.md)
has passed 19,454 primary controls and 814 separate independent review
controls with 31 bindings. It is frozen and remotely verified at
**5cca3fd8ec9ff6c33f8fc05e6f0092652e52c146**. Its ordinary proofs retain the exact source
and parity guards. A fixed finite list of direct ancestor words cannot
cover S, but that obstruction does not apply to arbitrary two-arm mergers.
Every one of the 63 exit words has a descending refinement; the selected
fraction shrinks with the repetition depth, so this is not a whole-class
cover. The current **484-page report** integrates the residual proofs in
Section 3, pp. 29–32. It preserves all 1,467 prior labels, 439 statement
blocks and 418 proof blocks and binds 1,107 sources. The preceding
479-page edition's metadata is archived byte for byte.

A late recursive-prefix idea is preserved separately in
[FOLLOWUP_NOTE.md](research_directions/sufficient-set-residuals-2026-12-08/FOLLOWUP_NOTE.md).
It retains its provisional status in that frozen checkpoint and is
unused by its proofs or report. The new recursive component supplies a
separate full proof, with arithmetic ownership of the family, dynamics
ownership of its co-developer reconstruction, and global ownership of
the exact source coverage analysis. Arithmetic independently reviews
the global theorem. The lead owns shared guidance, report and Git.

The new [recursive component](research_directions/recursive-sufficient-set-2026-12-08/README.md)
now has a full ordinary proof of selected smaller-ancestor families at
every N, together with a separate exact coverage theorem. For a fixed
x>20, all eligible recursive depths collapse to the single test at
`N=v_3(x−20)`. The entire exact annulus `v_3(x−20)=17` is missed by
this constructor and still intersects the common binary stress prefix
at every h. The finite-base/direct-ancestor lemma shows why a complete
system must use forward or genuine two-arm structure somewhere, or
infinitely many separately proved base cases. The current 484-page PDF
remains the preceding report; these new results are recorded separately.
The completed 20-file component passes 604 primary controls, 5,188
co-developer reconstruction controls and 83 author-independent review
controls, with 22 review bindings. All 1,107 parent source hashes and
28 frozen parent component files are preserved. The mathematical checker
binds the parent report snapshot; the lead separately verifies that
the 484-page report tree is unchanged at this checkpoint.

The first new forward experiment is preserved under
`research_directions/annulus-forward-mergers-2026-12-08/`: at h=15,16,53 it selects
the least source in each of the two ternary unit classes, searches up
to 5,000 actual shortcut steps, and records the first smaller-S return
or earlier meeting with the known orbit of 20. Six point results are
not a uniform h theorem. A contracting observed word can be extended
to its exact guarded arithmetic progression, with its remaining binary
refinements left explicit. No new genuine two-arm family is inferred
from an ordinary forward return.
All six samples return to a smaller S member at clocks
120,128,117,123,397,460, with no earlier orbit-20 meeting. Their
contracting words extend to six exact guarded progressions, each
fixing 14–135 additional binary digits. The canonical run passes
4,096 primary checks over 1,345 actual steps. The lead independently
reproduced the sample values and progression coefficients without
recounting them. This initial work is not an h-uniform cover.

## Latest steering: sufficient-set mergers are the main search

The user supplied a helper's research recommendation and requested that
it guide the work. The main search is now smaller-source mergers within
`S={x>0:x=20 mod27}`. The primary Monks et al. theorem (arXiv:1204.3904v2,
Theorem 6.4, printed pp. 22–23) confirms that every divergent positive orbit
and nontrivial positive cycle meets S. It does not assert backward
sufficiency. Prove each member reaches one or merges with a strictly
smaller member of S; induction inside S and the coverage theorem would
then settle all positive inputs. The automatic predecessor 18k+13 of
27k+20 lies outside S and is not an induction certificate.

Current residual proofs are recorded under
`research_directions/sufficient-set-residuals-2026-12-08/`: arithmetic
owns inverse families and the direct-depth obstruction; dynamics owns
post-exit return refinements and remaining-arm length; global owns the
combined scope review. The lead owns report and Git.
The first-return stress map is F(x)=(81x+65)/64, with actual first-return
word 111100 on its guarded S cylinder. A finite-depth percentage does not
settle its unbounded repeated-word family or the remaining residue classes.

Pause further optimization of the current endpoint lattice. The completed
component below remains a proved conditional interface. Reopen that route
only with a source-specific link from excessive actual charge to the
required small pair. A secondary project is relative descent in the
long-ascent integer samples n=2^h a−1, especially h=floor(b/3) and deadline 2b;
ambient almost-all theorems alone do not give a relative bound on that sample.
Pointwise Mersenne work should give original-target descent or a smaller
source merger for an explicit unbounded r-set, without the old endpoint
deadline as an artificial requirement.

## Current sufficient-set checkpoint

The new [sufficient-set component](research_directions/sufficient-set-mergers-2026-12-08/README.md)
has 41 files and passes 8,960 primary exact controls plus 972 separate
independent review controls, with 35 review bindings. It proves the exact
S-induction bridge, canonical dyadic normalization, an unbounded one-run
family of relative natural density 1/6, complete expanding-return cylinders,
five additional endpoint merger families and an explicit common remainder.
The primary coverage theorem is independently reconstructed by a 19-edge
potential. Universal smaller-S merger coverage remains open.

The secondary ascent analysis reproduces both supplied finite counts and
proves a precise obstruction to one ambient-count use of uniform growth
estimates. It does not prove relative descent by time 2b. The preceding 479-page report integrates both this work and the frozen
endpoint continuation, preserves all 1,426 prior labels, 424 statement
blocks and 403 proof blocks, and binds 1,079 frozen sources. Further exploration of R_h is isolated under
`research_report/build/sufficient-residual-next/`, with arithmetic and
dynamics owned separately; it is not part of this frozen component.

## Completed and published endpoint component

The [endpoint component](research_directions/endpoint-height-selection-2026-12-08/README.md)
proves the conditional full-exposure carry criterion on visits p,...,n−1:
`W_all*<=21000m` suffices for m>=5704, or `5 B_all*<=m` for m>=1598.
The source bounds are unproved. A separate cutoff-nine class has
19500m and m/6 criteria at its stated thresholds. Full actual survival
supplies the longer guards; the old q-truncated block can change when
extended, so the new weight is not old weight plus an appended tail.

The actual critical endpoint extends precision to P_n=U_n+8, by more than
L/2 bits. Single terminal rows and accurate recenterings have large reduced
height; endpoint labels change integer lifts in the terminal span. Three
endpoints suffice after odd reduction, without a small-pair existence claim.
Distinct alternative endpoint cofactors have reduced coordinates>2^P_n.
Heavy full-interval charge supplies shallow terminal anchors with a one
among 15 following guarded valuations; late such anchors keep generic
full-precision vectors nonzero, but not small enough for the certificate.
An exact incoming-state future correction contributes only a boundary term.

Ordinary proofs, three primary suites and two independent review suites
are complete. The aggregate preserves all 1,010 previous report sources and
30 frozen parent files. No full nonbase source, historical-suite or Lean
replay, actual-source charge bound or Collatz proof is claimed.

## Goal, authorization, and current ownership

The user requests research with the ultimate goal of proving the Collatz
conjecture, and explicitly authorizes **stacked PR checkpoints and immediate
continuation**. This latest request supersedes the earlier preference for
one integration branch. Main remains the canonical home of merged work.
Record exact dependencies and merge order in the
[branch registry](research_directions/BRANCHES.md). Do not merge or
force-push without the corresponding authorization.

The lead owns shared guidance, report, aggregate review and Git. The
completed endpoint component has separately owned arithmetic, dynamics
and strategy sources with independent reviews. Active mathematical
exploration follows the sufficient-set assignments above. The 26-file
source-bit component is frozen at d47c630, the 22-file cutoff component
at 77de963, the 32-file cofactor component at cba54f8, and the 30-file
precision component at 7a4acf1; do not edit their files in place.

The new [precision component](research_directions/precision-constrained-lattice-2026-12-08/README.md)
proves that a suitably placed valuation one makes the precision-weighted
endpoint rows equal to the full congruence lattice
`D+E_0 A==0 mod 2^B`. Four rows suffice, with an explicit coefficient
construction. Odd-factor reduction stays in that lattice. Thus the
small-height question is exactly a bounded coprime odd-pair problem,
without an implicit loss of precision.

The universal odd-pair norm at B>=3 is at most `2^(B-2)+1`, and this
is sharp for a free odd residue. That example is not an actual shallow
source at the required precision scale. The ordinary square-root
pigeonhole vector has explicit parity loss and is nonzero under the
actual cut, but its generic height guarantee does not meet the arithmetic
threshold. A weight violation has eligible early anchors; it has not
been shown to have a sufficiently small pair at any of them.

The [next source task](research_directions/precision-constrained-lattice-2026-12-08/NEXT_SOURCE_STEP.md)
retains the full future endpoint contract and exact final charge. It
also gives a direct pair form of the arithmetic certificate with the
explicit cap `B<=S_q+8`, including exact zero. A separate fixed odd
source-divisor route is recorded with its full-strip capacity limitation;
narrow endpoint intervals and growing moduli are not excluded.

This 30-file component is frozen at 7a4acf1 and must not be edited in place.
It passes **15,076 primary controls** and **970
separate independent review controls**, with **40 review input bindings**.
It preserves all 980 preceding report sources and 32 frozen parent files.
No source weight upper bound, nonbase full trajectory, historical-suite
or Lean replay, external peer review or Collatz proof is claimed.
That 461-page edition pins 1,010 sources and 386 cited source paths to
7a4acf1, preserves all 1,410 prior labels, 418 statements and 397 proofs,
and archives the preceding 454-page metadata byte for byte. Direct image
review covers all seven new chapter pages and 21 selected pages; after
the last wording changes, three changed renders were reopened and the
remaining 18 were verified byte-identical to the already viewed images.

The preceding cofactor work tests two proposed upper-bound mechanisms.
It proves exact shifted drift and incoming bits, bounded neutral runs,
and the reduced-height dichotomy. Exact elimination removes the source
power together with the incoming cofactor; a precise coefficient lattice
describes combinations that retain it. A guarded 25-step shallow window
(17 immediately after a completed charged block) removes every odd gcd
when all intermediate rows are included. Later rows leave that integer
lattice unchanged while their dyadic precision can grow.

The sufficient arithmetic certificate is now proved: selected guarded
actual endpoints and an odd-source-coefficient combination obey
`B < 1672036692832000 H(r+2)`, where B is the guaranteed coefficient-minimum
precision and H the bit height after exact reduction. The proof treats
the genuine exact-zero case separately. A theorem forcing a violating
combination from heavy actual charge remains missing.

The 32-file [cofactor component](research_directions/source-cofactor-relations-2026-12-08/README.md)
passes **116,455 primary controls** and **26,901 separate independent
review controls**, with 37 review bindings and four primary-source-check
bindings. It preserves all 948 preceding report sources and 22 parent
component files. Its ordinary proofs and exact next task record the scope.
The preceding **454-page report** integrates this work in Section 12, pp. 123–131,
and pins 980 sources and 378 cited paths to cba54f8. All 1,392 preceding
labels, 411 statements and 390 proof environments are preserved. All nine
new chapter pages and 23 selected final pages were directly inspected.
The prior 443-page edition's metadata is archived byte for byte.

## Current research result and precise remaining gap

The [new component](research_directions/source-bit-forcing-2026-12-08/README.md)
proves three results. First, a formal first-block carry/variation credit
makes `W_(<=7)<=1500m` or `67 B_(<=7)<=m` sufficient for the retained
strict-loss contradiction when m>=147377. Second, exact source curvature
and a common 55-bit slope give explicit modular inverse refinements and
precision-doubling lifts. Third, every member of the exponential marked
formal family is excluded as an actual nonbase source prefix by its long
initial valuation-three run and the inherited late-repetition theorem.

The source weight/count premise remains **unproved**. Excluding the marked
family does not exclude arbitrary first-overweight prefixes. The
[next source task](research_directions/source-bit-forcing-2026-12-08/NEXT_SOURCE_TASK.md)
keeps the exact final charge, the full endpoint hypotheses, and the
stronger quantifiers of an optional first-overweight assertion separate.

The three primary suites passed **97,946 exact controls** (10,322 arithmetic,
19,776 dynamics, 67,848 strategy), with **236 separate independent review
controls**. The aggregate verifies all 900 prior report source hashes and
49 frozen parent-component files. No historical-suite or Lean replay,
nonbase full source, external peer review or universal proof is claimed.
Complete statements and ordinary proofs, not finite sampling, establish
the uniform results. See the component's provenance, review and receipt.

That earlier stacked checkpoint proves the exact general-cutoff maximum
and its shared-phase compensation. At D=9 the resulting alternative
source target is `W_(<=9)<=2100m`, or `48 B_(<=9)<=m`, sufficient for
m>=658614 under the full retained strict-loss contract. This counts an
enlarged class and is not a pointwise weakening of the D7 premise.
The complete-word envelope has 130 internal and at most 910 complete
words when the next crossing is guarded. The source bound is still open.
The two new primary suites pass **42,842** exact controls, with **17,393**
separate independent review controls and 25 review hash bindings.
The endpoint-filter note attributes its extrema to inherited proofs and
proves a lower bound on the direct late-word cofactor height after heavy
charge. It supplies no source-count upper bound.
The 22-file mathematical component is frozen and remotely verified at
**77de963bcc4f64dda544eea515426620cfcf52a3**. This checkpoint also integrates
both continuations into the **443-page report**, Sections 10–11, pp. 108–121.
Its 948 source hashes and 368 cited URLs are pinned to that frozen commit.
All 1,353 preceding labels, 392 statements and 371 proof environments
are preserved; all 14 new chapter pages and 28 selected pages were
directly inspected. The report receipt records the exact scope.
Other bands, totals, parameter classes and universal coverage remain open.

## Preserved publication and recovery record

The preceding published report snapshot is the **430-page report** integrated
at **6dd2c79f97bd6cc985b8e41a6120b04640120529**. It pins 900 source files.
The bounded-entry component is frozen at
**ce24e17e00c842717728ec060a246727d5655d84**, the changing-slack component
at **29954f07112df5041d64955940ec773968b32b8e**, and the earlier terminal-depth
component at **a0651647de500d94d3e80614b4aecd3d93949fcf**.
All are now on main. Its metadata is archived byte for byte; the new
443-page edition above adds the two current continuations.

The [recovery record](research_directions/changing-slack-renewals-2026-12-08/RECOVERY.md)
preserves the earlier lost workspace's scope and reconstruction limits.
Unpublished local commit `61b44857` and its report were not recovered;
old lost receipts and failed image reads are not current verification.
The latest fetch of main succeeded. The deleted old integration branch
was the cause of a failed request for that particular remote ref.

## Preserved bounded-entry checkpoint and its earlier source target

Read the [new component](research_directions/bounded-entry-carry-2026-12-08/README.md),
its [provenance](research_directions/bounded-entry-carry-2026-12-08/PROVENANCE.md),
[review](research_directions/bounded-entry-carry-2026-12-08/REVIEW.md),
and [next source target](research_directions/bounded-entry-carry-2026-12-08/NEXT_SOURCE_TARGET.md).
All 24 component files are frozen at ce24e17; do not edit them in place.

For the original charged blocks with terminal levels zero through five,
let W_(<=D) restrict the six terminal weights to anchors with slack at
most D. Let V=U_q-S_p-d. The proved upper ledger is

    Delta_e <= (211/19440)*(d+1) + W_(<=D)/311040
               + rho_D*V - 1/(3Gamma_p),
    rho_D = [869/9720 + 1/(3*2^(D+1))]/D, D>=7,
    V < 249m/340 - 122/5.

The price bounds actual carry excess; it is not a bound on the old fixed
weights. At D=7, rho_7=28213/2177280. The sufficient source target

    W_(<=7)<=512m

would contradict the retained feasible strict-loss lower bound for
m>=2048785. The stronger count `196 B_(<=7)<=m` suffices. Every nonbase
parameter exceeds the threshold. **Neither source premise is proved.**
Full feasibility, critical total and endpoint conditions are required
when applying the strict-loss contradiction. A guarded prefix alone
asserts none of those future conditions.

The bounded-entry internal vocabulary has at most 64 words, or 448
complete words with the following guard. The short-cluster free-phase
envelope has exactly 297 words, with entry slack at most six after its
first block. Neither vocabulary bounds long concatenations. The specified
full-strip CRT capacity estimate needs height-scale windows; it does not
bound actual occupancy from below or exclude finer source arithmetic.

The marked formal family preserves the real band, short residence and
many expensive renewals. An exponential subfamily has globally distinct
specified long past words. Its triangular collision proof handles
arbitrary overlap exactly. There is no actual-source or complete
CRT/location realization theorem for these formal words.

### Next positive source implication

At a shallow anchor, K=S_a-51>=3^r-36, and the actual canonical inverse
parameter residue is j. Put h=bit_length(j), so K>h for nonbase j.
For the next target, let C_t sum weights only for bounded-entry original
blocks whose complete crossing occurs by t<=q, and T=512m-100304.
At the first overweight prefix W, C_(t-1)<=T<C_t, seek the implication

    J(W) == j mod 2^h  =>  J(W)>=2^h.

This is **unproved and potentially stronger than the needed budget**.
If proved, actual J(W)=j would contradict it; then C_q<=T and the one
omitted final block costs at most 100304, giving W_(<=7)<=512m. This
reduction needs no guard at q+1. Its complete word modulus includes
terminal oddness. The note supplies the exact quantifiers and proof.

The two-entry inverse refinement currently re-expresses the existing
terminal-odd affine congruence. The at-most-fourteen new inverse bits
per complete charged block do not limit the number of zero refinements.
Do not multiply dependent prefix refinements as independent frequencies.

A separate exact base-source spot calculation, independently reproduced
by the lead, shows why a generic local two-entry forcing assertion would
be false. For r=4,j=0,L=163 the guarded charged renewals are

| Anchors | Complete word | Entry slack | Terminal weight | Inverse precision |
|---|---|---:|---:|---|
| 207 to 209 | (2,3) | 4 | 20652 | 364 to 369 |
| 209 to 212 | (1,1,1) | 2 | 44592 | 369 to 372 |
| 212 to 214 | (4,2) | 4 | 58048 | 372 to 378 |

The canonical inverse remains zero throughout. Exact stopping, guards
and terminal-odd affine congruences were checked. This does not refute
the proposed **nonbase first-overweight** assertion. It is an independent
spot control, not an addition to the three-suite assertion total.

### Verification and continuation ownership

The new aggregate passed **228,481** fresh assertions (140,273 arithmetic,
41,676 dynamics and 46,532 strategy), with 22 independent-review hash
bindings. It preserves 876 prior report sources and the 25-file parent
component. The updated [430-page report](research_report/README.md)
integrates the new work in Section 9, pp. 98–108; its manifest pins 900
sources at ce24e17. Earlier statements and proof environments remain
unchanged. No historical suite, Lean replay or nonbase full trajectory
is claimed.

PR #35 is now merged. Its source files and verification receipts remain
frozen; the current stack and new component above supersede its earlier
branch-continuation instructions. Historical mathematical statements
retain their original scope and conditional targets.

## Preserved changing-slack reconstruction


Read the [changing-slack component](research_directions/changing-slack-renewals-2026-12-08/README.md),
its [provenance](research_directions/changing-slack-renewals-2026-12-08/PROVENANCE.md)
and [review](research_directions/changing-slack-renewals-2026-12-08/REVIEW.md).
The 25 files are frozen at 29954f0; subsequent work must not edit them.

An actual arbitrary-phase mechanical word confined to levels sigma and
sigma+1 has at most 2k+1 visits, where k=ceil(12(L+sigma+1)/19).
A single combined strip and the factor dictionary prove this. Arbitrary
two-level words need not be mechanical. The full switching-tail formal
construction reaches the real central band with many expensive renewals,
but its long mechanical tail cannot be actual for L>=900.

The exact prehistory Q=(1^(L-1),2,3,3) from N to z supplies the long past
windows at every selected endpoint. All expensive terminal windows share
one injective dictionary. Exact past/future CRT conditions, including
terminal oddness, supply a weighted cover target. Its source-dependent
capacity is not proved. Compatible nested prefix constraints combine at
maximum precision; overlapping windows cannot be treated independently.

The closure theorem states exactly what exhaustive smaller-source
certificates would imply by strong induction. A formal all-one continuation
has tiny carry but no coefficient crossing, so the upper-bound task alone
does not complete universal convergence.

The three reconstructed suites passed **147,643** fresh exact assertions
(51,811 renewal; 91,440 arithmetic; 4,392 strategy), with independent
internal reviews. The [preserved 418-page edition](research_report/history/README-2026-12-08-changing-slack.md)
integrated this component and the published terminal-depth ledger in
Section 8, pp. 88–98. It pins 876 source files, preserves all earlier
statements and proofs, and records direct inspection of 24 final pages.
No lost verification receipt is reused; no historical suite or Lean replay
is claimed.

The bounded-entry continuation described above is now frozen and
integrated into the current report. The 418-page edition described here
is preserved at e5fdc6e with its exact metadata; it is not the current PDF.

### Preserved terminal-depth ledger

Read the [terminal-depth component](research_directions/renewal-depth-budget-2026-12-08/README.md),
its [proof](research_directions/renewal-depth-budget-2026-12-08/TERMINAL_DEPTH_BUDGET.md),
[provenance](research_directions/renewal-depth-budget-2026-12-08/PROVENANCE.md),
and [internal review](research_directions/renewal-depth-budget-2026-12-08/ARITHMETIC_REVIEW.md).
It refines the unchanged post-stopping renewal partition.

Let lambda=211/19440. For each block a,...,c=b-1, put
ell=c-a, u=U_a-S_c, and E={blocks:ell<=3 and u+ell<=4}; B_*=|E|.
Let R_sigma count blocks in E whose terminal level is sigma, for
sigma=0,...,5. Set

    w=(100304,79648,58048,44592,20652,12821),
    W=sum_(sigma=0..5) w_sigma*R_sigma.

The original carry now has the proved upper ledger

    Delta_e <= [3376*(d+1)+W]/311040 - 1/(3Gamma_p).

Every block outside E is cheap, and the formerly charged terminal
level-six blocks are cheap as well. The original coefficient and
incoming carry are never reset. The sufficient target

    W <= 2652m-3376

would imply Delta_e<m/60. **This source budget is unproved.**

A more permissive count already suffices for the retained contradiction:

    29*B_* <= m  and  m>=356538

are inconsistent with the necessary strict-loss lower bound. Every
nonbase certified parameter meets this size threshold (r>=12 already
gives m>=2258610). This direct comparison need not prove Delta_e<=m/60.
The base remains covered by its separately recorded descent. **The
prescribed-source bound on B_* is still unproved.**

The published terminal-depth checkpoint passed 23,028 exact finite
assertions with independent internal review. Its receipt is preserved;
that suite was not rerun during reconstruction.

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

## Preserved post-stopping results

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

## Preserved post-stopping verification and repository state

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
