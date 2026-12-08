# Independent review: post-stopping precision

Date: 2026-12-08. Reviewer: the source-arithmetic agent, independently of the
precision author.

Baseline: `4a8096f4d986e6d04879616b3adec24a1005d384`.

**Status: passed after the finite-cap utility correction described below.**
This review covers the complete ordinary proofs in
[POST_STOPPING_PRECISION.md](../precision/POST_STOPPING_PRECISION.md), their
[report transcription](../precision/report_fragment.tex), and the complete
[verification driver](../precision/verify_post_stopping_precision.py). The
[author receipt](../precision/validation.json) records **1,432 assertions**;
their category sum agrees, and all **seven dependency bindings** match the
reviewed files. The reviewer did not rerun the complete primary suite. The
small direct regressions below were run separately and are not added to that
suite's assertion total.

## Mathematical checks

1. **Original normalization and stopping indices.** For a relative budget
   \(B\), the completed word has total at most \(B\), and the first omitted
   valuation crosses that budget. Its completed-word coefficient \(A_B\)
   gives exactly
   \[
   e_{\tau_B}-e_{p+1}=A_B/\Gamma_p.
   \]
   This includes the increments at the completed checkpoints and excludes
   the increment at the unresolved crossing checkpoint. The source residue
   includes the terminal oddness bit. Neither a new target nor a reset value
   of \(\Gamma\) is introduced.

2. **Sharp refinement bound.** If a larger budget \(B'\) completes \(k\)
   further valuations after an old word of length \(\ell\), positivity of the
   remaining valuations gives
   \[
   A_{B'}-A_B
   \le \frac{2^{B'-k+1}}{3^{\ell+1}}
        \left(1-\left(\frac23\right)^k\right)
   \le \frac{2^{B'}}{3^{\ell+2}}
   \quad(k\ge1).
   \]
   The second bound is attained at one newly completed valuation on an
   appropriate fixed word cylinder. The zero-extension case has zero cost.
   This is a deterministic bound for each compatible source residue; no
   density inference is used.

3. **Enlarged stopping budget.** For an integer \(0\le h\le\ell\), the choice
   \(R=\lfloor31h/53\rfloor+1\) follows from
   \(3^{53}>2^{84}\). Adding the old and newly bounded carry yields
   \[
   e_{\tau_R}-e_{p+1}<\frac89\,2^{-h}<2^{-h}.
   \]
   The entry values of all newly completed checkpoints satisfy the original
   guards. The proof that \(\tau_R<q\) uses the stated retained horizon and
   positive valuations, not a future critical-total assumption. The
   qualification
   \[
   \tau_R>\tau_0\quad\Longleftrightarrow\quad S_{\tau_0}-U_p\le R
   \]
   is essential and is present: a larger bit budget need not add a visit.

4. **Overshoot and terminal-bit precision.** The formulas for the next
   valuation, entry \(\Gamma\), and the minimum resolving extra bit count
   agree with the cumulative valuation clock. The exact counts of
   refinements with overshoot \(s\) are \(2^{k-s}\) for \(1\le s\le k\),
   with one unresolved residue among the \(2^k\) refinements. The statement
   concerns fixed cylinders. It is not a pointwise or moving-horizon
   distribution statement. The nested unresolved residue is correctly
   distinguished from an ordinary nonnegative source parameter.

5. **Exact-credit refinement.** The maximal safe budget
   \[
   B_*=\left\lfloor\log_2\!\bigl((T-A_B)3^{\ell_B+2}\bigr)\right\rfloor
   \]
   preserves the original total credit and yields original-scale guards
   for every newly completed checkpoint. The integer logarithm is evaluated
   exactly. If a maximal refinement adds no checkpoint, the word, coefficient,
   and next maximal budget remain unchanged, so that rule stops. A smaller
   clipped refinement is explicitly distinguished from a maximal one.
   Finite caps give termination but do not prove uniform progress to \(q\).

6. **Actual-source scope and clocks.** The full integer replay is only the
   accessible source \(r=4\). Checkpoint \(216\) is its first **odd
   checkpoint** below \(N\), at shortcut time \(1+S_{216}=436\) measured
   from \(H_r=2z\). Direct shortcut replay gives the first descent at time
   \(435\), when the state is \(2y_{216}\), with
   \(2y_{216}<N<4y_{216}\). The final note, report fragment, and receipt
   distinguish these events. No survivor conclusion is drawn beyond the
   guarded prefix. The reported 14-visit
   one-stage extension and 66-visit exact-credit extension are genuine base
   computations with the original normalization. Nonbase computations are
   finite fixed-budget modular records. The very large uniform extra-bit
   allowance is proved arithmetically without claiming that the corresponding
   nonbase residue or moving stopping word was computed.

The report fragment matches these formulas and qualifications. This review
does not supply the still missing uniform progress or total post-stopping
carry estimate, and it does not re-audit the deep external results behind
earlier frozen components.

## Driver review and resolved finding

The driver was read in full. The ordinary-integer word oracle is independent
of its modular source decoder; the fixed-cylinder controls check complete
finite refinement populations, sharp attaining words, and terminal oddness.
Fraction arithmetic and integer power comparisons preserve the strict and
nonstrict inequalities in the proof.

The reviewer found one finite-cap reporting bug in an earlier driver version.
A doubling search with declared extra-bit cap \(3\) queried only \(1,2\), then
reported that the crossing was unresolved at the cap. For \(j=6,B=0\), the
third extra bit resolves the next valuation, so the reported scope was too
strong. The final driver clips the last doubling step to the declared cap,
queries it, and records the largest queried precision in an unresolved
result. It includes both a resolving and a genuinely unresolved regression.
The proof and report fragment did not require a change.

The author additionally made the credit utility reject a cap smaller than
the initial decoded budget and a negative visit cut. Direct review checks
confirmed both input guards.

The following reproduction was executed from the repository root against
the final driver. It is retained as a review procedure, not a second primary
suite:

~~~python
from pathlib import Path
import importlib.util
import sys

sys.dont_write_bytecode = True
path = Path(
    "research_directions/post-stopping-carry-2026-12-08/precision/"
    "verify_post_stopping_precision.py"
)
spec = importlib.util.spec_from_file_location("post_stop_review", path)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

resolved = module.crossing_certificate(6, 0, 3)
assert resolved["positive_overshoot"] == 3
assert resolved["doubling_queries"] == [1, 2, 3]
assert module.OLD.decode_source(6, 2)["word"] == ()
assert module.OLD.decode_source(6, 3)["word"] == (3,)

unresolved = module.crossing_certificate(2, 0, 3)
assert unresolved["resolved"] is False
assert unresolved["largest_queried_extra_bits"] == 3
assert unresolved["doubling_queries"] == [1, 2, 3]

for cap, cut in ((64, 200), (100, -1)):
    try:
        module.credit_certificate(0, 65, 37, cap, cut)
    except ValueError:
        pass
    else:
        raise AssertionError(("invalid certificate input accepted", cap, cut))
~~~

The first record has exact overshoot \(3\) and queries \([1,2,3]\). The second
record remains unresolved after actually querying all \(3\) permitted bits.
The two invalid credit inputs are rejected.

The final review also checked the clarified base-clock evidence by separate
ordinary-integer replays of the odd map and the shortcut map, without calling
the author's replay function. They returned respectively checkpoint
\(216\), cumulative valuation \(435\), and first shortcut descent time
\(435\). The adjacent states satisfy \(2y_{216}<N<4y_{216}\), and the odd
checkpoint occurs one shortcut step later. This resolves the earlier wording
that called checkpoint \(216\) the first descent without specifying the odd
checkpoint clock. The carry formulas and certified stopping indices are
unchanged. The two focused author checks of this distinction are included in
the final total of \(1{,}432\), not counted again as a separate primary suite.

## Frozen bindings

The SHA-256 values below were recomputed from disk after the final utility
corrections and base-clock clarification. The receipt's category total and
all seven dependency hashes were also checked directly.

| Reviewed file in `precision/` | SHA-256 |
|---|---|
| `POST_STOPPING_PRECISION.md` | `00a99a92cf8ef7c30a0f1e3b652d52255a767ddbdc683ed48c204d4cec3cc230` |
| `report_fragment.tex` | `3e2d56795e99c955e168c326ea074aa4f5f63e10846169007246aab920b88d94` |
| `verify_post_stopping_precision.py` | `c1dc3a74b8cb09e3b8ef24b27456761d9f3604f0d5e139242ab44bb69ec51f79` |
| `validation.json` | `8ae8c0e27091804068463d3444615ff89393076e7e28b6bfdc16c4b091ad4bc1` |

This review is intentionally outside the precision suite's hash bindings,
so the review and author receipt do not form a hash cycle.

