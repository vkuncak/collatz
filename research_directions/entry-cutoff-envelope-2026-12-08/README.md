# General entry cutoffs and the exact remaining source task

Date: 8 December 2026. Parent: **d47c63095e608ea2668aef52ec867f17a90574c1**,
published in [PR #36](https://github.com/vkuncak/collatz/pull/36).
This checkpoint is stacked directly on that published head.

The first-block carry argument now has an exact optimization at every
integer cutoff `7<=D<delta_p`. At depth nine, keeping the common fractional
phase gives the alternative sufficient source condition

\[
\boxed{\mathcal W_{\le9}\le2100m},\qquad
\text{or sufficiently}\qquad\boxed{48B_{\le9}\le m}.
\]

Under the complete retained feasible strict-loss hypotheses, this excludes
every failure with `m>=658614`; all nonbase prescribed parameters exceed
that threshold. **Neither source condition is proved.** Depth nine includes
more charged anchors than depth seven, so this is an alternative tradeoff,
not a pointwise weakening of the parent's `1500m` condition.

## Proved results and exact scope

| Result | Conclusion | Limit |
|---|---|---|
| [General-cutoff envelope](CUTOFF_ENVELOPE.md) | The remaining first-block scalar maximum occurs at internal length one or at the full initial slack. Its optimizer changes at cutoff nine. | The scalar maximum is exact; attainment by a full source trajectory is not asserted. |
| Common-phase compensation | For D>=9, the shared fractional phase gives `Delta_e <= [lambda+rho_D(kappa-1)]d + W_(<=D)/311040 + 1/9+rho_D-lambda`. | This remains a formal carry theorem; it does not constrain the source count. |
| Depth-nine contradiction target | The weighted 2100m premise, or the count m/48, suffices at the stated threshold. | All actual feasibility, critical-total and central-endpoint hypotheses remain required. |
| [Exact source data and endpoint scope](arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md) | At most 130 internal and 910 complete words, when the crossing is guarded; total at most 16, with the parent's explicit inverse formula. The exact last charge can be retained. | Local vocabularies and inverse lifts do not count their successive occurrences. The unguarded final crossing is separate. |
| Inherited endpoint filter | Attained formal suffix extrema give a necessary interval filter on the full incoming actual state. | An admissible odd integer in that interval need not be attained by any suffix. The extrema are an application of earlier results, not a new extremal theorem. |
| Charge and cofactor height | Enough completed charge forces large incoming normalized carry. Every direct short-word rational target then has logarithmic height at least linear in the accumulated valuation total. | This identifies the height cost in a proposed late-prefix logarithmic-form argument. It supplies no upper bound on charge and rules out no different elimination method. |

Put `c_D=rho_D-lambda` and `A_l=(2/3)(2^(-l)-3^(-l))`. The general ledger is

\[
\Delta e\le\lambda d+\rho_D(\mathcal V-\delta_p)
+\frac{\mathcal W_{\le D}}{311040}
+\max\{f_p/9+c_D,\ f_pA_{\delta_p}+c_D\delta_p\}.
\]

At D>=9 the first alternative is maximal. The identity
`V-delta_p=(kappa-1)d+theta_p-theta_q` keeps the entry phase tied to
`f_p=2^(-theta_p)`; convexity gives the stated phase compensation.
The source, original target, clock, partition, six weights, and all incoming
coefficients are unchanged. No guard at q+1 is inferred.

## The next positive source theorem

The needed budget may be restricted to actual q-prefixes **whose actual
continuations satisfy the full retained endpoint contract**. Such a proof
can use that future information. The exact final-charge identity is

\[
\mathcal W_{\le9}=\mathfrak C_q^{(9)}+w_{\rm tail}^{(9)}.
\]

Thus the failure class to exclude has
`mathfrak C_q^(9)>2100m-w_tail^(9)`. A maximum-weight reserve or an assertion
about every earlier overweight prefix is stronger than needed.

The current arithmetic route must relate the actual zero inverse lifts to
accumulated charge while preserving the whole incoming cofactor. The new
height lemma shows why one cannot simply reuse the fixed early-prefix
logarithmic height at late entries. A multi-entry elimination would need
an exact integer identity and a bound on the remaining height after
reduction. That is an open proof task, not an identity assumed here.

Even a successful retained source-family contradiction leaves other bands,
totals, parameters, actual crossing and universal certificate coverage as
separate obligations. The Collatz conjecture is not proved by this checkpoint.

## Verification and report integration

The [cutoff checker](verify_general_cutoff.py) passes **36,873 exact
controls**. Its [receipt](cutoff_validation.json) separates formal profiles,
selected actual base cuts and negative endpoint controls. The arithmetic
note adds **5,969** primary controls, giving **42,842** for this component.
Independent review adds **17,393** separately reported controls (12,037
cutoff and 5,356 arithmetic), with 25 input-hash bindings.
Complete ordinary proofs establish the uniform claims. Counts of separate
review controls and canonical reruns are kept distinct in the
[aggregate receipt](validation.json).

Run from the repository root:

    python research_directions/entry-cutoff-envelope-2026-12-08/validate.py

See [provenance](PROVENANCE.md), [review](REVIEW.md), and the
[report README](../../research_report/README.md) for the actual compiled
edition and its inspection scope. This mathematical component is frozen
before report integration. No historical-suite or Lean replay, full
nonbase trajectory, or external peer review is claimed.
