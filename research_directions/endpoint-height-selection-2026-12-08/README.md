# Full endpoint carry and arithmetic height selection

Date: 8 December 2026. Based on the published head of merged
[PR #39](https://github.com/vkuncak/collatz/pull/39),
`e4ab65c2c398290a80af00d5bc20d95e92cc721f`.

**Project priority after this completed checkpoint:** the user's later
steering makes smaller-source mergers within `20 mod 27` the main search
and pauses further endpoint-lattice optimization. The mathematical
selection target below is preserved as a conditional interface, not as
the current main work assignment. The next integrated report will include
this completed component alongside that sufficient-set continuation.

**The new positive result is a more permissive conditional source
criterion on the full preterminal interval.** Expose the original visits
\(p,\ldots,n-1\), with the same source, target, clock and full incoming
cofactor. If \(\mathcal W^\star\) sums all six original terminal charges
on that interval, then

\[
e_n-e_p\le\frac{211}{19440}m+\frac{\mathcal W^\star}{311040}.
\]

The unchanged actual critical central-band endpoint requires

\[
e_n-e_p>\frac{7159m-603159}{90000}.
\]

Consequently either of the following source estimates would exclude
the full retained survivor case:

\[
\boxed{\mathcal W^\star\le21000m\quad(m\ge5704),}
\qquad
\boxed{5\mathcal B^\star\le m\quad(m\ge1598).}
\]

The weight and count estimates themselves remain **unproved**.
Every nonbase prescribed parameter exceeds the thresholds; the base
retains its separate actual descent. These are conditional criteria
for this endpoint case, not a proof of universal Collatz convergence.

## What changes and what is proved

| Result | Proved conclusion | Essential qualification |
|---|---|---|
| [Full exposure](dynamics/FULL_EXPOSURE_BUDGET.md) | The inherited local ledger applies to all \(m\) visits before the declared endpoint, yielding the \(21000m\) and one-in-five sufficient targets. | Actual survival through \(n\) supplies the longer guards. The new charge interval is distinct from the old cut \(q\). |
| [Optional entry cutoff](dynamics/FULL_EXPOSURE_BUDGET.md) | On that same new interval, cutoff-nine weight \(19500m\), or count \(m/6\), is also sufficient at its stated thresholds. | This is a different charged class; its source estimate is also open. |
| [Terminal anchors](NEXT_SOURCE_STEP.md) | A heavy full-interval weight supplies many terminals of slack at most five. Fifteen guarded steps from an eligible terminal contain a valuation one; many anchors are also later than \(L/3\). | Uses the original last truncated charge once, without a guard at \(n+1\). More anchors are not independent congruence trials. |
| [Endpoint precision](arithmetic/ENDPOINT_PRECISION_AND_HEIGHT.md) | The full actual critical endpoint extends the congruence precision to \(P_n=U_n+8\), by more than \(L/2\) bits. The same explicit arithmetic rejection constant applies. | A guard through the earlier cut alone does not give the actual terminal relation. |
| [Endpoint lifts and reduced height](arithmetic/ENDPOINT_PRECISION_AND_HEIGHT.md) | The endpoint label changes an integer lift in the terminal-row/vertical span. After odd reduction, three selected endpoints can represent any primitive odd congruence pair. | No coefficient bound or small-pair existence follows. Single terminal rows and accurate recenterings have large reduced height. |
| [Candidate carry and ratios](strategy/CENTRAL_BAND_CANDIDATE_HEIGHT.md) | The central band is an exact carry corridor. Distinct odd candidate cofactors have reduced coordinates exceeding \(2^{P_n}\), despite real ratios below two. | Candidates are alternative labels, not simultaneous actual rows or proven attainable endpoints. |
| [Late-anchor nonvanishing](NEXT_SOURCE_STEP.md) | The ordinary pigeonhole vector at a selected late anchor has nonzero source expression even at full terminal precision. | Its generic height and parity effects do not meet the tiny-height arithmetic target. |

The main new comparison comes from using the already declared full
endpoint. It does not alter the original \(q=p+\lfloor3m/4\rfloor\)
weights or their frozen \(2100m\) cutoff-nine theorem. When the exposure
is enlarged, the old final truncated block can extend and change its
charge. The new weight is therefore not defined as an old weight plus
a separate tail.

## Exact source scope

Retain
\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
z=(3^{L+2}+13)/128,\quad N=2^L-1.
\]
The shortcut clock starts at \(2z\), and odd checkpoint \(y_i\) has
time \(1+S_i\). The full cofactor begins at \(C_0=13\), the certified
prefix has \(p=16,S_p=51\), and \(n=\lfloor17L/8\rfloor,m=n-p\).
The original target is \(N\), and all original feasibility, survival,
critical-total and central-band hypotheses remain explicit.

The actual \(r=4\) trajectory is used only for manageable controls and
its separately established descent. Alternative endpoint labels and
formal positive valuation words are identified as such. No full
nonbase source or trajectory is evaluated.

## Next source task

[The precise next implication](NEXT_SOURCE_STEP.md) is to prove one of
the full-interval source bounds, or construct a sufficiently small odd
pair from every heavier actual survivor. The exact ordered word,
incoming cofactor, prescribed parameter, endpoint and charge partition
must belong to the same trajectory. The new interval and height
diagnoses do not provide that implication.

The full exposure makes a less restrictive numerical allowance
available, but it counts a longer interval and, in the principal
criterion, includes every original charged block. No pointwise
implication between old and new source premises is claimed.
Other endpoint bands, other totals, other source families, actual
coefficient crossing and universal coverage remain open.

## Proof and verification

Complete ordinary proofs appear in the linked notes. Focused exact
controls and independent internal reviews are recorded in
[REVIEW.md](REVIEW.md), [PROVENANCE.md](PROVENANCE.md) and
[validation.json](validation.json). The controls check algebra, thresholds,
indexing, height and scope boundaries; they do not prove uniform source
behavior.

Run the current aggregate from the repository root:

```sh
python research_directions/endpoint-height-selection-2026-12-08/validate.py
```

The aggregate preserves all 1,010 preceding report source hashes and
the 30 frozen parent-component files. It does not rerun historical
research suites or Lean, and it claims no external peer review. The
component is frozen before its report integration and source citations.

