# How many high points survive local comparisons?

[Guide](../../guide/isolated_peaks.md) · [Report and proof](../../research_report/isolated_peaks.md) ·
[Lean test](../../lean/Collatz/PeakValues.lean) · [Mathlib checks](../../lean-mathlib/README.md#distinct-isolated-heights)

## Distinct isolated heights

The preceding [comparison of neighbors](../power-clocks-2026-12-14/README.md)
bounds a sum over starts. It leaves the multiplicities open. We
restrict to a range of heights and inject a subset of the witnesses
into pairs consisting of the value and the rise count modulo three.
The resulting theorem for distinct heights recovers the full entropy
rate of this band for **any fixed** comparison radius and factor.
The comparison concerns the shortcut map at a single time $n$ for
starts $0\le x<2^n$. No replacement of a start or time is used.

## Reproduce the small examples [NoLean]

From this directory run

```sh
python3 -I -S peaks.py | diff -u peaks.txt -
```

[The script](peaks.py) checks the two moment identities and computes
[the table](peaks.txt) by integer arithmetic for square times, so even
the real height band can be checked exactly. `witnesses` counts starts
passing the Lean test. `list` counts different values and `band` counts
different values satisfying the wider height test. `tagged` counts
witnesses with correction at most the chosen radius, and checks
injectivity into pairs. The proof uses a larger radius of $r+100$
and caps the correction at 100. The last column is the sum of squares
over the list, divided by $10^n$. Radius zero makes the comparison
vacuous. Cases with no room for a whole window are skipped.

The tests illustrate the theorem. They do not determine when its
eventual lower bounds start holding. The core Lean examples at times
four and five and the two growth theorems have separate proofs.

## Reassessment

A positive contribution to the sum of squares and the height band
together control the exponential rate. Optimizing the retained
fraction cannot improve that rate. Return to the maximum $3^t-1$
on the same interval. Can we produce a value within a fixed factor
of it which dominates an entire **growing** neighborhood, at every
sufficiently large time? This asks for one witness on a higher
scale. Obtaining exponentially many distinct values in a growing
window at the previous scale remains a different question.
