# A sharp correction estimate and a period versus visits tradeoff

[Guide](../guide/return_charge.md) · [Full proof and replay](../research_directions/landing-period-2026-12-13/SHARP.md)
· [Earlier estimate](cycle_bound.md)

On a shortcut path of length $t>0$ from a unit $x\bmod3$ to
$y$ with $q$ odd inputs and no interior visit to $20\bmod27$,
write $B=2^t y$ and $Q=3^q x$. There is a cut at an input $w$
before any step staying at residue 26 such that $B(w-1)<Q(w+1)$.
For a lower bound $m>1$ on all possible cut values,
$$
    (m+1)(1-Q/B)<2,\qquad (m-1)\ln(B/Q)<2.
$$
The second inequality sharpens the earlier $3.5/m$ for $m\ge3$.
The cut location is retained in the new proof. Any loop steps
assigned to the section are still ahead when one restarts there.

The family $0(10)^n1^{2n+4}00$ realizes first returns starting
at $2(1+4^n c)$ with $c=9\bmod27$ and
$3^n c+2=2^{2n+4}\bmod2^{2n+6}$. Its minimum $m=1+3^n c$
goes to infinity and both normalized expressions tend to two.
The family rules out an improvement of either coefficient by a
uniform argument on one return at a time.

For a closed path with minimum $x>32$ and $x\ge M>1$,
length $P$, odd count $O$ and $J$ visits, add the logarithms
over the successive first returns. Then
$$
                 (M-1)(P\ln2-O\ln3)<2J.
$$
In particular if $M=2^{71}$ then either $P\ge539722056247$
or $J\ge1060710159$. The stricter cutoff $P<217976794617$
forces $J\ge6504637029$, though that range is already excluded
given [Hercher's odd-count bound](inverse_word.md#closed-paths).
These implications involve no assumption about a verified
initial interval. Applying them to every nontrivial cycle uses
[Bařina’s verification](https://doi.org/10.1007/s11227-025-07337-0).
There is no general upper bound on $P$.

[Anchor](../lean/Collatz/Anchor.lean) proves the integer comparisons
and [AnchorSharp](../lean/Collatz/AnchorSharp.lean) the construction
and rational sharpness. [LogCut](../lean-mathlib/CollatzAnalysis/LogCut.lean)
proves logarithmic sharpness for all real coefficients.
[ShortLap](../lean-mathlib/CollatzAnalysis/ShortLap.lean)
uses two rational comparisons to prove the numerical alternatives.
[Core](../lean/anchor_verification.txt) and [Mathlib](../lean-mathlib/log_cut_verification.txt)
axiom checks and kernel replay cover all four modules.
The global [proof for unrestricted periods](cycle_bound.md)
has additional computational inputs.
