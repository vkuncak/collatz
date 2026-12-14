# How much can the added ones matter between visits?

[Guide](README.md) · [Proof and examples](../research_directions/landing-period-2026-12-13/SHARP.md)
· [Two billion-scale thresholds](../research_report/return_charge.md)

Suppose we start in $S=20\bmod27$ and take the shortcut $T$ until
the next visit. Let $x,y$ be the endpoints, $t$ the number of
steps and $q$ the number of odd inputs. Ignoring the added ones
would predict the endpoint $3^q x/2^t$. What fraction of $y$
comes from the part this prediction misses?

## An answer in terms of the smallest input

If $m$ is the minimum, the missing fraction is strictly less than
$2/(m+1)$. For example, if every value is at least a million,
the multiplier prediction misses less than two parts per million
of the final value. This bound holds for arbitrarily long first
returns. We can even use the minimum taken only up to the start of
a climb at residue 26.

The proof keeps track of a particular earlier value $w$. Sometimes
we need to change it. If the next step would make the error estimate
fail, the residue tells us it is an even step, and a second estimate
lets us set $w$ to its output. Once the long climb begins, $w$ stays
fixed. One of the savings is easy to see. On an odd run, the shifted
value $z+1$ grows exactly by $3/2$ per step. The following fall turns
this into $Tz+1/2$. That half unit is already enough to pay for one
last odd step. Charging for the two pieces separately loses this
cancellation.

## A family that comes arbitrarily close

Begin with 11,090. One fall gives 5,545, one rise and one fall
give 4,159, then six rises and two falls bring us to 11,846.
These are 11 steps, with no visit to the section between the two
endpoints. The minimum is 4,159.

Replace that single rise-fall pair by $n$ such pairs and use
$2n+4$ rises for the last climb. The resulting word is
$0(10)^n1^{2n+4}00$. [One linear congruence](../lean/Collatz/AnchorSharp.lean)
selects the starting number. Multiply the missing fraction by
$m+1$. For this family it is at least $2(1-(3/4)^n)$.

| $n$ | Steps | Normalized fraction |
|---:|---:|---:|
| 1 | 11 | 1.16223303 |
| 10 | 47 | 1.94362708 |
| 50 | 207 | 1.99999943 |

Thus the constant two is sharp. Even requiring the entire path
to lie above a chosen threshold cannot reduce it.

## Why this matters for cycles

A return has a logarithmic correction
$L=\ln(2^t y/(3^q x))$. It is less than $2/(m-1)$ if $m>1$,
again with sharp coefficient two. Around a cycle the endpoint
ratios cancel. Thus a cycle with minimum at least $2^{71}$
and fewer than 539,722,056,247 shortcut steps would require
**at least 1,060,710,159 visits**. More generally there is a
[tradeoff](../research_report/return_charge.md) between the two
counts. If we drop the restriction on the number of shortcut
steps the [bound of 96](cycle_bound.md) addresses a different,
harder problem.

**Open question** Can two successive first returns both be near
the sharp bound when we use the smaller of their two minima in
both estimates?
