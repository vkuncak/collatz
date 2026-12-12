# A smaller recurrent target inside the adaptive landing set

The [image argument](IMAGES.md) counts common-time endpoints. Here
we turn its short version (1) into **actual mandatory visits**, with
one decidable test and a logarithmic waiting bound. The extra
restriction has an ordinary proof. It uses the
[Lean theorem of #53](../../lean/Collatz/Sparse.lean).

Use $\theta=H_2(\log_3 2)$ and $p=\theta-10^{-10}$ as in that argument.

**Theorem.** There is an explicit decidable $\mathcal J\subseteq\mathcal A$
such that

$$
 \#(\mathcal J\cap[0,H])=O(H^{\theta-9\cdot10^{-11}}).
$$

Every positive shortcut trajectory starting at $x$ reaches 1 or
some $27k+20$ with $k\in\mathcal J$ in a strictly positive number
of steps $O(1+\log x)$. Every $F$-orbit avoiding 0 therefore visits
$\mathcal J$ infinitely often. Testing convergence only there is
equivalent to Collatz. The counting estimate is for **initial
intervals**. The separate merger sieve in the [image theorem](IMAGES.md)
has a uniform count on translated intervals.

## A finite rule

For a seed $x\ge2$ let $s=\lceil\log_4 x\rceil$,
$b=\lfloor s/10^{11}\rfloor$. These are integer tests, with
$4^{s-1}<x\le4^s$. Use the following rule.

1. Run $3s$ shortcut steps. Stop on 1. Discard the seed if any
   value $w$ in these steps satisfies $2^b w<x$.
2. From $T^{3s}x$ take the first **strictly later** visit to 1 or
   to $z=27k+20$ with $k\in\mathcal A$. The theorem of #53 ensures
   termination. Stop on 1. Keep $k$ only if $2^b z\ge x$.

Define $\mathcal J$ as the union of the kept outputs. For a proposed
index $k$ only finitely many seeds need checking. Indeed an accepted
output at height $z$ has
$2^{(2-10^{-11})s-2}<z$.
One can stop enumerating shells as soon as
$4^{s-1}\ge2^{b}z$, since $4^{s-1}/2^b$ increases strictly.
The [implementation](recurrent.py) uses the same constant and also
computes the first positive return on $\mathcal J\cup\{0\}$.

## Why the count improves

On a seed passing step 1, every input of this short segment is at
least $x2^{-b}$. At all $t\le3s$ the ratio between the actual
multiplier and $3^{o_t}/2^t$ is at most

$$
 (1+2^b/(3x))^{3s}\le\exp(s2^b/x)<2
$$

for large $s$. Hence $3^{\Delta_t}\ge2^{-b-1}$ and
$\Delta_t\ge-\rho(b+1)\ge-10^{-10}s$. The seed is not low in
the sense of (1). There are $O(4^{ps})$ distinct values after
$s$ steps among these seeds. At this scale the remaining $2s$
steps and the next adaptive visit depend only on this intermediate
value. The last guard can only discard outputs. The same bound
therefore holds for distinct kept indices.

For $k\le H$ use $z\le27H+20$ and the shell bound above. Summing a
geometric series gives $O((1+H)^{2p/(2-10^{-11})})$.
Since $p<1$ the exponent is less than $\theta-9\cdot10^{-11}$.
The implied constant inherits the ineffective threshold in the
two-sided estimate. Membership itself uses no such threshold.

## Why the wait is logarithmic

Follow the seed rule on the actual orbit. If a guard fails, restart
at that very value $w$, so $w<2^{-b}x$. No clock goes backwards.
If a visit is accepted it belongs to $\mathcal J$ by construction.
One attempt costs $O(s)$ shortcut steps since a step at most doubles
the state and the existing adaptive return costs at most a constant
times the bit length. For $s\ge2\cdot10^{11}$ a restart reduces
$\log_2 x$ by at least $s/(2\cdot10^{11})$, a fixed fraction of
$\log_2 x$. The costs sum geometrically in that range. At smaller
scales every restart strictly lowers the positive integer, so the
remaining cost has an absolute finite upper bound. This gives the
asymptotic wait, with deliberately impractical constants. For $x=1$
the next visit to 1 takes two steps.

Applying this claim to every tail proves recurrence. It bounds
shortcut time only. Testing membership by enumeration can be far
more expensive. A smaller set of mandatory visits gives no descent
between successive visits.
