# Exact acceleration

[Shifted.lean](../../lean/Collatz/Shifted.lean) proves the [run formulas](RUN.md),
the drop of three in the binary valuation, strict growth at each
guarded position, and the least-failure transfer. The decomposition
using both primes in the written note explains the choice of coordinate.
Only the binary part is needed in the Lean termination proof.

## The general construction

[Accelerate.lean](../../lean/Collatz/Accelerate.lean) takes a map $f$
on the naturals fixing zero, a decidable guard $G$ and a natural
rank strictly decreasing on guarded edges. Thus zero is unguarded.
Define $P(k)$ by iterating $f$ until the first unguarded input,
allowing time zero, and $D(k)=P(f(k))$. The rank bounds the number
of iterations in $P$. These are executable functions.

Reaching zero agrees for $D$ and $f$ from the same input. More
precisely, count the unguarded states of the $f$-trajectory in
$[0,t)$ by $c(k,t)$. Then
$$
 D^{c(k,t)}(P(k))=P(f^t(k)).
$$
Induct over $t$, using $P(f(k))=P(k)$ at guarded inputs.
Conversely, every step of $D$ uses a positive number of original
steps with exactly the intermediate guarded states skipped.
Consequently an $f$-cycle of least period $t$ projects to a $D$-cycle
at $P(k)$ of **least period exactly $c(k,t)$**. This is positive
by rank descent. A shorter return would follow fewer unguarded
visits than one circuit from $P(k)$, impossible since $P(k)$ is
on the same cycle. See `simulate`, `sample`, `project_period` and
`project_least_period`. No absolute period bound follows.

## Instantiation for each compressed map

In [SkipShift.lean](../../lean/Collatz/SkipShift.lean), $f$ is either
compressed map in [the first note](RUN.md), and
$G(j)$ says $12288\mid j+45$. The functions `compress` and
`compressH` use the rank $\nu_2(j+45)$, with the following exact skip.

$$P(B(8^r u))=B(9^r u),\quad 8\nmid u.$$

Exactly $r$ edges are consumed. For $D$ the same formula applies
once the first edge of $f$ has been taken. The Lean theorem
`conjecture_iff` reduces the full conjecture to convergence for
`compressH.step` on the unguarded part of $H$. Theorems `cycles` and
`cyclesH` give the two equivalences for existence of positive cycles
with $F$. These don't identify the starting point of a projected
cycle with a skipped point, or count shortcut time in compressed steps.

## Assessment

This removes an unbounded family with no residue enumeration. The
argument only controls the time spent inside the guard. Test whether
growth can persist entirely outside it before looking for additional
guards of the same form.

Run `lake build Collatz.SkipShift` in `lean/` with the pinned toolchain.
