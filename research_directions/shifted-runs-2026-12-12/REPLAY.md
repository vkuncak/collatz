# Arbitrary finite choices outside the guard

[Replay.lean](../../lean/Collatz/Replay.lean) proves the following
constructive path statement (`Collatz.Replay.arbitrary`).
For **every finite binary word** and every lower bound there exists a
larger or equal index in $H$ realizing the word under $F$, both
compressed maps and both [accelerations](ACCELERATION.md). A zero
requires the successor to be strictly between twice and three times
the current value. A one requires strictly between seven and eight
times. At every vertex, including the last, we have

$$
 k\in H,\qquad v_2(k+45)=7,\qquad v_3(k+45)=1.
$$

In fact all five paths coincide. Lean uses the exact congruences
$k+45\equiv128\bmod256$ and $k+45\equiv6\bmod9$.
Here are the two first-return branches for $r\ge0$, $D=2^{24}$.

| Choice | $k$ | $F(k)$ | Odd steps out of 24 |
|---|---|---|---|
| 0 | $1398099+Dr$ | $3587226+43046721r$ | 16 |
| 1 | $9786707+Dr$ | $75331761+129140163r$ | 17 |

The [affine lifting theorem](../../lean/Collatz/Dynamics.lean) gives
the formulas from the first member of each progression. Both sources
are $83\bmod128$ with $F(k)>k$, so each witnesses its own membership
in $H$. Start from any progression $x+s\mathbb N_0$ where
$x\equiv6\bmod9$ and $s$ is odd and divisible by nine. Either row
intersects it because $s$ is invertible modulo $D$. Advancing the
progression parameter by $D$ increases $r$ by $s$, leaving another
progression of the requisite type at the output. Iterate, prescribing
one extra row for membership of the last vertex. Use $x=9L+6,s=9$
for lower bound $L$. The two compressed maps retain each output.
The accelerated maps leave this transition unchanged because its
endpoint is unguarded.

## Assessment

The skip has left two freely selectable kinds of growth even with
**constant** shifted exponents. The [stronger obstruction](OBSTRUCTION.md)
extends this to arbitrary fixed finite sets of polynomial valuations
and congruence tests, with a periodic list of profiles, in an ordinary
mathematical proof. This rules out a specific family of short-deadline
ranking arguments. The initial integer depends on the finite word.
An infinite sequence of compatible binary congruences need not specify
a positive integer.

The next question is what the initial integer can afford over
several separated runs. A bound tied to its actual size could still
control transitions over times longer than the replay horizon.

Run `lake build Collatz.Replay` and `lake env lean CheckShift.lean`
in `lean/` with the pinned toolchain.
