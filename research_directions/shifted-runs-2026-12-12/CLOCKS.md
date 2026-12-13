# Two ways to sample the shortcut orbit at $9n-1$

The first part of the project still uses $27k+20$. A particularly
simple alternative emerges by changing *which times* are sampled.
An odd step from the old section reaches $17\bmod27$, which is
$8\bmod9$. The latter section is also reached from any positive
input unless the trajectory hits 1. We now write $v=9n-1$ for
$n>0$. Code 1 by zero. Do not identify $k$ with $n$.

| Map | Next stopping event, also stopping at 1 | Sharp contraction off the two growing branches |
|---|---|---|
| [`Nine.step`](../../lean/Collatz/Nine.lean) | first positive-time return to $8\bmod9$ | $32m\le27n+7$, $7(m+1)\le6(n+1)$ |
| [`Record.step`](../../lean/Collatz/Record.lean) | odd count first exceeds even count | $32m\le27n+9$, $7m\le6n$ |

Here $m$ denotes the next index. Both maps have **exactly** these
increasing branches on positive inputs, using the chronological
parities of shortcut inputs.

* Word 1 when $n$ is even, with $m=3n/2$.
* Word 011 when $n\equiv7\bmod8$, with $m=(9n+1)/8$.

The same two growth rules have different contractions around them.
At $n=21$, for instance, the physical orbit starts
$188,94,47,71,107,161$. The first return gives $m=8$ at 71,
whereas the first record gives $m=18$ at 161. In particular
$18/21=6/7$. [RecordBound.lean](../../lean/Collatz/RecordBound.lean)
proves that this ratio is attained only at 21, and the affine bound
there is attained precisely on $21\bmod32$. The first clock attains
its affine bound precisely on $27\bmod32$, and its shifted bound at 27.

## Why the first return is total

Give $x$ weight 4 on $8\bmod9$, 6 on $2,5\bmod9$, and 9 elsewhere.
The weighted value of $x+1$ is nonincreasing on all steps from
nonterminal inputs outside the section. This follows by the two
parities modulo 18. To get a strict rank, take zero on the section
or 1, and elsewhere add one to the weighted value on the weight-9
classes. The Lean proofs are `potential_step` and `rank_drop`.
This is another instance of [general acceleration](ACCELERATION.md).

An odd $n$ outside the growing class starts with 00 if $n=1\bmod4$,
or 010 if $n=3\bmod8$. In the former case the potential at the
second step is $6(9n+3)/4$. In the latter it is at most
$9(27n+7)/8$ after three steps. The terminal potential is at
least $4\cdot9m$. Combining the bounds with integrality gives
the first row. See `Nine.contraction` for the small cases.

## Why the second clock helps

The [record decomposition](RECORD.md) absorbs arbitrary balanced
excursions. It gives a unique smallest source for **every** positive
output in the range and a phase relation independent of the
number of resets. The executable record search takes at most
$14(\lfloor\log_2 v\rfloor+1)$ shortcut steps on this section
(`Record.deadline`). The arithmetic of the inverse is in
[Inverse.lean](../../lean/Collatz/Inverse.lean).

The equivalences `Nine.step_conjecture_iff` and
`Record.step_conjecture_iff` prove in Lean that all indices reaching
zero for either clock is equivalent to Collatz. The analytic phase
and correction estimates use the written proofs and their stated
inputs. Neither clock moves the entire trajectory into two growing
branches. Arbitrary **finite** strings of growth survive and the
frequency of contractions along an infinite trajectory remains open.

## Executable smallest predecessor and exact timing

The new [suffix proof](../../lean/Collatz/Canonical.lean) places the
canonical source on the given trajectory, with an exact prefix of
balance zero. In [Induced.lean](../../lean/Collatz/Induced.lean),
`Record.least` proves `first m` is the smallest predecessor of a
positive image $m$. For example `first 18 = 12` even though
`step 21 = 18`. The initial 0011 takes 188 to 107, corresponding
to 12, and the final 1 takes 107 to 161.

Let $P$ denote `step`, $C(n)$ denote `core n = first (step n)`
and $U(n)$ denote `induced n = core (step n)`. The canonical
domain, including zero, is the set of fixed points of $C$.
We have $P(C(n))=P(n)$ and $C(n)\le n$. For every $t>0$,

$$
 U^t(n)=C(P^t(n))\le P^t(n),\qquad P(U^t(n))=P^{t+1}(n).
$$

These are `project_pos`, `no_larger` and `after`. In particular
the first hitting times of zero, when finite, differ by at most
one, with $U$ no slower. The induced map on the canonical domain
is sufficient by `induced_conjecture_iff`.

[RecordPeriod.lean](../../lean/Collatz/RecordPeriod.lean) verifies
`project_least_period`, `step_least_period` and `same_cycle_iff`.
For a nontrivial shortcut cycle of least period $p$ with $q$ odd
inputs, the record cycle has least period $2q-p>0$ and its full lap
takes $p$ shortcut steps. The inverse formula recovering $p$ from
the record period in [the note](RECORD.md) uses a separate written
bound on the additive correction.

## A stronger contraction after keeping only the smallest sources

[InducedBound.lean](../../lean/Collatz/InducedBound.lean) proves a
sharpening for the entire projection. If $C(n)<n$, then
$16C(n)\le9n+3$ and
$$
 7C(n)\le4n,
$$
with equality in the latter only for $21\mapsto12$. The potential
exception $n=5$ to passing from the affine bound to this ratio
terminates, so $C(5)=0$. This explains why the ratio is better
than $3/5$ for one balanced reset in isolation.

It follows that a canonical input grows under $U$ precisely when
it takes A or B **and** the immediate successor is already canonical.
For every other canonical step,
$$
 32U(n)\le27n+7,\qquad 7U(n)\le6n.
$$
The first bound is sharp at $27\mapsto23$, the second at
$14\mapsto12$. The latter is the unique positive equality case
on the canonical domain. The sharper intercept 6 holds when
$C(P(n))<P(n)$. See `induced_growth_iff`, `induced_reset`,
`canonical_contraction`, `canonical_sharp_iff` and `canonical_ratio_iff`.

[InducedPeriod.lean](../../lean/Collatz/InducedPeriod.lean) proves
that $C$ sends record cycles to induced cycles of the same least
period and $P$ acts in the opposite direction with the same property.
Their composites are forward shifts on the respective cycles.
Consequently the $2q-p$ formula survives this reduction as well.
There is no assumed upper bound on the number of increasing steps
between two decreases.
