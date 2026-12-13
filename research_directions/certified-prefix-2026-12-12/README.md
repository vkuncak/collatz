# Kernel-verified convergence on an initial interval

**Current result.** [The merger checker](BARINA.md) proves convergence
through $2^{22}$ for both maps in Lean. It also explains how the
first-run rule compares with Barina's standard and GPU masks.
[Timings](COST.md) separate execution of the same sieve from
hardware throughput and distributed time. The earlier proof below
supplies the reference checker.

## The first certificate through $2^{20}$

[Prefix.lean](../../lean/Collatz/Prefix.lean) proves

```lean
theorem Collatz.Prefix.reaches20 (x : Nat) (hx : 0 < x) (le : x ≤ 2^20) :
    Collatz.Reaches Collatz.T x 1
```

This is the original shortcut map on **all positive starts through
1,048,576**. The ordinary map follows by `Prefix.ordinary20`.
The [previous contiguous certificate](../../lean/Collatz/Sparse/Small.lean)
covered 16,384. Its stronger time bound on that interval is unchanged.
The new theorem asserts eventual arrival at 1. The proof of
`Prefix.through` even covers the extra endpoint $2^{20}+1$.

The [external computation below $2^{71}$](https://doi.org/10.1007/s11227-025-07337-0)
is independent of this result. No verification range is assumed.
The distinction here is the proof checked by the Lean kernel.

## How the checker works

Induct on the original integer. Prove that it either falls below
itself or has a strictly smaller positive source whose trajectory
reaches it. No upper bound on intermediate values is needed.

The checker uses the [affine lifting law](../../lean/Collatz/Lift.lean)
in its one-step form, proved locally as `Prefix.push`. A node
represents $x+d m$ at the source and $y+s m$ on its trajectory,
for $0\le m<2^k$. The initial tuple is $(2,1,2,1)$ since 1 is a
base case. The first $j$ splits give $d=2^j$ and $s=3^{o_j}$,
with $o_j$ the common odd count so far.

* If $y<x$ and $s\le d$, every member descends. The whole node closes.
* Otherwise write $m=2q+i$ with $i=0,1$. The child starts at
  $x+di+2dq$. The new current value is
  $T(y+si)+s(1+2((y+si)\bmod2))q$. Each child uses one actual step.
* At a singleton, $3a+2$ has smaller predecessor $2a+1$, and
  $9a+4$ is reached from $8a+3$ via $12a+5,18a+8$. For these
  inputs use induction on the smaller source. If that source
  already reached 1 before the meeting, the shared future lies
  on the trivial cycle.
* At every remaining singleton, continue the actual trajectory
  for up to 163 further steps, testing against the **original**
  source. Insufficient fuel returns false. An accepted check
  cannot assume that running out of fuel implies convergence.

The use of `decide +kernel` for `Prefix.checked20` lets Lean verify
the Boolean computation by reduction. It uses unbounded natural
numbers and no native evaluation axiom. In the [verification receipt](../../lean/prefix_verification.txt)
the closed calculation has no axioms and the convergence theorems
list only `propext`, `Classical.choice` and `Quot.sound`.
The module took 23 seconds to build on this run with its imports
already built. Kernel replay was a separate successful command.

## What this implies for $2^{64}$

[Survivor counts and their derivation](SURVIVORS.md) quantify the
limitation. At depth 20 the tree visits 63,463 nodes. Of the 27,328
starts that still have no drop, the two predecessor tests leave
15,171 needing further iterations. The [independent calculation](checks.txt)
also finds the latest first drop in the interval at step 183 from
1,027,431. That number is distinct from the time to reach 1.

At depth 64, 27,542,195,013,871,668 starts survive the first
64 steps before predecessor tests. We computed that number by
counting parity words with exact integer inequalities. We did
not enumerate that many starts. The current algorithm would
visit 61,870,109,686,701,001 nodes on a successful run. The
recurrence counts the survivors cheaply because it can forget
the different affine offsets. To prove convergence past this
point, one must account for the actual endpoints.

The [sparse landing theorem](../sparse-formalization-2026-12-12/README.md)
guarantees visits. Those visits may be above the cutoff. The
[finite window for the compressed map](../odd-landing-2026-12-12/WINDOW.md)
is for landing indices and may require larger representatives.
For example, $2^{64}-1$ takes 64 odd steps to $3^{64}-1$, already
a 102-bit value. The [new complexity criterion](../shifted-runs-2026-12-12/WINDOW.md)
has an ineffective threshold and a premise on the actual word.
None of these yields a complete, small certificate for the
64-bit interval.

[The follow-up](BARINA.md) tests closing a node by a **shared future**
with a smaller source before going to singletons. For instance, if
another progression $a+b m$ has $0<a<x$, $b\le d$ and reaches
the identical $y+s m$ for every parameter, the same induction
settles the whole node. One can search for witnesses externally,
then check the two affine paths, parity guards and inequalities
in Lean. The decisive measurement is the number of nodes left at
increasing depths, together with the cost of checking the witnesses.
Simply dividing the existing tree into smaller proofs helps peak
memory and leaves its total node count intact.

## Reproduce

From `lean/` with the pinned Lean 4.37.0-rc1 toolchain run

```sh
lean --version
lake build Collatz.Prefix
lake env lean CheckPrefix.lean
lake env leanchecker -v Collatz.Prefix
```

The [example and axiom checks](../../lean/CheckPrefix.lean) import
the dedicated module. From this note's directory run
`python3 -B check_survivors.py` with Python 3 to reproduce the
counts. The Python count and timing observations are outside the
Lean statement.
