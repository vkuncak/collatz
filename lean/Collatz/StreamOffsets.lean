import Collatz.StreamProjection

/-!
# Building the diagram without expanding its answers

For any fixed deadline $t$, the prefix key $p$ starts at
zero. A fall leaves it unchanged. A rise changes it to
$$
     p-2^d 3^{-(h+1)}\pmod{2^t},
$$
where $d,h$ are the old time and count. Thus at a fixed
time and count each branch **translates** the offset.
These formulas also hold before the last step. Finally
the key equals the address.

The [program](https://github.com/vkuncak/collatz/blob/main/research_directions/binary-transducers-2026-12-16/decision/windows.cpp)
stores a circular interval with each answer. For a given
offset recursively ask for both children at the translated
offsets. Each gives the distances we can move in either
direction without changing that child. Take the smaller
left distance and the smaller right distance. These give
a whole interval on which we can reuse the parent.

For example take $k=40$. At $t=41$ no new failure is
possible. After hiding the extra input there are still
just 204 nodes, even though a diagram requiring the
exact 41-bit completion has 737,082. At $t=42$ the
40-bit diagram grows to 346,922 nodes and represents
5,927,969,450 starts. These are **program results [NoLean]**.
Lean checks the key update and the row bounds. The
algorithm and running times have written arguments in
the [report](https://github.com/vkuncak/collatz/blob/main/research_report/window_diagrams.md).
-/

namespace Collatz.Obdd

open DropScan ResidueProduct

theorem extend_offset (u v : Word) (t : Nat) :
    leftTerm t (u++v)=(leftTerm t u+rightTerm t u.length (ones u) v)%2^t := by
  rw [leftTerm,ones_append,C_append,leftTerm,rightTerm,Nat.mod_add_mod,Nat.add_mod_mod,
    Nat.mul_add,← Nat.mul_assoc _ (3^ones v),← Nat.mod_add_mod,← Nat.mod_mul_mod,
    ← cancel_tail,Nat.mod_add_mod]

theorem offset_fall (u : Word) (t : Nat) :
    leftTerm t (u++[false])=leftTerm t u := by
  rw [extend_offset]
  simp [rightTerm,C,leftTerm]

theorem offset_rise (u : Word) (t : Nat) :
    leftTerm t (u++[true])=(leftTerm t u+factor t (ones u+1)*2^u.length)%2^t := by
  rw [extend_offset,rightTerm,Nat.add_mod_mod]
  simp [ones,C]

theorem offset_last (w : Word) : leftTerm w.length w=address w := (factor_eq w).symm

/-!
## Exercise 87.1

**Statement.** The total number of passing words of
length $t$ is $B$. Why might taking a single split at
$t/2$ fail to give lists of size about $\sqrt B$?

<details class="proof" markdown="1">
<summary>Solution</summary>

All the choices might be in the first half. If the last
half is forced, the two lists at the central cut can have
sizes $B$ and 1. Instead count prefixes and suffixes at
each state. The number of distinct questions is at most
the **smaller** of the prefix count and twice the suffix
count. One can use the crossing of these counts to
choose a cut separately on each path.

</details>

**Open question.** Does asking for just one extra step,
when it can cause a first drop, already require exponentially
many nodes in chronological order on the first $k$ parities?
-/

end Collatz.Obdd
