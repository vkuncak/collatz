import Collatz.Return

/-!
# The optional evaluator detects exactly the return loops on S

`jumps i x` attempts $i$ successful returns in succession. Zero jumps
just report the input. One failed return propagates `none`. Starting
in $S$, the equation `jumps i x = some x` with $i>0$ detects precisely
a return loop.

<details class="proof" markdown="1">
<summary>Proof</summary>

Expand a loop of successful jumps into its positive-length shortcut
segments. Conversely choose a visit to $S$ on the supposed cycle,
travel one full lap and list every visit in order. Consecutive entries
are first returns, including the final move back to the chosen start.
This proves `exists_cycle_iff` without imposing any bound on $i$.

</details>
-/

namespace Collatz

theorem none_iff_no_return {x : Nat} (hx : InS x) :
    next? x = none ↔ ¬ ∃ t, 0 < t ∧ InS (walk t x) := by
  have pos : 0 < x := by unfold InS at hx; omega
  rw [next_none_iff hx]
  constructor
  · rintro ended ⟨t,ht,hs⟩
    have le := gap_le pos ht hs
    have e : walk (t-gap x) 1 = walk t x := by
      rw [← show walk (gap x) x = 1 from ended]
      exact (orbit_add T (gap x) (t-gap x) x).symm.trans
        (by rw [Nat.add_sub_of_le le])
    rw [← e] at hs
    rcases trivial_walk (t-gap x) with h | h <;> rw [h] at hs <;> revert hs <;> decide
  · intro hn
    exact (gap_spec pos).2.2.1.resolve_right
      (fun h => hn ⟨gap x,(gap_spec pos).1,h⟩)

/-- A finite return-loop tester. There is no assumed bound on a period. -/
def jumps : Nat → Nat → Option Nat
  | 0, x => some x
  | i+1, x => (next? x).bind (jumps i)

theorem jumps_sound {i x y : Nat} (h : jumps i x = some y) :
    ∃ t, i ≤ t ∧ walk t x = y := by
  induction i generalizing x with
  | zero =>
    simp [jumps] at h
    exact ⟨0,Nat.le_refl _,h⟩
  | succ i ih =>
    cases e : next? x with
    | none => simp [jumps,e] at h
    | some z =>
      have l := (next_some_iff.mp e).2.2
      obtain ⟨t,le,ht⟩ := ih (x:=z) (by simpa [jumps,e] using h)
      have hg : 0 < gap x := Nat.succ_pos _
      refine ⟨gap x + t,by omega,?_⟩
      rw [← l] at ht
      exact (orbit_add T (gap x) t x).trans ht

theorem jumps_cycle (i : Nat) (x : CycleVisit) :
    jumps i x.val = some (returns i x).val := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [jumps,cycleStep_eval,returns]
    exact ih (cycleStep x)

/-- No spurious or lost cycles. The implication from right to left uses
a positive shortcut time even for a one-visit cycle. -/
theorem cycle_iff_return_loop {x : Nat} (hx : InS x) :
    Periodic T x ↔ ∃ i, 0 < i ∧ jumps i x = some x := by
  constructor
  · intro h
    have nontrivial : NontrivialCycle x := by
      unfold InS at hx
      exact ⟨by omega,h,by omega,by omega⟩
    let v : CycleVisit := ⟨x,nontrivial,hx⟩
    obtain ⟨p,hp,loop⟩ := h
    obtain ⟨i,hi,_,e⟩ := returns_periodic v hp loop
    have eq := jumps_cycle i v
    rw [e] at eq
    exact ⟨i,hi,eq⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨t,le,e⟩ := jumps_sound h
    exact ⟨t,by omega,e⟩

/-- A global nontrivial cycle exists exactly when the evaluator has a
positive finite loop on the one residue class. -/
theorem exists_cycle_iff :
    (∃ x, NontrivialCycle x) ↔ ∃ x, InS x ∧ ∃ i, 0 < i ∧ jumps i x = some x := by
  constructor
  · rintro ⟨x,h⟩
    let v := enter x h
    exact ⟨v.val,v.property.2,(cycle_iff_return_loop v.property.2).mp v.property.1.2.1⟩
  · rintro ⟨x,hx,h⟩
    have period := (cycle_iff_return_loop hx).mpr h
    unfold InS at hx
    exact ⟨x,by omega,period,by omega,by omega⟩

/-!
## Could two visits already make a cycle?

The Lean result above lets us count a cycle in two ways. Start at
a visited point `x` and stop at its **first** repetition. Let $P$
count shortcut steps (`walk`) and $J$ count positive returns to
$S=20+27\mathbb N$ (`jumps`). One jump may use many steps, so a
large lower bound for $P$ leaves the question about $J$ open.

**With the local interval.** Two visits cannot suffice. Every
nontrivial positive cycle must make **at least 17** visits.
The [proof for 17](results.html#r-local-periods) needs only the
standard Lean axioms. One short `native_decide` calculation raises
the bound to **23**, with the extra trust in the compiler.

The [interval through $2^{32}$](results.html#r-drop32) now gives
**at least 33 visits** (`CollatzAnalysis.FromDrop32.periods`).
This bound needs just the compiled interval check. It also
applies to positive cycles of the index map (`indexStep`).
The idea is to record one value between successive visits.
If too few of these values are small, the multiplier is forced
very close to one. If many are small, they limit the lengths
of the climbs ahead. With 32 visits those constraints conflict.

**With a large minimum.** For a closed path of positive length
with minimum at least $2^{71}$, we have $J\ge90$
(`CollatzAnalysis.Lap.ninety`). With 810 more tree checks
(`Windows.Remaining`) we have $J\ge96$. With a different table
of 1,175 checks (`Windows.Long.Remaining`) we have **$J\ge98$**.
Lean proves these implications including Lee Marshall’s
[estimate on logarithms](results.html#r-period-log). The
[transfer proof](results.html#r-lap-length) gives the same bounds
for `jumps`, `landing` and positive cycles of `indexStep`.

**External inputs [NoLean].** [Bařina’s verification](related-work.html#lit-cycles)
supplies convergence below $2^{71}$ for the application to every
nontrivial cycle. Two external programs checked the trees for
both larger bounds. The statement for 90 requires no trees.

**Why looking ahead helps.** Between visits, the only place where
a long climb can accumulate without another visit is a run of
odd steps at residue 26. If it lasts $r$ steps, it looks like
$$
       27\cdot 2^r u-1 \ \longmapsto\ 27\cdot 3^r u-1
$$
with $u$ odd. Given a height limit on the left, increasing $r$
leaves fewer choices for $u$. The right side then fixes bits of
the next steps. Treating each new climb as if we could choose it
freely wastes that information. Checking until a new height bound
applies, sometimes **between** visits, raises the earlier bound
from 90 to 98. See the [calculation and its limits](results.html#r-lap-length).

The least value in a cycle, the least positive integer that never
reaches 1, and the least such integer in $S$ need not coincide by
definition. [Chapter 12](results.html#r-minimum-starts) explains
which one a meeting with a smaller start can exclude.
-/

end Collatz
