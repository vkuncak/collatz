import Collatz.OddRecord

/-!
# Could another row take over?

A run of misses (`Multiplier.MissedRun`) only says
that each date has a missed record. Successive
maximizers might be different. With at most two
falls on the **first** path, however, the next miss
must come from the same row (`Multiplier.few_next`).

Here is the comparison. The first source is $N-1$.
In shifted heights $z+1$ it has at least
$3^{t-2}N/2^t$. A row $v<N$ with three or more
falls by time $t+1$ has shifted height at most
$3^{t-2}(v+8)/2^{t+1}$ by `WordGrowth.charged_upper`.
The latter cannot win when $N\ge8$. The small cases
are excluded because the only possible row, 3, has
already returned inside by step four. This leaves
at most two falls again, so [the last-row
theorem](Chapter43.html) applies once more.

Each new record therefore continues an odd run on
this row. We obtain an equivalence (`Multiplier.few_run`).
The parameter $L$ counts **additional** dates. The
initial record is included.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth

variable {N x v t i n b y z L : Nat}

theorem few_size (h : x<N) (p : TableRecord N t (walk t x))
    (u : falls t x≤2) (a : ¬Predicted N t (walk t x)) : 8≤N := by
  obtain ⟨e,d,_⟩ := few_unique h p.early u a
  have r := p.early.stays
  have l := (missed_counts r h (Nat.le_refl _) a).2.2
  apply Nat.le_of_not_gt
  intro g
  have v : x=3 := by omega
  have k := r 4 (by decide) (by omega)
  rw [v,show walk 4 3=2 from rfl] at k
  omega

theorem few_next (h : x<N) (p : TableRecord N t (walk t x))
    (u : falls t x≤2) (a : ¬Predicted N t (walk t x))
    (q : MissedPeak N (t+1)) :
    TableRecord N (t+1) (walk (t+1) x) ∧ ¬Predicted N (t+1) (walk (t+1) x) ∧
    falls (t+1) x=falls t x := by
  obtain ⟨y,g,w⟩ := q
  obtain ⟨v,i,b,l,r⟩ := all_seen.mp g.1
  have m : i=t+1 := Nat.le_antisymm l (Nat.le_of_not_gt (g.early i · v b r))
  subst i
  change walk (t+1) v=y at r
  subst y
  have ord := g.2.2 t (by omega) _ p.1
  have d := few_unique h p.early u a
  have low : 3^(t-2)*N≤2^t*(walk t x+1) := by
    have := split_count t x
    rw [← d.1]
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<3) (show t-2≤oddCount t x by omega)))
      (Nat.le_trans (Nat.le_add_right ..) (shifted_lower t x))
  have k : falls (t+1) v≤2 := by
    by_cases c : 3≤falls (t+1) v
    · have := few_size h p u a
      have f := split_count (t+1) v
      have j := charged_upper c
      have z := Nat.mul_le_mul_left (3^(t-2)) (show v+2^3≤2*N by omega)
      rw [show t+1-3=t-2 by omega] at j
      rw [Nat.mul_left_comm] at z
      have r' := Nat.le_trans j (Nat.le_trans z (Nat.mul_le_mul_left 2 low))
      rw [Nat.pow_succ',Nat.mul_assoc 2] at r'
      have t' := Nat.le_of_mul_le_mul_left
        (Nat.le_of_mul_le_mul_left r' (by decide : 0<2)) (Nat.two_pow_pos _)
      omega
    omega
  have vN := (few_unique b g.early k w).1
  have xv : v=x := by omega
  subst v
  refine ⟨g,w,?_⟩
  have o : walk t x%2=1 := by
    rw [show walk (t+1) x=T (walk t x) from orbit_succ ..,T] at ord
    split at ord <;> omega
  rw [falls_add]
  simp [falls,oddCount,o]

theorem few_run (h : x<N) (p : TableRecord N t (walk t x))
    (u : falls t x≤2) (a : ¬Predicted N t (walk t x)) :
    MissedRun N t L ↔ 2^L ∣ walk t x+1 := by
  refine ⟨fun g => ?_,odd_run p a⟩
  have aux (j : Nat) (l : j≤L) :
      TableRecord N (t+j) (walk (t+j) x) ∧ ¬Predicted N (t+j) (walk (t+j) x) ∧
      falls (t+j) x=falls t x := by
    induction j with
    | zero => exact ⟨p,a,rfl⟩
    | succ j ih =>
      obtain ⟨r,w,c⟩ := ih (by omega)
      obtain ⟨r',w',c'⟩ := few_next h r (by omega) w (g (j+1) l)
      exact ⟨r',w',c'.trans c⟩
  have z := (aux L (Nat.le_refl _)).2.2
  rw [falls_add] at z
  exact (no_falls ..).mp (by omega)

end Collatz.Multiplier
