import Collatz.GlobalCutoff

/-!
# A table that loses all sufficiently high records

Take the least escaping start $x$, if it exists. At
cutoff $x+1$ there is only one escaping row. It must be
the permanent winner of the arrival contest. Eventually
each step adds exactly one distinct height to the table
and one to the number of outstanding misses.

**New heights and new maxima are different.** The new
height can be lower than an old one. Still, for every
bound we can wait for the first step by which the true
table exceeds the bound. The largest height at that step
is a new running record (`Multiplier.TableRecord`).
Every sufficiently high such record is missed forever,
because all predicted heights lie in a fixed finite set.
-/

namespace Collatz.Multiplier

open FirstRows

variable {N x v : Nat}

theorem FirstEscape.only (e : FirstEscape x) (p : Permanent T (x+1) v) : v=x := by
  have := (p 0).1
  have := e.2 _ p.escapes
  omega

theorem FirstEscape.permanent (e : FirstEscape x) : Permanent T (x+1) x := by
  obtain ⟨v,p,_,_⟩ := representative (Nat.lt_succ_self _) e.1
  exact e.only p ▸ p

theorem FirstEscape.rates (e : FirstEscape x) : Rate T (x+1) 1 ∧ MissRate (x+1) 1 := by
  have w : ¬Visible (x+1) x := by
    obtain ⟨b,D,c⟩ := e.cost
    intro h
    have := c.strict
    have := c.visible.mp h
    omega
  have m : MissRate (x+1) 1 := by
    refine miss_rate_iff.mpr ⟨[x],⟨by simp,fun v => ?_⟩,rfl⟩
    rw [List.mem_singleton]
    exact ⟨fun h => h.symm ▸ And.intro e.permanent w,fun p => e.only p.1⟩
  obtain ⟨r,h⟩ := rate_exists T (x+1)
  obtain ⟨xs,f,rfl,g⟩ := h.permanent
  have u : xs.length≤[x].length :=
    f.length_le_of_subset fun {v} l => List.mem_singleton.mpr (e.only ((g v).mp l))
  have l := Nat.le_antisymm (show xs.length≤1 from u) (m.le h)
  exact ⟨l ▸ h,m⟩

def TableRecord (N t y : Nat) :=
  y ∈ seen T N t ∧ (∀ z ∈ seen T N t, z≤y) ∧ ∀ i, i<t → ∀ z ∈ seen T N i, z<y

theorem HighSeen.record (h : HighSeen N) (B : Nat) :
    ∃ t y, B<y ∧ TableRecord N t y := by
  obtain ⟨z,i,l,p⟩ := h B
  obtain ⟨t,⟨v,u,b⟩,f⟩ := least_nat
    (P:=fun t => ∃ v, B<v ∧ v ∈ seen T N t) ⟨i,z,l,p⟩
  have w := List.ne_nil_of_mem b
  have a : B<(seen T N t).max w := Nat.lt_of_lt_of_le u (List.le_max_of_mem b)
  refine ⟨t,_,a,List.max_mem w,fun z m => List.le_max_of_mem m,?_⟩
  intro j k y g
  exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt fun r => Nat.not_le_of_gt k (f j ⟨y,r,g⟩)) a

theorem FirstEscape.records (e : FirstEscape x) :
    ∀ B, ∃ t y, B<y ∧ TableRecord (x+1) t y ∧ ∀ i, ¬Predicted (x+1) i y := by
  obtain ⟨h,w⟩ := e.gap
  obtain ⟨A,u⟩ := Classical.not_forall.mp ((fixed_predictions _).mp w)
  intro B
  obtain ⟨t,y,l,g⟩ := h.record (B+A)
  exact ⟨t,y,by omega,g,fun i p => u ⟨y,i,by omega,p⟩⟩

/-!
# Can permanent misses be ignored?

For the question of boundedness it would suffice to
rule out arbitrarily high **record** misses that last
forever, separately at each fixed cutoff. Finite losses
such as the 54 heights at cutoff 28 are allowed.

One can instead ask that the count of outstanding misses
(`Multiplier.missedCount`) stay bounded at each fixed
cutoff. Even a very large bound depending on $N$ would
work. The proof uses the step of size one at $N=x+1$.
All these criteria concern boundedness. None supplies a
time at which to stop looking for new records.
-/

theorem bounded_by_records :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔
    ∀ N, ∃ B, ∀ t y, B<y → TableRecord N t y → ∃ i, Predicted N i y := by
  rw [all_bounded_iff]
  constructor
  · intro h N
    have g : ¬HighSeen N := fun l => by
      obtain ⟨x,_,e⟩ := (high_seen_iff N).mp l
      exact h ⟨x,e⟩
    obtain ⟨B,w⟩ := Classical.not_forall.mp g
    exact ⟨B,fun t y b p => (w ⟨y,t,b,p.1⟩).elim⟩
  intro p u
  obtain ⟨x,e⟩ := first_escape u
  obtain ⟨B,h⟩ := p (x+1)
  obtain ⟨t,y,b,r,m⟩ := e.records B
  obtain ⟨i,g⟩ := h t y b r
  exact m i g

theorem bounded_by_misses :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔ ∀ N, ∃ B, ∀ t, missedCount N t≤B := by
  rw [all_bounded_iff]
  constructor
  · intro h N
    have a := (rate_zero T N).mpr (fun x _ e => h ⟨x,e⟩)
    obtain ⟨s,f⟩ := a.affine
    refine ⟨volume T N s,fun t => ?_⟩
    have c := f t
    rw [Nat.mul_zero,Nat.add_zero] at c
    rw [← c]
    exact Nat.le_trans (List.length_filter_le ..)
      ((unique_seen T N t).length_le_of_subset fun {y} l => by
        obtain ⟨v,i,b,u,e⟩ := all_seen.mp l
        exact all_seen.mpr ⟨v,i,b,by omega,e⟩)
  intro p u
  obtain ⟨x,e⟩ := first_escape u
  obtain ⟨B,h⟩ := p (x+1)
  obtain ⟨s,f⟩ := e.rates.2.affine
  have := h (s+(B+1))
  rw [f,Nat.mul_one] at this
  omega

end Collatz.Multiplier
