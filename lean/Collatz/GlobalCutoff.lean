import Collatz.EntryCutoffs

/-!
# The first table where the two maxima part company

Now take the whole table of rows $0,\ldots,N-1$.
Does the largest height seen by step $t$ grow without
bound as $t$ increases (`Multiplier.HighSeen`)? Ask the
same question for the heights predicted by then
(`Multiplier.HighTest`). Both questions make sense even
if every trajectory is bounded.

Suppose at least one path escapes. Let $x$ be the least
escaping start and $d$ the least of the estimates $D$
over **all** escaping components. These minima can be
taken separately. We have no reason yet to require
that the same component realizes both.

* The actual maximum is unbounded exactly for $N>x$.
* The predicted maximum is unbounded exactly for $N>d$.
* $x<d$. Thus there is at least one table on which the
  answers differ, beginning with the table through $x$.

Indeed, sufficiently high visits in a fixed table can
only come from escaping paths. And sufficiently high
predictions must come from rows that never retire.
-/

namespace Collatz.Multiplier

open FirstRows

variable {N x d v : Nat}

def HighSeen (N : Nat) := ∀ B, ∃ y t, B<y ∧ y ∈ seen T N t

def HighTest (N : Nat) := ∀ B, ∃ y t, B<y ∧ Predicted N t y

theorem high_seen_iff (N : Nat) : HighSeen N ↔ ∃ x, x<N ∧ Escapes T x := by
  constructor
  · intro u
    obtain ⟨B,h⟩ := high_escapes N
    obtain ⟨y,t,l,p⟩ := u B
    obtain ⟨x,i,b,_,e⟩ := all_seen.mp p
    exact ⟨x,b,(show Meet T x y from ⟨i,0,e⟩).escapes (h p l)⟩
  rintro ⟨x,l,h⟩ B
  obtain ⟨i,w⟩ := h B
  exact ⟨walk i x,i,w _ (Nat.le_refl _),all_seen.mpr ⟨x,i,l,Nat.le_refl _,rfl⟩⟩

theorem high_test_iff (N : Nat) :
    HighTest N ↔ ∃ x a b D, ComponentCost x a b D ∧ D<N := by
  constructor
  · intro g
    obtain ⟨A,u⟩ := high_escapes N
    obtain ⟨B,w⟩ := early_or_visible N
    obtain ⟨y,t,l,p⟩ := g (A+B)
    obtain ⟨a,b,D,c⟩ := cost_exists (u (predicted_sound p) (by omega))
    exact ⟨y,a,b,D,c,c.visible.mp (w p (by omega))⟩
  rintro ⟨x,a,b,D,c,l⟩ B
  obtain ⟨y,t,h,_,p⟩ := c.high.mpr l B
  exact ⟨y,t,h,p⟩

def FirstEscape (x : Nat) := Escapes T x ∧ ∀ v, Escapes T v → x≤v

def FirstEstimate (d : Nat) :=
  (∃ z a b, ComponentCost z a b d) ∧ ∀ D, (∃ z a b, ComponentCost z a b D) → d≤D

theorem first_escape (h : ∃ z, Escapes T z) : ∃ x, FirstEscape x :=
  least_nat h

theorem FirstEscape.cost (e : FirstEscape x) : ∃ b D, ComponentCost x x b D := by
  obtain ⟨a,b,D,c⟩ := cost_exists e.1
  have r := Nat.le_antisymm (c.minimum x (Meet.refl ..)) (e.2 a (c.least.symm.escapes e.1))
  exact ⟨b,D,r ▸ c⟩

theorem FirstEscape.estimate (e : FirstEscape x) : ∃ d, FirstEstimate d := by
  obtain ⟨b,D,c⟩ := e.cost
  exact least_nat (P:=fun d => ∃ z a b, ComponentCost z a b d) ⟨D,x,x,b,c⟩

theorem FirstEscape.bounds (e : FirstEscape x) (p : FirstEstimate d) :
    x<d ∧ d≤fixedCap x := by
  obtain ⟨z,a,b,h⟩ := p.1
  obtain ⟨v,D,c⟩ := e.cost
  exact ⟨Nat.lt_of_le_of_lt (e.2 b h.best.escapes) h.strict.2,
    Nat.le_trans (p.2 D ⟨x,x,v,c⟩) c.cap⟩

theorem FirstEscape.threshold (e : FirstEscape x) (N : Nat) :
    HighSeen N ↔ x<N := by
  rw [high_seen_iff]
  exact ⟨fun ⟨v,l,h⟩ => Nat.lt_of_le_of_lt (e.2 _ h) l,fun l => ⟨x,l,e.1⟩⟩

theorem FirstEstimate.threshold (p : FirstEstimate d) (N : Nat) :
    HighTest N ↔ d<N := by
  rw [high_test_iff]
  obtain ⟨x,a,b,c⟩ := p.1
  exact ⟨fun ⟨z,u,v,D,h,l⟩ => Nat.lt_of_le_of_lt (p.2 D ⟨z,u,v,h⟩) l,
    fun l => ⟨x,a,b,d,c,l⟩⟩

theorem global_thresholds (e : FirstEscape x) :
    ∃ d, x<d ∧ d≤fixedCap x ∧
      ∀ N, (HighSeen N ↔ x<N) ∧ (HighTest N ↔ d<N) := by
  obtain ⟨d,p⟩ := e.estimate
  exact ⟨d,(e.bounds p).1,(e.bounds p).2,fun N => ⟨e.threshold N,p.threshold N⟩⟩

/-!
# Testing boundedness

It follows that **every trajectory is bounded** if and
only if there is no table with arbitrarily high actual
visits and bounded predictions. In fact, for each $N$
the second property says that the **set** of predicted
heights eventually stops changing. Once all predictions
lie in one finite interval we just wait for each that
will ever occur (`Multiplier.final_on`).

This criterion still quantifies over arbitrarily large
dates. Also, a nontrivial cycle would be bounded. The
[criterion for reaching one](results.html#r-exact-window)
in Chapter 36 asks a different question.
-/

def FixedPredictions (N : Nat) :=
  ∃ s, ∀ t, s≤t → ∀ y, Predicted N t y ↔ Predicted N s y

theorem fixed_predictions (N : Nat) : FixedPredictions N ↔ ¬HighTest N := by
  constructor
  · rintro ⟨s,h⟩ g
    obtain ⟨B,u⟩ := finite_table T N (s+1)
    obtain ⟨y,t,b,p⟩ := g B
    have w := (h (s+t) (by omega) y).mp (predicted_later p (by omega))
    obtain ⟨v,i,l,a,rfl⟩ := all_seen.mp (predicted_sound w)
    exact Nat.not_lt_of_ge (u v l i (by omega)) b
  intro g
  obtain ⟨B,h⟩ := Classical.not_forall.mp g
  obtain ⟨s,w⟩ := final_on N (List.range (B+1))
  refine ⟨s,fun t l y => ⟨fun p => w y ?_ ⟨t,p⟩,fun p => predicted_later p l⟩⟩
  exact List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_gt fun b => h ⟨y,t,b,p⟩))

theorem FirstEscape.gap (e : FirstEscape x) :
    HighSeen (x+1) ∧ FixedPredictions (x+1) := by
  obtain ⟨d,h,_,g⟩ := global_thresholds e
  exact ⟨(e.threshold _).mpr (Nat.lt_succ_self _),
    (fixed_predictions _).mpr (fun u => Nat.not_lt_of_ge h ((g _).2.mp u))⟩

theorem escape_table : (∃ x, Escapes T x) ↔ ∃ N, HighSeen N ∧ FixedPredictions N := by
  constructor
  · intro h
    obtain ⟨x,e⟩ := first_escape h
    exact ⟨_,e.gap⟩
  rintro ⟨N,h,_⟩
  obtain ⟨x,_,e⟩ := (high_seen_iff _).mp h
  exact ⟨x,e⟩

theorem all_bounded_iff :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔ ¬∃ x, Escapes T x := by
  constructor
  · rintro h ⟨x,e⟩
    obtain ⟨B,b⟩ := h x
    obtain ⟨s,l⟩ := e B
    exact Nat.not_lt_of_ge (b s) (l s (Nat.le_refl _))
  intro h x
  apply FallClock.repeat_bounded
  exact Classical.byContradiction fun g => h ⟨x,(escapes_iff_no_repeat T x).mpr g⟩

theorem bounded_by_prediction :
    (∀ x, ∃ B, ∀ t, walk t x≤B) ↔ ∀ N, HighSeen N → HighTest N := by
  rw [all_bounded_iff,escape_table]
  exact ⟨fun h N u => Classical.byContradiction fun g =>
    h ⟨N,u,(fixed_predictions N).mpr g⟩,fun h ⟨N,u,w⟩ => (fixed_predictions N).mp w (h N u)⟩

end Collatz.Multiplier
