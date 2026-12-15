import Collatz.ComponentCost

/-!
# When does the component become visible?

Suppose we have $a,b,D$ for the escaping component of
$x$ (`Multiplier.ComponentCost`). We know $a\le b<D$.
The first table with a row in this component has
$a+1$ entries. By [Chapter 38](Chapter38.html)
visibility requires an active row. The first table
containing an **active** row of this component has
$D+1$ entries.

Indeed, if $D<N$, the best row $b$ is active. Its
height divided by its own multiplier rounds down to
$D$ at all sufficiently late dates. It could never
have reached $N$ earlier. Conversely, an active
row can predict arbitrarily late heights on the
common path. Give the search enough time to use
this row and $b$. Its estimate must be $D$, hence
$D<N$.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x a b D n N v t : Nat}

def Present (N x : Nat) := ∃ v, v<N ∧ Meet T x v

theorem ComponentCost.present (h : ComponentCost x a b D) : Present N x ↔ a<N :=
  ⟨fun ⟨v,l,m⟩ => Nat.lt_of_le_of_lt (h.minimum v m) l,fun l => ⟨a,l,h.least⟩⟩

theorem ComponentCost.active (h : ComponentCost x a b D) (l : D<N) : ActiveRow N b := by
  obtain ⟨s,u⟩ := h.cost
  refine ⟨Nat.lt_trans h.strict.2 l,fun i g => ?_⟩
  have w : profileStart (s+i) (walk (s+i) b)<N := by
    change estimateAt b (s+i)<N
    rwa [u _ (by omega)]
  rw [(h.best.any_date (Nat.le_refl (s+i))).estimate,
    Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))] at w
  exact Nat.not_le_of_gt w (g.later (by omega))

theorem ComponentCost.visible (h : ComponentCost x a b D) : Visible N x ↔ D<N := by
  constructor
  · rintro ⟨v,p,i,j,w⟩
    obtain ⟨L,g⟩ := h.full
    have f := g (i+L) (by omega) (i+L+L+j) (by omega)
    rw [← f.2.2]
    apply predicted_start.mp
    exact prediction_path.mpr ⟨v,j+L,p.1,by omega,extend_visit w.symm L,p.2 _⟩
  exact fun l => ⟨b,h.active l,h.same⟩

theorem ComponentCost.forever (h : ComponentCost x a b D) (l : N≤D) :
    ∃ s, ∀ n, s≤n → ∀ t, ¬Predicted N t (walk n x) := by
  obtain ⟨s,g⟩ := h.full
  refine ⟨s,fun n u t p => ?_⟩
  have w := predicted_start.mp (predicted_later p (show t≤n+s+t by omega))
  rw [(g n u _ (by omega : n+s≤n+s+t)).2.2] at w
  omega

theorem ComponentCost.interval (h : ComponentCost x a b D) :
    Present N x ∧ ¬Visible N x ↔ a<N ∧ N≤D := by
  rw [h.present,h.visible,Nat.not_lt]

/-!
# What can a table predict in this component?

Visibility is equivalent to predicting arbitrarily
high values in the component. Without an active
row there, only predictions supplied before the
last retirement can belong to the component. This
bound applies even to values **off** the chosen
reference path.
-/

def HighPredictions (N x : Nat) :=
  ∀ B, ∃ y t, B<y ∧ Meet T x y ∧ Predicted N t y

theorem early_or_visible (N : Nat) :
    ∃ B, ∀ {y t}, Predicted N t y → B<y → Visible N y := by
  obtain ⟨L,g⟩ := retirements N
  obtain ⟨B,f⟩ := finite_table T N L
  refine ⟨B,?_⟩
  intro y t h b
  obtain ⟨v,i,l,_,e,w⟩ := prediction_path.mp h
  have u : L≤i := Nat.le_of_not_gt fun r =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq e.symm) (f v l i r)) b
  exact ⟨v,g v l i u w,0,i,e.symm⟩

theorem ComponentCost.high (h : ComponentCost x a b D) :
    HighPredictions N x ↔ D<N := by
  constructor
  · intro g
    obtain ⟨B,u⟩ := early_or_visible N
    obtain ⟨y,t,w,m,p⟩ := g B
    exact (h.change m).visible.mp (u p w)
  intro l B
  obtain ⟨i,f⟩ := h.best.escapes B
  have w := h.active l
  exact ⟨walk i b,i,f _ (Nat.le_refl _),h.same.trans ⟨i,0,rfl⟩,
    prediction_path.mpr ⟨b,i,w.1,Nat.le_refl _,rfl,w.2 _⟩⟩

/-!
# Which components contribute to the growth rate?

A component which is present but invisible supplies
one additional permanent miss per step after a
sufficiently late date. Thus the eventual growth rate
of the number missed is positive precisely at cutoffs
belonging to at least one of the intervals $a<N\le D$.
The count in [Chapter 38](results.html#r-miss-rates)
uses one representative per component. Overlaps of
these intervals are allowed.
-/

theorem miss_rate_positive (N : Nat) :
    (∃ q, MissRate N q ∧ 0<q) ↔
      ∃ x a b D, ComponentCost x a b D ∧ a<N ∧ N≤D := by
  constructor
  · rintro ⟨q,r,p⟩
    obtain ⟨xs,g,rfl⟩ := miss_rate_iff.mp r
    obtain ⟨v,l⟩ := List.length_pos_iff_exists_mem.mp p
    obtain ⟨h,m⟩ := (g.2 v).mp l
    obtain ⟨a,b,D,c⟩ := cost_exists h.escapes
    exact ⟨v,a,b,D,c,c.interval.mp ⟨⟨v,(h 0).1,Meet.refl ..⟩,m⟩⟩
  rintro ⟨x,a,b,D,c,l,w⟩
  obtain ⟨xs,g,u⟩ := miss_rate_exists N
  refine ⟨xs.length,u,?_⟩
  obtain ⟨⟨z,j,f⟩,_⟩ := c.interval.mpr ⟨l,w⟩
  have e := f.symm.escapes (c.same.escapes c.best.escapes)
  obtain ⟨v,p,h,_⟩ := representative j e
  apply List.length_pos_iff_exists_mem.mpr
  exact ⟨v,(g.2 v).mpr ⟨p,((c.change (f.trans h)).interval.mpr ⟨l,w⟩).2⟩⟩

def HighVisits (N x : Nat) :=
  ∀ B, ∃ y t, B<y ∧ Meet T x y ∧ y ∈ seen T N t

theorem high_escapes (N : Nat) :
    ∃ B, ∀ {y t}, y ∈ seen T N t → B<y → Escapes T y := by
  obtain ⟨s,f⟩ := stable T N
  obtain ⟨B,h⟩ := finite_table T N s
  refine ⟨B,?_⟩
  intro y t w l
  obtain ⟨i,_,u⟩ := mem_seen.mp w
  obtain ⟨v,p,e⟩ := mem_layer.mp u
  have c : s≤i := Nat.le_of_not_gt fun b =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq e.symm) (h _ p.1 _ b)) l
  exact (show Meet T y v from ⟨0,i,e.symm⟩).escapes ((f i c v).mp p).escapes

theorem high_first_iff (N x : Nat) :
    HighVisits N x ↔ Present N x ∧ Escapes T x := by
  constructor
  · intro g
    obtain ⟨B,h⟩ := high_escapes N
    obtain ⟨y,t,l,m,w⟩ := g B
    obtain ⟨v,i,b,_,e⟩ := all_seen.mp w
    exact ⟨⟨v,b,m.trans ⟨0,i,e.symm⟩⟩,m.escapes (h w l)⟩
  rintro ⟨⟨v,b,m⟩,e⟩ B
  obtain ⟨i,h⟩ := m.symm.escapes e B
  exact ⟨walk i v,i,h _ (Nat.le_refl _),m.trans ⟨i,0,rfl⟩,
    all_seen.mpr ⟨v,i,b,Nat.le_refl _,rfl⟩⟩

theorem ComponentCost.visits (h : ComponentCost x a b D) :
    HighVisits N x ↔ a<N := by
  rw [high_first_iff,h.present]
  exact ⟨And.left,fun z => ⟨z,h.same.escapes h.best.escapes⟩⟩

theorem some_interval (x : Nat) :
    Escapes T x ↔ ∃ N, HighVisits N x ∧ ¬HighPredictions N x := by
  constructor
  · intro e
    obtain ⟨a,b,D,c⟩ := cost_exists e
    have := c.strict
    exact ⟨a+1,c.visits.mpr (Nat.lt_succ_self _),fun p => by have := c.high.mp p;omega⟩
  rintro ⟨N,u,_⟩
  exact ((high_first_iff N x).mp u).2

end Collatz.Multiplier
