import Collatz.Basic

/-!
# A computable modification giving descent at every start above one

Now actually change the rule. At an exceptional input (`Modification.Change`)
replace $T(x)$ by $\lfloor(x+1)/2\rfloor$ and keep all other steps. This new
function (`Modification.step`) reaches 1 from any positive $x$ in at most
$(x-1)\lfloor\log_2 x\rfloor$ steps (`Modification.convergence_bound`).

Until the first change, the two walks agree. The original walk therefore
reaches 1 **or an exceptional input** within the same budget
(`Modification.hit_bound`). To settle the original conjecture one must still
prove convergence from every exceptional input under the original rule.

## Exercise 7.1

**Statement.** Is 7 exceptional? Compare the first modified arrow
with the first original arrow. What does this tell us about the
original trajectory?

<details class="proof" markdown="1">
<summary>Solution</summary>

The budget is two. Both 11 and 17 exceed 7, so the modified arrow
goes to 4 while the original one goes to 11. Convergence from 4 alone
cannot certify the branch through 11. Our earlier trace separately
shows the original trajectory descending to 5.

</details>

Test the original shortcut map for a strict descent within a prescribed
number of steps. If the test fails, change the first step to a rounded-up
halving. The main example takes the budget to be the binary logarithm.
-/

namespace Collatz.Modification

/-- Check the lower bound x along a single pass from y, including time n. -/
private def stays (x : Nat) : Nat → Nat → Bool
  | 0, y => decide (x ≤ y)
  | n+1, y => if x ≤ y then stays x n (T y) else false

private theorem stays_iff (x n y : Nat) :
    stays x n y = true ↔ ∀ t, t ≤ n → x ≤ walk t y := by
  induction n generalizing y with
  | zero => simp [stays,walk,orbit]
  | succ n ih =>
    rw [stays]
    constructor
    · intro h t ht
      split at h
      · rename_i le
        cases t with
        | zero => exact le
        | succ t => exact (ih _).mp h t (by omega)
      · contradiction
    · intro h
      rw [ite_eq_left (show x ≤ y from h 0 (by omega))]
      exact (ih _).mpr (fun t ht => h (t+1) (by omega))

/-- Only inputs at least two with no strict drop in the budget are changed. -/
def ChangeAt (b : Nat → Nat) (x : Nat) : Prop := 2 ≤ x ∧ stays x (b x) x = true

instance (b : Nat → Nat) (x : Nat) : Decidable (ChangeAt b x) := by
  unfold ChangeAt
  infer_instance

theorem changeAt_iff (b : Nat → Nat) (x : Nat) :
    ChangeAt b x ↔ 2 ≤ x ∧ ∀ t, t ≤ b x → x ≤ walk t x := by
  rw [ChangeAt,stays_iff]

/-- Budgets only need to be positive and nondecreasing above one. -/
structure Budget (b : Nat → Nat) : Prop where
  pos : ∀ {x}, 2 ≤ x → 0 < b x
  mono : ∀ {x y}, 2 ≤ x → x ≤ y → b x ≤ b y

theorem log_budget : Budget Nat.log2 where
  pos := by
    intro x hx
    exact (Nat.le_log2 (by omega : x ≠ 0)).mpr hx
  mono := by
    intro x y hx le
    exact (Nat.le_log2 (by omega : y ≠ 0)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega : x ≠ 0)) le)

theorem Budget.odd {b : Nat → Nat} (hb : Budget b) {x : Nat} (h : ChangeAt b x) :
    x % 2 = 1 := by
  obtain ⟨hx,all⟩ := (changeAt_iff _ _).mp h
  have le : x ≤ T x := all 1 (hb.pos hx)
  unfold T at le
  split at le <;> omega

/-- The adaptive test uses floor(log₂ x) shortcut steps. -/
def Change (x : Nat) : Prop := ChangeAt Nat.log2 x

instance (x : Nat) : Decidable (Change x) := inferInstanceAs (Decidable (ChangeAt Nat.log2 x))

theorem change_iff (x : Nat) :
    Change x ↔ 2 ≤ x ∧ ∀ t, t ≤ Nat.log2 x → x ≤ walk t x :=
  changeAt_iff _ _

theorem Change.large {x : Nat} (h : Change x) : 2 ≤ x := ((change_iff x).mp h).1

theorem Change.walk_le {x t : Nat} (h : Change x) (ht : t ≤ Nat.log2 x) :
    x ≤ walk t x := ((change_iff x).mp h).2 t ht

theorem Change.odd {x : Nat} (h : Change x) : x % 2 = 1 := log_budget.odd h

/-- On a changed input the new value is ceil(x/2). -/
def stepWith (b : Nat → Nat) (x : Nat) : Nat :=
  if ChangeAt b x then (x+1)/2 else T x

/-- The modified shortcut using the floor binary logarithm of the input as its lookahead budget. -/
def step (x : Nat) : Nat := stepWith Nat.log2 x

variable {b : Nat → Nat}

theorem Budget.changed_iff (hb : Budget b) (x : Nat) :
    stepWith b x ≠ T x ↔ ChangeAt b x := by
  by_cases h : ChangeAt b x
  · have odd := hb.odd h
    have hx := ((changeAt_iff _ _).mp h).1
    rw [stepWith,ite_eq_left h,T,ite_eq_right (by omega)]
    exact ⟨fun _ => h,fun _ => by omega⟩
  · simp [stepWith,h]

theorem stepWith_formula (b : Nat → Nat) (x : Nat) :
    stepWith b x = if x%2 = 1 ∧ ¬ ChangeAt b x then (3*x+1)/2 else (x+1)/2 := by
  by_cases h : ChangeAt b x
  · simp [stepWith,h]
  · simp only [stepWith,h,ite_false,T,not_false_eq_true,and_true]
    split <;> split <;> omega

private theorem first_drop {x n : Nat} (miss : ¬ ∀ i, i ≤ n → x ≤ walk i x) :
    ∃ t, 0 < t ∧ t ≤ n ∧ walk t x < x ∧ ∀ i, i < t → x ≤ walk i x := by
  induction n with
  | zero => exact (miss (by simp [walk,orbit])).elim
  | succ n ih =>
    by_cases e : ∀ i, i ≤ n → x ≤ walk i x
    · refine ⟨n+1,Nat.succ_pos _,Nat.le_refl _,?_,fun i hi => e i (by omega)⟩
      apply Nat.lt_of_not_le
      intro le
      apply miss
      intro i hi
      by_cases eq : i = n+1
      · rwa [eq]
      · exact e i (by omega)
    · obtain ⟨t,pos,le,lt,all⟩ := ih e
      exact ⟨t,pos,by omega,lt,all⟩

/-- A first descent of the original map within budget is preserved pointwise.
At time i before the drop, the remaining t−i steps already witness descent
from the current input, whose budget is at least the original one. -/
theorem Budget.preserve (hb : Budget b) {x t : Nat} (hx : 2 ≤ x) (ht : t ≤ b x)
    (drop : walk t x < x) (first : ∀ i, i < t → x ≤ walk i x) :
    ∀ i, i ≤ t → orbit (stepWith b) i x = walk i x := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have le := first i hi
    have miss : ¬ ChangeAt b (walk i x) := by
      intro h
      have room := hb.mono hx le
      have e := ((changeAt_iff _ _).mp h).2 (t-i) (by omega)
      change walk i x ≤ orbit T (t-i) (orbit T i x) at e
      rw [← orbit_add,Nat.add_sub_of_le (by omega)] at e
      exact (Nat.not_le_of_lt drop) (Nat.le_trans le e)
    rw [orbit_succ,ih (by omega),stepWith,ite_eq_right miss]
    exact (orbit_succ T i x).symm

theorem Budget.descent (hb : Budget b) {x : Nat} (hx : 2 ≤ x) :
    ∃ t, 0 < t ∧ t ≤ b x ∧ orbit (stepWith b) t x < x := by
  by_cases h : ChangeAt b x
  · refine ⟨1,Nat.succ_pos _,hb.pos hx,?_⟩
    change stepWith b x < x
    rw [stepWith,ite_eq_left h]
    omega
  · obtain ⟨t,pos,ht,drop,first⟩ := first_drop (x := x) (n := b x)
      (fun e => h ((changeAt_iff _ _).mpr ⟨hx,e⟩))
    exact ⟨t,pos,ht,by rw [hb.preserve hx ht drop first t (Nat.le_refl _)]; exact drop⟩

theorem stepWith_pos (b : Nat → Nat) {x : Nat} (hx : 0 < x) : 0 < stepWith b x := by
  unfold stepWith
  split
  · omega
  · exact T_pos hx

/-- Each drop consumes at most the initial budget and lowers the current
positive input by at least one. -/
theorem Budget.convergence_bound (hb : Budget b) {x : Nat} (hx : 0 < x) :
    ∃ t ≤ (x-1)*b x, orbit (stepWith b) t x = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = 1
    · exact ⟨0,Nat.zero_le _,e⟩
    obtain ⟨t,_,le,lt⟩ := hb.descent (by omega : 2 ≤ x)
    have pos : ∀ i, 0 < orbit (stepWith b) i x := by
      intro i
      induction i with
      | zero => exact hx
      | succ i hi => rw [orbit_succ]; exact stepWith_pos b hi
    obtain ⟨i,hi,eq⟩ := ih _ lt (pos t)
    have rest : i ≤ (x-2)*b x := by
      by_cases done : orbit (stepWith b) t x = 1
      · simp [done] at hi
        rw [hi]
        exact Nat.zero_le _
      · have hy := pos t
        exact Nat.le_trans hi (Nat.mul_le_mul (by omega) (hb.mono (by omega) (Nat.le_of_lt lt)))
    have bound : (x-1)*b x = (x-2)*b x + b x := by
      rw [show x-1 = (x-2)+1 by omega,Nat.succ_mul]
    exact ⟨t+i,by omega,by rw [orbit_add]; exact eq⟩

theorem Budget.converges (hb : Budget b) : Conjecture (stepWith b) := by
  intro x hx
  obtain ⟨t,_,eq⟩ := hb.convergence_bound hx
  exact ⟨t,eq⟩

theorem stepWith_one (b : Nat → Nat) : stepWith b 1 = 2 := by
  rw [stepWith,ite_eq_right (fun h => by have := ((changeAt_iff _ _).mp h).1; omega)]
  rfl

theorem stepWith_two (b : Nat → Nat) : stepWith b 2 = 1 := by
  rw [stepWith_formula,ite_eq_right (by omega)]

theorem Budget.periodic (hb : Budget b) {x : Nat} (hx : 0 < x) :
    Periodic (stepWith b) x ↔ x = 1 ∨ x = 2 := by
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := hb.converges _ hx
    have back := hp.back i
    rw [hi] at back
    obtain ⟨t,rfl⟩ := back
    clear hp hx hi
    induction t with
    | zero => exact .inl rfl
    | succ t ih =>
      rw [orbit_succ]
      rcases ih with e | e
      · exact .inr (by rw [e,stepWith_one])
      · exact .inl (by rw [e,stepWith_two])
  · rintro (rfl | rfl)
    · exact ⟨2,by decide,by simp [orbit,stepWith_one,stepWith_two]⟩
    · exact ⟨2,by decide,by simp [orbit,stepWith_one,stepWith_two]⟩

/-- The original trajectory reaches one or the change set within the same
horizon, since the two orbits agree until the first changed point. -/
theorem Budget.hit_bound (hb : Budget b) {x : Nat} (hx : 0 < x) :
    ∃ i ≤ (x-1)*b x, walk i x = 1 ∨ ChangeAt b (walk i x) := by
  obtain ⟨t,ht,e⟩ := hb.convergence_bound hx
  by_cases h : ∃ i, i < t ∧ ChangeAt b (walk i x)
  · obtain ⟨i,hi,mem⟩ := h
    exact ⟨i,by omega,.inr mem⟩
  · have same : ∀ i, i ≤ t → walk i x = orbit (stepWith b) i x := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        have miss : ¬ ChangeAt b (walk i x) := fun mem => h ⟨i,hi,mem⟩
        rw [orbit_succ (stepWith b),← ih (by omega),stepWith,ite_eq_right miss]
        exact orbit_succ T i x
    exact ⟨t,ht,.inl ((same t (Nat.le_refl _)).trans e)⟩

/-- The original orbit visits the change set even for an arbitrary budget.
A missed test supplies a smaller nonconvergent start. -/
theorem hitWith (b : Nat → Nat) {x : Nat} (hx : 0 < x) (hn : ¬ Reaches T x 1) :
    ∃ t, ChangeAt b (walk t x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have ne : x ≠ 1 := fun e => hn ⟨0,e⟩
    by_cases h : ChangeAt b x
    · exact ⟨0,h⟩
    obtain ⟨i,_,_,lt,_⟩ := first_drop (x := x) (n := b x)
      (fun e => h ((changeAt_iff _ _).mpr ⟨by omega,e⟩))
    have no : ¬ Reaches T (walk i x) 1 := fun e => hn (Reaches.trans ⟨i,rfl⟩ e)
    obtain ⟨j,hit⟩ := ih _ lt (walk_pos hx i) no
    exact ⟨i+j,by rw [walk,orbit_add]; exact hit⟩

theorem recurrentWith (b : Nat → Nat) {x : Nat} (hx : 0 < x) (hn : ¬ Reaches T x 1) (n : Nat) :
    ∃ i, n < i ∧ ChangeAt b (walk i x) := by
  have no : ¬ Reaches T (walk (n+1) x) 1 := fun e => hn (Reaches.trans ⟨n+1,rfl⟩ e)
  obtain ⟨i,hit⟩ := hitWith b (walk_pos hx _) no
  exact ⟨n+1+i,by omega,by rw [walk,orbit_add]; exact hit⟩

theorem sufficientWith (b : Nat → Nat) :
    (∀ x, ChangeAt b x → Reaches T x 1) ↔ CollatzConjecture := by
  rw [conjecture_iff]
  constructor
  · intro h x hx
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hit⟩ := hitWith b hx hn
    exact hn (Reaches.trans ⟨i,rfl⟩ (h _ hit))
  · intro h x hit
    have hx := ((changeAt_iff _ _).mp hit).1
    exact h x (by omega)

theorem changed_iff (x : Nat) : step x ≠ T x ↔ Change x := log_budget.changed_iff x

theorem descent {x : Nat} (hx : 2 ≤ x) :
    ∃ t, 0 < t ∧ t ≤ Nat.log2 x ∧ orbit step t x < x := log_budget.descent hx

theorem convergence_bound {x : Nat} (hx : 0 < x) :
    ∃ t ≤ (x-1)*Nat.log2 x, orbit step t x = 1 := log_budget.convergence_bound hx

theorem converges : Conjecture step := log_budget.converges

theorem periodic {x : Nat} (hx : 0 < x) :
    Periodic step x ↔ x = 1 ∨ x = 2 := log_budget.periodic hx

theorem hit_bound {x : Nat} (hx : 0 < x) :
    ∃ i ≤ (x-1)*Nat.log2 x, walk i x = 1 ∨ Change (walk i x) := log_budget.hit_bound hx

theorem recurrent {x : Nat} (hx : 0 < x) (hn : ¬ Reaches T x 1) (n : Nat) :
    ∃ i, n < i ∧ Change (walk i x) := recurrentWith Nat.log2 hx hn n

theorem sufficient : (∀ x, Change x → Reaches T x 1) ↔ CollatzConjecture :=
  sufficientWith Nat.log2

end Collatz.Modification
