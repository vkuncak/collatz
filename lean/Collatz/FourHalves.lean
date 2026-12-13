import Collatz.AdjacentLanding

/-!
# A smaller source after four initial halvings

A least failing section point cannot be divisible by 16. The proof
constructs a smaller section point whose walk meets it. Translating back
to indices gives a residue exclusion by solving
$27k+20\equiv0\pmod{16}$. The word “least” does real work here. A
merger transfers convergence from the smaller source only once we know
that source converges.

For every x = 20 mod 27 divisible by 16 we find a smaller positive
member of the same section with a common future point. The finite
part checks inverse paths on two lists of 27 arithmetic progressions.
The adjacent-run lemma handles unbounded forward clocks.
-/

namespace Collatz

/-- A smaller positive section value reaches a point on the trajectory from $x$.
The two arrival times may differ. -/
def HasSmallerMeeting (x : Nat) : Prop :=
  ∃ y z, 0 < y ∧ y < x ∧ InS y ∧ Reaches T x z ∧ Reaches T y z

namespace FourHalves

/-- A smaller section member has the same first positive landing as the target. -/
private def Before (limit target : Nat) : Prop :=
  ∃ y, 0 < y ∧ y < limit ∧ InS y ∧ landing y = landing target

private theorem extend {a w v d n : Nat} (src : Before a w)
    (safe : 1 < v ∧ v%27 ≠ 20 ∧ d%27 = 0) (e : T w = v+d*n) :
    Before a (v+d*n) := by
  obtain ⟨y,hy,hlt,hs,eq⟩ := src
  refine ⟨y,hy,hlt,hs,eq.trans ?_⟩
  rw [← entry_T w,e]
  exact entry_step (by omega) (by
    unfold InS
    rw [Nat.add_mod, Nat.mul_mod, safe.2.2, Nat.zero_mul]
    omega)

-- Each inverse letter acts on both the constant and the slope.
-- Requiring the odd inverse to be integral for both coefficients
-- makes the same proof valid for every parameter n.
private inductive BackStep where
  | E
  | O
open BackStep

private def test (a b : Nat) : List BackStep → Nat → Nat → Bool
  | [], v, d => decide (0 < v ∧ v < a ∧ d ≤ b ∧ v % 27 = 20 ∧ d % 27 = 0)
  | E :: tail, v, d =>
      decide (1 < v ∧ v%27 ≠ 20 ∧ d%27 = 0) && test a b tail (2*v) (2*d)
  | O :: tail, v, d =>
      decide (1 < v ∧ v%27 ≠ 20 ∧ d%27 = 0) && decide (v % 3 = 2 ∧ d % 3 = 0) &&
      test a b tail ((2*v-1)/3) (2*d/3)

private theorem sound {a b v d : Nat} {w : List BackStep}
    (ok : test a b w v d = true) (n : Nat) :
    Before (a+b*n) (v+d*n) := by
  induction w generalizing v d with
  | nil =>
    simp only [test, decide_eq_true_eq] at ok
    obtain ⟨hv,hlt,hd,hS,hD⟩ := ok
    refine ⟨_, by omega, Nat.add_lt_add_of_lt_of_le hlt (Nat.mul_le_mul_right n hd),
      ?_, rfl⟩
    simp [InS, Nat.add_mod, Nat.mul_mod, hS, hD]
  | cons step tail ih =>
    cases step with
    | E =>
      simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
      refine extend (ih ok.2) ok.1 ?_
      change T (2*v+2*d*n) = _
      rw [Nat.mul_assoc]
      unfold T
      split <;> omega
    | O =>
      simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨safe,hv,hd⟩,h⟩ := ok
      refine extend (ih h) safe ?_
      change T ((2*v-1)/3+2*d/3*n) = _
      have e : 3*((2*d/3)*n) = 2*(d*n) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 3*(2*d/3) = 2*d by omega]
      unfold T
      split <;> omega

private def somePath (a b v d : Nat) (paths : List (List BackStep)) : Bool :=
  paths.any (fun w => test a b w v d)

private theorem somePath_sound {a b v d : Nat} {paths : List (List BackStep)}
    (ok : somePath a b v d paths = true) (n : Nat) :
    Before (a+b*n) (v+d*n) := by
  obtain ⟨w,_,h⟩ := List.any_eq_true.mp ok
  exact sound h n

-- For u = 35 + 54*i + 1458*n test the direct source first.
-- Otherwise both neighboring lengths of the odd run must be covered.
private def oddCell (i : Nat) : Bool :=
  let u := 35+54*i
  somePath (16*u) (16*1458) u 1458
    [[O,E,E], [O,E,E,O,E], [O,E,E,E,E,O], [O,E,E,O,E,E,E], [O,E,E,E,E,O,O,E]] ||
  (somePath (16*u) (16*1458) ((u-1)/2) 729
    [[O], [O,O,E,E,E,O,E], [O,E,E,O,E,E,O,E,E]] &&
   somePath (16*u) (16*1458) (2*u+1) 2916
    [[O], [O,O,E], [O,E,E,O,E,E]])

-- With six halvings it suffices to go backwards directly from x/64.
private def sixCell (i : Nat) : Bool :=
  let v := 2+27*i
  somePath (64*v) (64*729) v 729
    [[O,E], [E,E,O,E,E], [O,E,E,E,O], [O,E,O,E,E,E], [O,E,O,E,E,E,O,E],
     [O,E,E,E,O,O,E], [O,E,E,E,O,E,E,O,E,E]]

private theorem oddTable : (List.range 27).all oddCell = true := by decide +kernel
private theorem sixTable : (List.range 27).all sixCell = true := by decide +kernel

private theorem double {v : Nat} (hv : 1 < v) (hs : v%27 ≠ 20) :
    landing (2*v) = landing v := by
  rw [← entry_T (2*v),show T (2*v) = v by simp [T]]
  exact entry_step hv hs

private theorem halfFour {u : Nat} (h : u%27 = 8) :
    landing (16*u) = landing u := by
  have step {c : Nat} (hc : 1 < c*u) (hs : c*u%27 ≠ 20) :
      landing ((2*c)*u) = landing (c*u) := by
    rw [Nat.mul_assoc]; exact double hc hs
  exact (step (c := 8) (by omega) (by omega)).trans
    ((step (c := 4) (by omega) (by omega)).trans
      ((step (c := 2) (by omega) (by omega)).trans (double (by omega) (by omega))))

private def Reduction (x : Nat) : Prop :=
  ∃ y, 0 < y ∧ y < x ∧ InS y ∧ (landing x = y ∨ landing x = landing y)

private theorem via {x u : Nat} (h : Before x u) (e : landing x = landing u) :
    Reduction x := by
  obtain ⟨y,hy,hlt,hs,eq⟩ := h
  exact ⟨y,hy,hlt,hs,.inr (e.trans eq.symm)⟩

private theorem reindex {a b c d : Nat} (h : Before a b)
    (ha : a = c) (hb : b = d) : Before c d := ha ▸ hb ▸ h

private theorem oddCase (u : Nat) (hu : u%27 = 8) (odd : u%2 = 1) :
    Reduction (16*u) := by
  have out := halfFour hu
  obtain ⟨i,hi,n,eq⟩ : ∃ i, i < 27 ∧ ∃ n, u = 35+54*i+1458*n := by
    exact ⟨(u/54)%27,by omega,u/1458,by omega⟩
  have ok := List.all_eq_true.mp oddTable i (List.mem_range.mpr hi)
  simp only [oddCell, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with h | ⟨lo,up⟩
  · have h' : Before (16*u) u := by
      exact reindex (somePath_sound h n) (by omega) (by omega)
    exact via h' out
  · have hl : Before (16*u) ((u-1)/2) := by
      exact reindex (somePath_sound lo n) (by omega) (by omega)
    have hh : Before (16*u) (2*u+1) := by
      exact reindex (somePath_sound up n) (by omega) (by omega)
    have start : landing (16*u) = entry u :=
      out.trans (entry_step (by omega) (by unfold InS; omega)).symm
    rcases adjacent_entry hu odd with eq | eq
    · exact via hl ((start.trans eq).trans (entry_step (by omega) (by unfold InS; omega)))
    · exact via hh ((start.trans eq).trans (entry_step (by omega) (by unfold InS; omega)))

private theorem sixCase (v : Nat) (hv : v%27 = 2) :
    Reduction (64*v) := by
  obtain ⟨i,hi,n,eq⟩ : ∃ i, i < 27 ∧ ∃ n, v = 2+27*i+729*n := by
    exact ⟨(v/27)%27,by omega,v/729,by omega⟩
  have ok := List.all_eq_true.mp sixTable i (List.mem_range.mpr hi)
  unfold sixCell at ok
  have h : Before (64*v) v := by
    exact reindex (somePath_sound ok n) (by omega) (by omega)
  apply via h
  rw [show 64*v = 16*(4*v) by omega,halfFour (by omega),
      show 4*v = 2*(2*v) by omega,double (by omega) (by omega),double (by omega) (by omega)]

private theorem fiveCase (v : Nat) (hv : v%27 = 4) (odd : v%2 = 1) :
    Reduction (32*v) := by
  have e : T v = (3*v+1)/2 := by simp [T, odd]
  have hs : InS (T v) := by unfold InS; omega
  refine ⟨T v,T_pos (by omega),by omega,hs,.inl ?_⟩
  rw [show 32*v = 16*(2*v) by omega,halfFour (by omega),double (by omega) (by omega)]
  exact entry_inS hs

/-- A single landing suffices on the source and at most one on the smaller side. -/
theorem first {x : Nat} (hs : InS x) (h : x % 16 = 0) :
    ∃ y, 0 < y ∧ y < x ∧ InS y ∧ (landing x = y ∨ landing x = landing y) := by
  unfold InS at hs
  by_cases d : x%32 = 0
  · by_cases more : x%64 = 0
    · have e : x = 64*(x/64) := by omega
      exact e.symm ▸ sixCase (x/64) (by omega)
    · have e : x = 32*(x/32) := by omega
      exact e.symm ▸ fiveCase (x/32) (by omega) (by omega)
  · have e : x = 16*(x/16) := by omega
    exact e.symm ▸ oddCase (x/16) (by omega) (by omega)

/-- Every such member has a strictly smaller meeting partner. -/
theorem smaller {x : Nat} (hs : InS x) (h : x % 16 = 0) : HasSmallerMeeting x := by
  obtain ⟨y,hy,hlt,s,hit⟩ := first hs h
  refine ⟨y,landing x,hy,hlt,s,⟨gap x,rfl⟩,?_⟩
  rcases hit with e | e
  · exact ⟨0,e.symm⟩
  · exact ⟨gap y,e.symm⟩

/-- A least failure in the section has at most three initial halvings. -/
theorem least {x : Nat} (hs : InS x) (fails : ¬Reaches T x 1)
    (prior : ∀ y, 0 < y → y < x → InS y → Reaches T y 1) : x % 16 ≠ 0 := by
  intro h
  obtain ⟨y,z,hy,hlt,hs',⟨i,hi⟩,⟨j,hj⟩⟩ := smaller hs h
  exact fails (reaches_one_of_merger (hi.trans hj.symm) (prior y hy hlt hs'))

/-- The section remains sufficient after removing one in sixteen indices. -/
theorem sufficient_iff : CollatzConjecture ↔
    ∀ x, InS x → x % 16 ≠ 0 → Reaches T x 1 := by
  rw [Collatz.sufficient]
  constructor
  · exact fun h x hs _ => h x hs
  intro h x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hs
    apply Classical.byContradiction
    intro fail
    have hm := least hs fail (fun y _ lt hy => ih y lt hy)
    exact fail (h x hs hm)

theorem deleted_iff (k : Nat) : point k % 16 = 0 ↔ k % 16 = 4 := by
  unfold point
  have h := Nat.mod_lt k (show 0 < 16 by decide)
  omega

/-- In landing coordinates, the excluded inputs are precisely 4 mod 16. -/
theorem index_least {k : Nat} (fails : ¬ Reaches indexStep k 0)
    (prior : ∀ j, j < k → Reaches indexStep j 0) : k % 16 ≠ 4 := by
  rw [index_reaches_zero_iff] at fails
  rw [Ne, ← deleted_iff]
  apply least (point_mem k) fails
  intro y _ lt hy
  have ly : y / 27 < k := by
    unfold point at lt
    unfold InS at hy
    omega
  have h := (index_reaches_zero_iff _).mp (prior _ ly)
  rwa [point_index hy] at h

/-- One application of F either descends or repeats an earlier image. -/
theorem index_first {k : Nat} (hk : k%16 = 4) :
    ∃ j, j < k ∧ (indexStep k = j ∨ indexStep k = indexStep j) := by
  obtain ⟨y,_,lt,hy,hit⟩ := first (point_mem k) ((deleted_iff k).mpr hk)
  refine ⟨y/27, ?_, ?_⟩
  · unfold point at lt
    unfold InS at hy
    omega
  · unfold indexStep
    rw [point_index hy]
    rcases hit with e | e
    · exact .inl (congrArg (·/27) e)
    · exact .inr (congrArg (·/27) e)

/-- If the image does not descend, an earlier representative of that same
fiber already lies outside the entire deleted progression. -/
theorem earlier_image {k : Nat} (hk : k%16 = 4) (high : k ≤ indexStep k) :
    ∃ j, j < k ∧ j%16 ≠ 4 ∧ indexStep j = indexStep k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨j,lt,h | eq⟩ := index_first hk
    · omega
    by_cases rem : j%16 = 4
    · obtain ⟨i,li,hi,e⟩ := ih j lt rem (by omega)
      exact ⟨i,by omega,hi,e.trans eq.symm⟩
    · exact ⟨j,lt,rem,eq.symm⟩

theorem index_sufficient_iff : CollatzConjecture ↔
    ∀ k, k % 16 ≠ 4 → Reaches indexStep k 0 := by
  rw [sufficient_iff]
  constructor
  · intro h k hk
    exact (index_reaches_zero_iff _).mpr
      (h _ (point_mem k) (mt (deleted_iff k).mp hk))
  intro h x hx hn
  have h' : x / 27 % 16 ≠ 4 := by rw [Ne, ← deleted_iff, point_index hx]; exact hn
  have hy := (index_reaches_zero_iff _).mp (h _ h')
  rwa [point_index hx] at hy

end FourHalves
end Collatz
