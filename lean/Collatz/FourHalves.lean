import Collatz.Adjacent
import Collatz.Index

/-! # A smaller source after four initial halvings

For every x = 20 mod 27 divisible by 16 we find a smaller positive
member of the same section with a common future point. The finite
part checks inverse paths on two lists of 27 arithmetic progressions.
The adjacent-run lemma handles unbounded forward clocks.
-/

namespace Collatz

def HasSmallerMeeting (x : Nat) : Prop :=
  ∃ y z, 0 < y ∧ y < x ∧ InS y ∧ Reaches T x z ∧ Reaches T y z

namespace FourHalves

/-- The affine target v + d*n has a predecessor in S below a + b*n. -/
private def Before (limit target : Nat) : Prop :=
  ∃ y, 0 < y ∧ y < limit ∧ InS y ∧ Reaches T y target

-- Each inverse letter acts on both the constant and the slope.
-- Requiring the odd inverse to be integral for both coefficients
-- makes the same proof valid for every parameter n.
private inductive BackStep where
  | E
  | O
open BackStep

private def test (a b : Nat) : List BackStep → Nat → Nat → Bool
  | [], v, d => decide (0 < v ∧ v < a ∧ d ≤ b ∧ v % 27 = 20 ∧ d % 27 = 0)
  | E :: tail, v, d => test a b tail (2*v) (2*d)
  | O :: tail, v, d =>
      decide (v % 3 = 2 ∧ d % 3 = 0) &&
      test a b tail ((2*v-1)/3) (2*d/3)

private theorem sound {a b v d : Nat} {w : List BackStep}
    (ok : test a b w v d = true) (n : Nat) :
    Before (a+b*n) (v+d*n) := by
  induction w generalizing v d with
  | nil =>
    simp only [test, decide_eq_true_eq] at ok
    obtain ⟨hv,hlt,hd,hS,hD⟩ := ok
    refine ⟨_, by omega, Nat.add_lt_add_of_lt_of_le hlt (Nat.mul_le_mul_right n hd),
      ?_, 0, rfl⟩
    simp [InS, Nat.add_mod, Nat.mul_mod, hS, hD]
  | cons step tail ih =>
    cases step with
    | E =>
      obtain ⟨y,hy,hlt,hS,path⟩ := ih ok
      refine ⟨y,hy,hlt,hS,path.trans ⟨1,?_⟩⟩
      change T (2*v+2*d*n) = _
      rw [Nat.mul_assoc]
      unfold T
      split <;> omega
    | O =>
      simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨hv,hd⟩,h⟩ := ok
      obtain ⟨y,hy,hlt,hS,path⟩ := ih h
      refine ⟨y,hy,hlt,hS,path.trans ⟨1,?_⟩⟩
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

private theorem via {x z v : Nat} (out : Reaches T x z) (src : Before x v)
    (into : Reaches T v z) : HasSmallerMeeting x := by
  obtain ⟨y,hy,hlt,hs,h⟩ := src
  exact ⟨y,z,hy,hlt,hs,out,h.trans into⟩

private theorem halves (k u : Nat) : Reaches T (2^k*u) u := by
  induction k with
  | zero => exact ⟨0, by simp [orbit]⟩
  | succ k ih =>
    have e : T (2^(k+1)*u) = 2^k*u := by
      rw [Nat.pow_succ',Nat.mul_assoc]
      unfold T
      split <;> omega
    exact Reaches.trans ⟨1,e⟩ ih

private theorem reindex {a b c d : Nat} (h : Before a b)
    (ha : a = c) (hb : b = d) : Before c d := ha ▸ hb ▸ h

private theorem oddCase (u : Nat) (hu : u%27 = 8) (odd : u%2 = 1) :
    HasSmallerMeeting (16*u) := by
  have out : Reaches T (16*u) u := halves 4 u
  obtain ⟨i,hi,n,eq⟩ : ∃ i, i < 27 ∧ ∃ n, u = 35+54*i+1458*n := by
    exact ⟨(u/54)%27,by omega,u/1458,by omega⟩
  have ok := List.all_eq_true.mp oddTable i (List.mem_range.mpr hi)
  simp only [oddCell, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with h | ⟨lo,up⟩
  · have h' : Before (16*u) u := by
      exact reindex (somePath_sound h n) (by omega) (by omega)
    exact via out h' ⟨0,rfl⟩
  · have hl : Before (16*u) ((u-1)/2) := by
      exact reindex (somePath_sound lo n) (by omega) (by omega)
    have hh : Before (16*u) (2*u+1) := by
      exact reindex (somePath_sound up n) (by omega) (by omega)
    obtain ⟨r,w,e,hw⟩ := split_twos_odd (x := (u+1)/2) (by omega)
    have fact : u+1 = 2^(r+1)*w := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
    rcases adjacent_merger fact hw (Nat.succ_pos r) with e | e
    · exact via (out.trans ⟨r+1+2,e⟩) hl ⟨r+1+1,rfl⟩
    · exact via (out.trans ⟨r+1+2,e⟩) hh ⟨r+1+3,rfl⟩

private theorem sixCase (v : Nat) (hv : v%27 = 2) :
    HasSmallerMeeting (64*v) := by
  obtain ⟨i,hi,n,eq⟩ : ∃ i, i < 27 ∧ ∃ n, v = 2+27*i+729*n := by
    exact ⟨(v/27)%27,by omega,v/729,by omega⟩
  have ok := List.all_eq_true.mp sixTable i (List.mem_range.mpr hi)
  unfold sixCell at ok
  have h : Before (64*v) v := by
    exact reindex (somePath_sound ok n) (by omega) (by omega)
  exact via (halves 6 v) h ⟨0,rfl⟩

private theorem fiveCase (v : Nat) (hv : v%27 = 4) (odd : v%2 = 1) :
    HasSmallerMeeting (32*v) := by
  have m : Reaches T (32*v) v := halves 5 v
  have e : T v = (3*v+1)/2 := by simp [T, odd]
  refine ⟨T v,T v,T_pos (by omega),?_,?_,m.trans ⟨1,rfl⟩,0,rfl⟩
  · omega
  · unfold InS
    rw [e]
    omega

/-- Every section member divisible by 16 meets a smaller member. -/
theorem smaller {x : Nat} (hs : InS x) (h : x % 16 = 0) : HasSmallerMeeting x := by
  unfold InS at hs
  by_cases d : x%32 = 0
  · by_cases more : x%64 = 0
    · have e : x = 64*(x/64) := by omega
      exact e.symm ▸ sixCase (x/64) (by omega)
    · have e : x = 32*(x/32) := by omega
      exact e.symm ▸ fiveCase (x/32) (by omega) (by omega)
  · have e : x = 16*(x/16) := by omega
    exact e.symm ▸ oddCase (x/16) (by omega) (by omega)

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
