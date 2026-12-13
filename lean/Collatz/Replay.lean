import Collatz.Ternary
import Collatz.SkipShift
import Collatz.Dynamics

/-!
# Arbitrary finite choices of expansion outside the shifted guard

Request any finite string of expansion factors. Each letter asks that the next
index be between twice and three times the current one, or between seven and
eight times it (`Replay.Factor`). The path must also stay in certain residue
classes (`Replay.Good`) that avoid the guard defined next. Meeting every
request in order is the predicate `Replay.Plays`.

Arbitrarily large common starts meet the requests under $F$, both compressed
maps and both versions with the guard skipped. We can require them all to
terminate (`Replay.terminating`). For each fixed request and lower bound on
the start, the original shortcut from $27k+20$ can even have any sufficiently
large first hitting time of 1 with the same fixed count of odd inputs. Such
growth is compatible with eventual convergence.
-/

namespace Collatz.Replay
open Shifted

/-- A retained index whose shift by 45 has exactly seven factors of two and one factor of three. -/
def Good (k : Nat) : Prop :=
  Selected.H k ∧ (k+45)%256 = 128 ∧ (k+45)%9 = 6

/-- A false bit prescribes growth by a factor strictly between 2 and 3. A true bit
prescribes a factor strictly between 7 and 8. -/
def Factor (b : Bool) (k j : Nat) : Prop :=
  if b then 7*k < j ∧ j < 8*k else 2*k < j ∧ j < 3*k

/-- Read the requested growth intervals in order, checking `Replay.Good` at every
vertex, including the last. -/
def Plays (f : Nat → Nat) : List Bool → Nat → Prop
  | [], k => Good k
  | b::bs, k => Good k ∧ Factor b k (f k) ∧ Plays f bs (f k)

private def start (b : Bool) := if b then 9786707 else 1398099
private def result (b : Bool) := if b then 75331761 else 3587226
private def stride (b : Bool) := if b then 129140163 else 43046721
private def d : Nat := 16777216

private theorem branch (b : Bool) (r : Nat) :
    indexStep (start b + d*r) = result b + stride b*r := by
  cases b
  · have h := (index_branch 1398099 r (by decide) (by decide)).2
    rw [show gap (point 1398099) = 24 by decide,
        show oddCount 24 (point 1398099) = 16 by decide,
        show indexStep 1398099 = 3587226 by decide] at h
    exact h
  · have h := (index_branch 9786707 r (by decide) (by decide)).2
    rw [show gap (point 9786707) = 24 by decide,
        show oddCount 24 (point 9786707) = 17 by decide,
        show indexStep 9786707 = 75331761 by decide] at h
    exact h

private theorem good_branch (b : Bool) (r : Nat) (h : (start b + d*r)%9 = 6) :
    Good (start b + d*r) ∧ Factor b (start b + d*r) (indexStep (start b + d*r)) := by
  have hn : 0 < start b + d*r ∧ (start b + d*r)%128 = 83 ∧
      (start b + d*r + 45)%256 = 128 ∧
      start b + d*r ≤ result b + stride b*r ∧
      Factor b (start b + d*r) (result b + stride b*r) := by
    cases b <;> simp [Factor,start,d,result,stride] <;> omega
  rw [branch]
  obtain ⟨p,a,c,le,f⟩ := hn
  exact ⟨⟨⟨a,⟨⟨start b + d*r,Nat.lt_succ_of_le (by rw [branch]; exact le)⟩,p,rfl⟩⟩,c,by omega⟩,f⟩

-- Every progression with odd stride intersects every binary cylinder.
private theorem meet {s : Nat} (odd : s%2 = 1) (n x a : Nat) (lt : a < 2^n) :
    ∃ m l, x + s*m = a + 2^n*l := by
  induction n generalizing x a with
  | zero => exact ⟨0,x, by simp at lt; simp [show a = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨p,par⟩ : ∃ p, (x+s*p)%2 = a%2 := by
      by_cases h : x%2 = a%2
      · exact ⟨0,by simp [h]⟩
      · exact ⟨1,by rw [Nat.mul_one]; omega⟩
    rw [Nat.pow_succ'] at lt
    obtain ⟨m,l,e⟩ := ih ((x+s*p)/2) (a/2) (by omega)
    refine ⟨p+2*m,l,?_⟩
    rw [Nat.mul_add, Nat.mul_left_comm s 2,Nat.pow_succ',Nat.mul_assoc]
    omega

private theorem choose (b : Bool) (x s : Nat) (odd : s%2 = 1) :
    ∃ m l, x + s*m = start b + d*l :=
  meet odd 24 x (start b) (by cases b <;> decide)

private theorem realize (word : List Bool) (x s : Nat) (hx : x%9 = 6)
    (hs : s%9 = 0) (odd : s%2 = 1) :
    ∃ m, ∀ u, Plays indexStep word (x+s*(m+2^(24*(word.length+1))*u)) := by
  have res (m : Nat) : (x+s*m)%9 = 6 := by
    rw [Nat.add_mod, Nat.mul_mod, hx, hs]; simp
  induction word generalizing x s with
  | nil =>
    obtain ⟨m,l,e⟩ := choose false x s odd
    refine ⟨m,?_⟩
    intro u
    have eq : x+s*(m+d*u) = start false+d*(l+s*u) := by
      rw [Nat.mul_add s,← Nat.add_assoc,e,Nat.mul_left_comm s d,Nat.mul_add d,Nat.add_assoc]
    change Good (x+s*(m+d*u))
    rw [eq]
    exact (good_branch false (l+s*u) (eq ▸ res (m+d*u))).1
  | cons b bs ih =>
    obtain ⟨m,l,e⟩ := choose b x s odd
    have h₁ : (result b + stride b*l)%9 = 6 := by cases b <;> simp [result,stride] <;> omega
    have h₂ : (stride b*s)%9 = 0 := by rw [Nat.mul_mod,hs]; simp
    have h₃ : (stride b*s)%2 = 1 := by
      rw [Nat.mul_mod,odd]; cases b <;> decide
    obtain ⟨t,ht⟩ := ih _ _ h₁ h₂ h₃ (by
      intro u; rw [Nat.add_mod,Nat.mul_mod,h₁,h₂]; simp)
    refine ⟨m+d*t,?_⟩
    intro u
    let v := t+2^(24*(bs.length+1))*u
    have width : 24*((b::bs).length+1) = 24+24*(bs.length+1) := by simp; omega
    have shift : m+d*t+2^(24*((b::bs).length+1))*u = m+d*v := by
      rw [width,Nat.pow_add,Nat.mul_assoc (2^24),Nat.add_assoc]
      exact congrArg (m+·) (Nat.mul_add d t _).symm
    have eq : x+s*(m+d*v) = start b+d*(l+s*v) := by
      rw [Nat.mul_add s, ← Nat.add_assoc,e,Nat.mul_left_comm s d,
        Nat.mul_add d, Nat.add_assoc]
    have h := good_branch b (l+s*v) (eq ▸ res (m+d*v))
    rw [shift,eq,Plays]
    refine ⟨h.1,h.2,?_⟩
    rw [branch,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc]
    exact ht u

theorem Plays.first {w : List Bool} {k : Nat} (h : Plays indexStep w k) : Good k := by
  cases w with
  | nil => exact h
  | cons => exact h.1

private theorem transfer (f : Nat → Nat)
    (agree : ∀ k, Good (indexStep k) → f k = indexStep k)
    {w : List Bool} {k : Nat} (h : Plays indexStep w k) : Plays f w k := by
  induction w generalizing k with
  | nil => exact h
  | cons b bs ih =>
    rw [Plays] at *
    rw [agree k h.2.2.first]
    exact ⟨h.1,h.2.1,ih h.2.2⟩

private theorem fixed (k : Nat) (h : Good (indexStep k)) : SingleClass.R k = indexStep k :=
  SingleClass.direct.normalize_fixed ((SingleClass.kept _).mpr (.inr h.1.1))

private theorem fixedH (k : Nat) (h : Good (indexStep k)) :
    Selected.direct.retainedStep k = indexStep k :=
  Selected.direct.normalize_fixed (fun e => e.2 h.1)

private theorem inactive {j : Nat} (h : Good j) : ¬ active j := by
  have := h.2.1
  unfold active
  omega

/-- An entire progression realizes the same finite choices. The extra
block of 24 bits enforces the final good vertex. -/
theorem progression (w : List Bool) (L : Nat) :
    ∃ k, L ≤ k ∧ ∀ u, let j := k + 2^(24*(w.length+1))*(9*u)
      Plays indexStep w j ∧ Plays SingleClass.R w j ∧
      Plays Selected.direct.retainedStep w j ∧ Plays compress.step w j ∧
      Plays compressH.step w j := by
  obtain ⟨m,h⟩ := realize w (9*L+6) 9 (by omega) (by decide) (by decide)
  refine ⟨9*L+6+9*m,by omega,?_⟩
  intro u
  specialize h u
  rw [Nat.mul_add 9,Nat.mul_left_comm 9 (2^_),← Nat.add_assoc] at h
  refine ⟨h,transfer _ fixed h,transfer _ fixedH h,
    transfer _ ?_ h,transfer _ ?_ h⟩
  · intro k a
    rw [Acceleration.step,fixed k a,compress.skip_fixed (inactive a)]
  · intro k a
    rw [Acceleration.step,fixedH k a,compressH.skip_fixed (inactive a)]

/-- Every finite word occurs arbitrarily far out, simultaneously for five maps.
This has no infinite-path quantifier. -/
theorem arbitrary (w : List Bool) (L : Nat) :
    ∃ k, L ≤ k ∧ Plays indexStep w k ∧ Plays SingleClass.R w k ∧
      Plays Selected.direct.retainedStep w k ∧ Plays compress.step w k ∧
      Plays compressH.step w k := by
  obtain ⟨k,h,p⟩ := progression w L
  exact ⟨k,h,by simpa using p 0⟩

/-- Every finite expansion word occurs arbitrarily far out on a common
start from which all five maps terminate. Fix one odd count and
choose any sufficiently large exact first hitting time for T. -/
theorem terminating (w : List Bool) (L : Nat) :
    ∃ A O : Nat, ∀ t ≥ A, ∃ k, L ≤ k ∧ walk t (point k) = 1 ∧
      oddCount t (point k) = O ∧ (∀ i < t, 1 < walk i (point k)) ∧
      Reaches indexStep k 0 ∧ Reaches SingleClass.R k 0 ∧
      Reaches Selected.direct.retainedStep k 0 ∧ Reaches compress.step k 0 ∧
      Reaches compressH.step k 0 ∧
      Plays indexStep w k ∧ Plays SingleClass.R w k ∧
      Plays Selected.direct.retainedStep w k ∧ Plays compress.step w k ∧
      Plays compressH.step w k := by
  obtain ⟨k,le,all⟩ := progression w L
  let n := 24*(w.length+1)
  obtain ⟨A,atTime⟩ := Ternary.prescribed n 5 (point k) 1 0 (by decide)
  refine ⟨n+A,oddCount n (point k) + 1,?_⟩
  intro t ht
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ t by omega)
  obtain ⟨m,_,term,od,first⟩ := atTime s (by omega)
  have eq : point (k+2^n*(9*m)) = point k + 2^n*(3^5*m) := by
    unfold point
    rw [Nat.mul_add,Nat.mul_left_comm 27 (2^n),← Nat.mul_assoc 27 9,
      show 27*9 = 3^5 by decide]
    omega
  rw [← eq] at term od first
  have h := (index_reaches_zero_iff _).mpr ⟨n+s,term⟩
  exact ⟨_,by omega,term,od,first,h,(SingleClass.reaches_iff _).mpr h,
    (Selected.direct.reaches_iff _).mpr h,(reaches _).mpr h,(reachesH _).mpr h,all m⟩

end Collatz.Replay
