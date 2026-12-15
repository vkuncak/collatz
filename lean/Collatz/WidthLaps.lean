import Collatz.WidthStep

/-!
# All rotations suffice

Cut $u$ anywhere into two consecutive pieces $v,z$
and consider $zv$. This is the same proposed lap
begun just after $v$. A real machine lap can
certainly start there (`Width.cut`).

Conversely suppose every cut fits (`Width.allCuts`).
Start at the unique candidate for $u$ and use
the transition argument once per letter. The
parities match and after the last letter the
candidate is again the one for $u$
(`Width.lap_iff`). This proves sufficiency without
testing any other starting numbers.
-/

namespace Collatz.Width

open WordGrowth ResidueProduct Wrap

def Lap (b : Nat) (u : Word) : Prop :=
  ∃ x, orbit (step (b+1)) u.length x=x ∧ parities (b+1) u.length x=u

abbrev admits (b : Nat) (u : Word) := fits (mult u) (scale u) (C u) b

def allCuts (b : Nat) (u : Word) : Prop :=
  ∀ v z : Word, u=v++z → admits b (z++v)

variable {b x : Nat} {u v z : Word}

theorem of_lap (p : 0<u.length) (r : Lap b u) : admits b u := by
  obtain ⟨x,h,l⟩ := r
  have s : x<2^b := by
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    rw [← h,e,orbit_succ]
    exact Wrap.lower
  obtain ⟨q,v⟩ := affine (by omega : 0<b+1) u.length x
  rw [h,l] at v
  refine ⟨x,s,?_⟩
  unfold agrees mult scale
  rw [← v,Nat.add_mul_mod_self_left]

theorem cut (h : Lap b (v++z)) : Lap b (z++v) := by
  obtain ⟨x,e,r⟩ := h
  rw [List.length_append] at e r
  rw [parities_add] at r
  obtain ⟨a,g⟩ := List.append_inj r (letters _ _ _)
  refine ⟨orbit (step (b+1)) v.length x,?_,?_⟩
  · rw [List.length_append,Nat.add_comm z.length,orbit_comm,e]
  rw [List.length_append,parities_add,g,← orbit_add,e,a]

theorem next_cuts {a : Bool} (c : allCuts b (a::v)) : allCuts b (v++[a]) := by
  intro r s e
  rcases List.append_eq_append_iff.mp e with ⟨m,rfl,h⟩|⟨m,rfl,rfl⟩
  · cases m with
    | nil =>
      simp only [List.nil_append] at h
      rw [← h,List.append_nil]
      simpa using c [] _ rfl
    | cons d t =>
      simp at h
      rcases h with ⟨rfl,rfl,rfl⟩
      simpa using c [a] v rfl
  rw [List.append_assoc]
  exact c (a::r) m rfl

theorem follow (b : Nat) (v z : Word) (c : allCuts b (v++z)) (x : Nat)
    (r : root (v++z) (b+1) x) :
    parities (b+1) v.length x=v ∧
    root (z++v) (b+1) (orbit (step (b+1)) v.length x) := by
  induction v generalizing z x with
  | nil =>
    rw [List.nil_append] at r
    exact ⟨rfl,by simpa [orbit] using r⟩
  | cons a v ih =>
    rw [List.cons_append] at c r
    have t := machine_shift b r (c [a] (v++z) rfl)
    have g := next_cuts c
    rw [List.append_assoc] at g t
    have h := ih (z++[a]) g _ t
    rw [List.length_cons,parities,first r,h.1,orbit]
    exact ⟨rfl,by simpa using h.2⟩

theorem lap_iff (p : 0<u.length) : Lap b u ↔ allCuts b u := by
  constructor
  · rintro h v z rfl
    exact of_lap (by simp only [List.length_append] at *;omega) (cut h)
  intro c
  obtain ⟨x,l,r⟩ := c [] u rfl
  obtain ⟨e,h⟩ := follow b u [] (by simpa) x r
  rw [List.nil_append] at h
  rw [List.append_nil] at r
  have size : orbit (step (b+1)) u.length x<2^b := by
    obtain ⟨k,g⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    rw [g,orbit_succ]
    exact Wrap.lower
  refine ⟨x,unique p ?_ h ?_ r,e⟩ <;> rw [Nat.pow_succ] <;> omega

end Collatz.Width
