import Collatz.StreamBand

/-!
# Recover the number of rises still needed

Suppose that both answers are possible. We need $B-h$ more rises.
Can we force a yes by choosing the next $d$ input bits?

With $d\ge B-h$ we can. Because each input bit gives us a choice
between a rise and a fall, we can choose a rise every time. With
fewer bits we cannot. After **any** such partial word there is a
completion using only falls. Thus the first depth at which some
partial word forces yes determines the number of rises already
taken. This argument compares two states without counting any
of their successful words.
-/

namespace Collatz.Bands

variable {r d h c B : Nat}

theorem all_rises (d h c : Nat) :
    ∃ u, ∀ v, oddCount d (3^h*(u+2^d*v)+c)=d := by
  have := Nat.two_pow_pos d
  obtain ⟨u,_,w,e⟩ := Pairs.solve h c (d:=d) (y:=2^d-1) (by omega)
  refine ⟨u,fun v => ?_⟩
  rw [Nat.mul_add,Nat.add_right_comm,e,Nat.mul_left_comm (3^h) (2^d),
    Nat.add_assoc,← Nat.mul_add,(walk_lift d _ _).2,Pairs.ones]

theorem append_falls (d r h c u : Nat) :
    ∃ v, oddCount (d+r) (3^h*(u+2^d*v)+c)=oddCount d (3^h*u+c) := by
  let z := 3^h*u+c
  obtain ⟨v,_,w,e⟩ := Pairs.solve (oddCount d z+h) (walk d z) (Nat.two_pow_pos r)
  refine ⟨v,?_⟩
  rw [Nat.mul_add,Nat.add_right_comm,Nat.mul_left_comm (3^h) (2^d),split,
    ← Nat.mul_assoc,← Nat.pow_add,e,(walk_lift r _ _).2,Pairs.zeros,Nat.add_zero]

theorem force_iff (le : d≤r) : CanForce r h c B d ↔ B≤h+d := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  constructor
  · rintro ⟨u,a⟩
    obtain ⟨v,e⟩ := append_falls d s h c u
    have t := a v
    rw [test,e] at t
    exact Nat.le_trans t (Nat.add_le_add_left (Pairs.count_bound _ _) _)
  · intro p
    obtain ⟨u,e⟩ := all_rises d h c
    refine ⟨u,fun v => ?_⟩
    rw [test,oddCount_add,e]
    omega

def live (r h B : Nat) := h<B ∧ B≤h+r

theorem live_iff : live r h B ↔ (∃ u, test r h c B u) ∧ (∃ v, ¬ test r h c B v) := by
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨u,e⟩ := (force_iff (c:=c) (Nat.le_refl _)).mpr j
    obtain ⟨v,f⟩ := append_falls 0 r h c 0
    simp only [Nat.zero_add,Nat.pow_zero,Nat.one_mul,oddCount] at f
    exact ⟨⟨_,e 0⟩,v,by rw [test,f]; omega⟩
  · rintro ⟨⟨u,e⟩,v,f⟩
    unfold test at *
    have := Pairs.count_bound r (3^h*u+c)
    unfold live
    omega

theorem recover {i x y : Nat} (a : live r h B) (b : live r i B)
    (same : test r h x B=test r i y B) : h=i := by
  have at_depth : ∀ d, d≤r → (B≤h+d ↔ B≤i+d) := by
    intro d le
    rw [← force_iff (c:=x) le,← force_iff (c:=y) le,CanForce,CanForce,same]
  unfold live at *
  have u := at_depth (B-h) (by omega)
  have v := at_depth (B-i) (by omega)
  omega

end Collatz.Bands
