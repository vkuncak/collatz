import CollatzAnalysis.LastStepBound

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# A uniform multiplicity bound over all rise counts

Every correction lies between 3^h-2^h and
2^d (3^h-2^h). At fixed rise and fall counts,
any two corrections that give the same height agree
modulo 3^h. Count the available quotients.
-/

theorem correction_window {d : ℕ} {u : List ℕ} (p : legal d u) :
    3^u.length ≤ Fibers.value u + 2^u.length ∧
    Fibers.value u + 2^d*2^u.length ≤ 2^d*3^u.length := by
  induction u with
  | nil => simp [Fibers.value]
  | cons a u ih =>
    rw [legal] at p
    obtain ⟨l,r⟩ := ih (legal_weaken p.2 p.1)
    have lo : 2^u.length ≤ 2^(u.length+a) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hi : 2^(u.length+a) ≤ 2^d*2^u.length := by
      rw [add_comm,pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p.1)
    rw [Fibers.value,List.length_cons,pow_succ,pow_succ]
    constructor <;> linarith

theorem digits_inj {d h : ℕ} {u v : List ℕ} (p : u ∈ lists d h) (q : v ∈ lists d h)
    (e : Fibers.value u=Fibers.value v) : u=v := by
  obtain ⟨l,x⟩ := mem_lists.mp p
  obtain ⟨m,y⟩ := mem_lists.mp q
  have g := C_inj ((row_length p).trans (row_length q).symm)
    ((assembled x).1.trans ((l.trans m.symm).trans (assembled y).1.symm))
    ((digits_value x).trans (e.trans (digits_value y).symm))
  rw [← levels_assemble x,← levels_assemble y,g]

theorem mult_window {d h y i j k : ℕ}
    (lo : ∀ u ∈ lists d h, 3^h*i ≤ Fibers.value u+k)
    (hi : ∀ u ∈ lists d h, Fibers.value u+k < 3^h*j) :
    mult d h y ≤ j-i := by
  rw [mult,← Nat.card_Ico]
  apply card_le_card_of_injOn (fun u => (Fibers.value u+k)/3^h)
  · intro u p
    have e := (mem_filter.mp p).1
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr
      (by rw [mul_comm]; exact lo u e),(Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [mul_comm]; exact hi u e)⟩
  · intro u p v q e
    obtain ⟨a,r⟩ := mem_filter.mp p
    obtain ⟨b,s⟩ := mem_filter.mp q
    obtain ⟨l,x⟩ := mem_lists.mp a
    obtain ⟨m,z⟩ := mem_lists.mp b
    have g := (output_eq x z (l.trans m.symm)).mp (r.trans s.symm)
    rw [l] at g
    have eq : (Fibers.value u+k)%3^h=(Fibers.value v+k)%3^h := by
      rw [Nat.add_mod,g,← Nat.add_mod]
    have f := Nat.mod_add_div (Fibers.value u+k) (3^h)
    rw [eq,show (Fibers.value u+k)/3^h=(Fibers.value v+k)/3^h from e,
      Nat.mod_add_div] at f
    exact digits_inj a b (by omega)

theorem uniform_mult (d h y : ℕ) : mult d h y ≤ 2^d := by
  apply le_trans (mult_window (k:=0) (i:=0) (j:=2^d) _ _) (by simp)
  · simp
  · intro u p
    obtain ⟨l,x⟩ := mem_lists.mp p
    have a := (correction_window x).2
    rw [l] at a
    rw [mul_comm]
    have : 0 < 2^d*2^h := by positivity
    omega

theorem positive_mult_bound {d : ℕ} (p : 0<d) (h y : ℕ) : mult d h y ≤ 2^d-1 := by
  apply mult_window (k:=2^h)
  · intro u r
    obtain ⟨l,x⟩ := mem_lists.mp r
    simpa [l] using (correction_window x).1
  · intro u r
    obtain ⟨l,x⟩ := mem_lists.mp r
    have a := (correction_window x).2
    rw [l] at a
    rw [mul_comm]
    have : 2^h<2^d*2^h := lt_mul_of_one_lt_left (by positivity) (one_lt_pow₀ (by decide) p.ne')
    omega

end

end CollatzAnalysis.Collisions
