import CollatzAnalysis.Trials

/-!
# Choosing the initial residue in an odd modulus

Fix any positive odd G. Although the words determine binary
residues, we want actual starts x in a specified class modulo G.
For every possible shift i below G use the multiplier

    G⁻¹ (3⁻ᵐ + (3G+i) 2^L)   modulo 2^(L+P).

The shared residue −1 modulo 2^P turns a hit v of this new
multiplier into a hit Gv + (3G+i) 2^L for the original one.
The choices of i then control x+1 modulo G. We keep the
binary size of the quotient x/G.
-/

namespace CollatzAnalysis

open Finset Collatz Collatz.SharedPrefix Collatz.WordGrowth Collatz.Coordinated

theorem solve_residue {a n : ℕ} (cop : Nat.Coprime n a) (pos : 0<n) (b : ℕ) :
    ∃ i : ℕ, i<n ∧ a*i ≡ b [MOD n] := by
  let f := fun i => a*i%n
  have inj : Set.InjOn f (range n) := by
    intro x hx y hy eq
    exact (Nat.ModEq.cancel_left_of_coprime cop (show a*x ≡ a*y [MOD n] from eq)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have all : (range n).image f = range n := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ pos)
    · rw [card_image_of_injOn inj]
  have mem : b%n ∈ (range n).image f := by rw [all]; exact mem_range.mpr (Nat.mod_lt _ pos)
  obtain ⟨i,hi,h⟩ := mem_image.mp mem
  exact ⟨i,mem_range.mp hi,h⟩

/-- Adjust a binary residue to meet an additional congruence, allowing a
controlled translation before reducing. -/
def adjusted (L P G u i m : ℕ) :=
  (u * (slope (L+P) m + (3*G+i)*2^L)) % 2^(L+P)

theorem adjusted_spec {L P G u : ℕ} (inv : G*u ≡ 1 [MOD 2^(L+P)]) (i m : ℕ) :
    G * adjusted L P G u i m ≡ slope (L+P) m + (3*G+i)*2^L [MOD 2^(L+P)] := by
  unfold adjusted
  refine ((Nat.mod_modEq _ _).mul_left G).trans ?_
  rw [← mul_assoc]
  simpa using inv.mul_right (slope (L+P) m + (3*G+i)*2^L)

theorem adjusted_odd {L P G u : ℕ} (low : 1≤L) (high : 2≤P)
    (inv : G*u ≡ 1 [MOD 2^(L+P)]) (i m : ℕ) :
    adjusted L P G u i m % 2 = 1 ∧ adjusted L P G u i m < 2^(L+P) := by
  refine ⟨?_,Nat.mod_lt _ (by positivity)⟩
  have h := (adjusted_spec inv i m).of_dvd (show 2 ∣ 2^(L+P) from
    Nat.pow_dvd_pow 2 (show 1≤L+P by omega))
  have d : 2 ∣ (3*G+i)*2^L := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 low) _
  replace h := show G*adjusted L P G u i m%2=(slope (L+P) m+(3*G+i)*2^L)%2 from h
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd d,(slope_spec (by omega : 3≤L+P) m).2.1,
    Nat.mul_mod] at h
  by_cases c : adjusted L P G u i m % 2=0
  · simp [c] at h
  · omega

theorem adjusted_injective {L P G u C m n : ℕ} (h : 3 ≤ L+P)
    (inv : G*u ≡ 1 [MOD 2^(L+P)]) (i : ℕ)
    (a : C≤m) (b : m<C+2^(L+P-2)) (c : C≤n) (d : n<C+2^(L+P-2))
    (eq : adjusted L P G u i m = adjusted L P G u i n) : m=n := by
  have t := adjusted_spec inv i m
  rw [eq] at t
  have same := Nat.ModEq.add_right_cancel' _ (t.symm.trans (adjusted_spec inv i n))
  exact slope_distinct h a b c d (same.eq_of_lt_of_lt
    (slope_spec h m).1 (slope_spec h n).1)

theorem unshift {L P G u i m R v : ℕ} (inv : G*u ≡ 1 [MOD 2^(L+P)])
    (common : 2^P ∣ R+1)
    (eq : v = adjusted L P G u i m * R % 2^(L+P)) :
    G*v+(3*G+i)*2^L ≡ slope (L+P) m*R [MOD 2^(L+P)] := by
  let d := (3*G+i)*2^L
  have hit : G*v ≡ (slope (L+P) m+d)*R [MOD 2^(L+P)] := by
    rw [eq]
    refine ((Nat.mod_modEq _ _).mul_left G).trans ?_
    rw [← mul_assoc]
    exact (adjusted_spec inv i m).mul_right R
  have dv : 2^(L+P) ∣ d*(R+1) := by
    rw [pow_add]
    exact Nat.mul_dvd_mul (dvd_mul_left _ _) common
  refine (hit.add_right d).trans ?_
  rw [show (slope (L+P) m+d)*R+d = slope (L+P) m*R+d*(R+1) by ring]
  exact (Nat.left_modEq_add_iff.mpr dv).symm

/-- A smaller interval inside the chosen size range, leaving room for the residue adjustment. -/
def Inner (G K x : ℕ) : Prop := 5*G*2^K ≤ x ∧ x < 8*G*2^K

theorem inner_index {G K x : ℕ} (pos : 0<G) (h : Inner G K x) :
    bits (K+3) (x/G) := by
  obtain ⟨low,high⟩ := h
  rw [bits,show K+3-1=K+2 by omega,Nat.le_div_iff_mul_le pos,Nat.div_lt_iff_lt_mul pos,
    pow_add,pow_add 2 K 3]
  rw [show 2^K*2^2*G=4*G*2^K by ring,show 2^K*2^3*G=8*G*2^K by ring]
  exact ⟨(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right G (by decide : 4≤5))).trans low,high⟩

theorem inner_section {K x : ℕ} (h : Inner 27 K x) : bits (K+8) x := by
  obtain ⟨low,high⟩ := h
  rw [bits,show K+8-1=K+7 by omega,pow_add,pow_add 2 K 8]
  omega

private theorem region {G v i D : ℕ} (pos : 0<G) (idx : i<G)
    (lo : 2*D<v) (hi : v<4*D) :
    5*G*D < G*v+(3*G+i)*D ∧ G*v+(3*G+i)*D < 8*G*D := by
  have a := Nat.mul_lt_mul_of_pos_left lo pos
  have b := Nat.mul_lt_mul_of_pos_left hi pos
  have c := Nat.mul_le_mul_right D idx.le
  constructor
  · linarith only [a,Nat.zero_le (i*D)]
  · linarith only [b,c]

theorem original_hit {L P G u i m R : ℕ} (inv : G*u ≡ 1 [MOD 2^(L+P)])
    (idx : i<G) (room : 8*G ≤ 2^P) (common : 2^P ∣ R+1)
    (hit : window (2^(L+P)) (2^L) R (adjusted L P G u i m)) :
    let z := slope (L+P) m*R%2^(L+P)
    0<z ∧ 5*G*2^L < z ∧ z < 8*G*2^L ∧ z ≡ i*2^L [MOD G] := by
  let v := adjusted L P G u i m*R%2^(L+P)
  let z := slope (L+P) m*R%2^(L+P)
  have reg := region (by omega : 0<G) idx hit.1 hit.2
  have cap : 8*G*2^L ≤ 2^(L+P) := by
    rw [pow_add,mul_comm (2^L)]
    exact Nat.mul_le_mul_right _ room
  have eq : G*v+(3*G+i)*2^L=z :=
    ((unshift inv common (v:=v) rfl).trans (Nat.mod_modEq _ _).symm).eq_of_lt_of_lt
      (reg.2.trans_le cap) (Nat.mod_lt _ (by positivity))
  change 0<z ∧ 5*G*2^L < z ∧ z < 8*G*2^L ∧ z ≡ i*2^L [MOD G]
  rw [← eq]
  refine ⟨(Nat.zero_le _).trans_lt reg.1,reg.1,reg.2,?_⟩
  rw [show G*v+(3*G+i)*2^L=G*(v+3*2^L)+i*2^L by ring]
  exact Nat.ModEq.modulus_mul_add

theorem original_start {G z i L m r : ℕ} (lt : r<G)
    (low : 5*G*2^L<z) (high : z<8*G*2^L)
    (con : z ≡ i*2^L [MOD G]) (res : 2^(m+L)*i ≡ r+1 [MOD G]) :
    let x := 2^m*z-1
    Inner G (m+L) x ∧ x%G=r ∧ falls m x=0 := by
  let x := 2^m*z-1
  have e : x+1=2^m*z := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  have a := Nat.mul_lt_mul_of_pos_left low (Nat.two_pow_pos m)
  have b := Nat.mul_lt_mul_of_pos_left high (Nat.two_pow_pos m)
  rw [mul_left_comm,← pow_add] at a b
  refine ⟨⟨show _≤x by omega,show x<_ by omega⟩,?_,(no_falls _ _).mpr ⟨z,e⟩⟩
  have c : x+1 ≡ r+1 [MOD G] := by
    rw [e]
    apply (con.mul_left (2^m)).trans
    rw [mul_comm i,← mul_assoc,← pow_add]
    exact res
  have y : x%G=r%G := Nat.ModEq.add_right_cancel' _ c
  exact y.trans (Nat.mod_eq_of_lt lt)

end CollatzAnalysis
