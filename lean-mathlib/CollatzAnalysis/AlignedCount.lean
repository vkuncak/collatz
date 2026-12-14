import CollatzAnalysis.LossByTime

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier

/-!
# Counting a late loss by the aligned pair

Fix the saved time $d=n-s$. There are $2^d$ discarded
prefixes and at most $(n+1)^2(2n3^d+1)$ triples. The
geometric mean of the two aligned word probabilities
pays for the original word at each such address.
-/

theorem cover_sum {α β : Type} (S : Finset α) (T : Finset β)
    (read : β → α) (f : α → ℝ) (fee : β → ℝ) (pos : ∀ b, 0≤fee b)
    (cover : ∀ a ∈ S, ∃ b ∈ T, read b=a ∧ f a≤fee b) :
    (∑ a ∈ S, f a) ≤ ∑ b ∈ T, fee b := by
  let j := fun a b => if read b=a then fee b else 0
  have nn (a b) : 0≤j a b := by unfold j;split;exact pos _;exact le_rfl
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, j a b := by
      apply sum_le_sum
      intro a h
      obtain ⟨b,hb,e,p⟩ := cover a h
      exact le_trans (by simpa [j,e] using p : f a≤j a b)
        (single_le_sum (f:=j a) (fun i _ => nn a i) hb)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro b _
      simp only [j,sum_ite_eq]
      split
      · exact le_rfl
      exact pos _

theorem wt_cancel {z : ℝ} (hz : 1≤z) {w v : Word} {d : ℕ}
    (l : w.length=v.length+d) (h : ones w≤ones v+d) : wt z w≤wt z v := by
  have u : 0<z := by linarith
  have c := (pow_le_pow_right₀ hz h).trans
    (by rw [pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le
          (by linarith : z≤1+z) d) (by positivity) :
          z^(ones v+d)≤z^ones v*(1+z)^d)
  rw [wt,wt,l,pow_add]
  exact (div_le_div_of_nonneg_right c (by positivity : 0≤(1+z)^v.length*(1+z)^d)).trans_eq
    (by rw [mul_div_mul_right _ _ (by positivity)])

theorem bridge_pays {z : ℝ} (hz : 1≤z) {p u v : Word} {y : ℕ}
    (l : u.length=v.length) (b : Outruns v (p++u) y) :
    wt z (p++u)≤bridge z u v := by
  have f : ones p ≤ p.length := List.count_le_length
  have e : (p++u).length=u.length+p.length := by rw [List.length_append,add_comm]
  have a := wt_cancel hz e (by rw [ones_append];omega)
  have g := b.score
  rw [e,l,pow_add] at g
  have w : 3^ones (p++u)≤3^ones v*2^p.length := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos v.length)
    exact g.trans_eq (by rw [Nat.mul_comm (2^v.length) (2^p.length),Nat.mul_assoc])
  have t := w.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by decide : 2≤3) p.length))
  rw [← pow_add] at t
  have m := wt_cancel hz (v:=v) (e.trans (by rw [l]))
    ((Nat.pow_le_pow_iff_right (by decide : 1<3)).mp t)
  have hp : 0<z := by linarith
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul a m (wt_nonneg hp _) (wt_nonneg hp _)

abbrev Address := Word × ℕ × ℕ × ℤ

def addresses (n s : ℕ) :=
  let B : ℤ := (n:ℤ)*3^(n-s)
  words (n-s) ×ˢ (range (n+1) ×ˢ (range (n+1) ×ˢ Icc (-B) B))

def triple : Address → PairData
  | (_,a,b,c) => ⟨a,b,3^min a b*c⟩

theorem words_card (n : ℕ) : (words n).card=2^n := by
  have t := Powers.all_words 1 n
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,one_add_one_eq_two] at t
  exact_mod_cast t

theorem count_addresses (n s : ℕ) :
    (addresses n s).card≤2*(n+1)^3*6^(n-s) := by
  simp only [addresses,card_product,words_card,card_range,Int.card_Icc]
  have a : ((n:ℤ)*3^(n-s)+1- -((n:ℤ)*3^(n-s))).toNat ≤ 2*(n+1)*3^(n-s) := by
    apply Int.toNat_le.mpr
    push_cast
    nlinarith [show (1:ℤ)≤3^(n-s) by exact one_le_pow₀ (by norm_num)]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)))
  rw [show (6:ℕ)=2*3 by norm_num,mul_pow]
  exact le_of_eq (by ring)

abbrev Entry := Σ _ : Address, Word × Word

def entries (n s : ℕ) : Finset Entry :=
  (addresses n s).sigma fun i => pairs s (triple i)

def original (t : Entry) := t.1.1 ++ t.2.1
def charge (z : ℝ) (t : Entry) := bridge z t.2.1 t.2.2

theorem have_address {s n : ℕ} {z : ℝ} (hz : 1≤z) (w : Word)
    (h : w ∈ pool (defeated s) n) :
    ∃ t ∈ entries n s, original t=w ∧ wt z w≤charge z t := by
  obtain ⟨l,f,b,v,k,g⟩ := mem_pool.mp h
  let p := w.take (n-s)
  let u := w.drop (n-s)
  have eq : p++u=w := List.take_append_drop ..
  have l1 : p.length=n-s := by simp [p,l]
  have m := g.1
  have l2 : u.length=v.length := by unfold u;rw [List.length_drop];omega
  have t : Outruns v (p++u) (residue w) := by rwa [eq]
  have a := align (by rwa [eq]) t l2
  obtain ⟨c,r,o⟩ := t.codes a (by rwa [eq])
  refine ⟨⟨(p,ones u,ones v,c),u,v⟩,?_,eq,?_⟩
  · have l3 : ones u ≤ u.length := List.count_le_length
    have l4 : ones v ≤ v.length := List.count_le_length
    rw [eq,l,l1] at r
    have q : |c|≤(n:ℤ)*3^(n-s) := by simpa using Int.ofNat_le.mpr r
    simp only [entries,addresses,mem_sigma,mem_product,mem_range,mem_words,
      mem_Icc,pairs,mem_filter]
    exact ⟨⟨l1,by omega,by omega,abs_le.mp q⟩,⟨l2.trans k,k⟩,a,
      by simp [label,triple,o]⟩
  exact (congrArg (wt z) eq.symm).trans_le (bridge_pays hz l2 t)

theorem small_saving {z ρ : ℝ} (hz : 1≤z) (hρ : 0<ρ)
    (bound : ∀ s a, joint z s a≤2*ρ^s) (n s : ℕ) :
    mass z (defeated s) n ≤ 4*(n+1:ℝ)^3*(6:ℝ)^(n-s)*ρ^s := by
  have c := cover_sum (pool (defeated s) n) (entries n s) original (wt z) (charge z)
    (fun _ => sqrt_nonneg _) (have_address hz)
  refine c.trans ?_
  rw [entries,sum_sigma]
  calc
    _ ≤ ∑ _i ∈ addresses n s, 2*ρ^s := sum_le_sum fun i _ => bound s (triple i)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h := Nat.cast_le (α:=ℝ) |>.mpr (count_addresses n s)
      push_cast at h
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0≤2*ρ^s)).trans_eq (by ring)

end

end CollatzAnalysis.Survival
