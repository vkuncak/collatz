import CollatzAnalysis.NeighborMass

namespace CollatzAnalysis.Pairs

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.Modification

/-!
# A bounded number of unresolved pairs with a quiet tail

Fix the earlier time k. Record the original residue modulo 2^k
and the two quotients at time k in units of 2^(n−k). On pairs
that have yet to meet in balance at k and agree in parity from
then through n−1, this code is injective for n sufficiently
large. The number of codes is independent of n.
-/

def radius (d k : ℕ) := 3^k*(2^k+d+1)

def code (d k n x : ℕ) :=
  (x%2^k,walk k x/2^(n-k),walk k (x+d)/2^(n-k))

def codes (d k : ℕ) :=
  range (2^k) ×ˢ range (radius d k) ×ˢ range (radius d k)

def unresolved (d k n : ℕ) := (range (2^n)).filter
    fun x => Quiet d k n x ∧ ¬Met d k x

theorem crude (k x : ℕ) : walk k x ≤ 3^k*x := by
  induction k with
  | zero => simp [walk,orbit]
  | succ k ih =>
    rw [walk,orbit_succ,pow_succ',mul_assoc]
    have v (a : ℕ) : T a ≤ 3*a := by unfold T; split <;> omega
    exact (v _).trans (Nat.mul_le_mul_left _ ih)

theorem small_digit {x d k : ℕ} (h : x<2^k) : walk k (x+d)<radius d k := by
  exact (crude ..).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))

theorem small_quotient {x k n : ℕ} (d : ℕ) (h : x<2^n) (e : k≤n) :
    walk k (x+d)/2^(n-k) < radius d k := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have l : 0<2^(n-k) := by positivity
  rw [radius,mul_assoc]
  have v : d ≤ (d+1)*2^(n-k) := by nlinarith
  apply (crude ..).trans_lt
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  rw [add_assoc,add_mul,← pow_add,Nat.add_sub_of_le e]
  omega

theorem code_mem {x d k n : ℕ} (e : k≤n) (h : x ∈ unresolved d k n) :
    code d k n x ∈ codes d k := by
  have l := mem_range.mp (mem_filter.mp h).1
  have u : walk k x/2^(n-k) < radius d k := by
    have v := small_quotient 0 l e
    rw [add_zero] at v
    exact v.trans_le (by unfold radius; gcongr; omega)
  exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    mem_product.mpr ⟨mem_range.mpr u,mem_range.mpr (small_quotient d l e)⟩⟩

theorem quotient_eq {a b x y M : ℕ} (e : a%M=b%M) (g : x%M=y%M)
    (p : a/M=x/M) (q : b/M=y/M) : a+y=b+x := by
  have u := Nat.mod_add_div a M
  have v := Nat.mod_add_div b M
  rw [e,p] at u
  rw [q] at v
  have r := Nat.mod_add_div x M
  rw [g] at r
  have := Nat.mod_add_div y M
  omega

theorem code_inj {d k n : ℕ} (m : radius d k ≤ 2^(n-k)) :
    Set.InjOn (code d k n) (unresolved d k n) := by
  intro x hx y hy c
  obtain ⟨q,b⟩ := (mem_filter.mp hx).2
  have v := (mem_filter.mp hy).2.1
  simp only [code,Prod.mk.injEq] at c
  obtain ⟨e,h,l⟩ := c
  have p := quotient_eq q.congruent v.congruent h l
  let r := x%2^k
  have z : r < 2^k := Nat.mod_lt _ (by positivity)
  have ne : 3^oddCount k r ≠ (3:ℕ)^oddCount k (r+d) := by
    intro a
    apply b
    have f := (Nat.pow_right_inj (by decide : 1 < 3)).mp a
    have i := small_digit (d:=0) z
    rw [add_zero] at i
    have j : radius 0 k ≤ radius d k := by unfold radius; gcongr; omega
    apply q.equal_counts (i.trans_le (j.trans m)) ((small_digit z).trans_le m)
    have t := (walk_lift k (r+d) (x/2^k)).2
    unfold r at t
    rw [add_right_comm _ d,Nat.mod_add_div] at t
    exact (binary_odd_mod x k).symm.trans (f.trans t.symm)
  have w (u : ℕ) (a : u%2^k=r) : walk k u=walk k r+3^oddCount k r*(u/2^k) ∧
      walk k (u+d)=walk k (r+d)+3^oddCount k (r+d)*(u/2^k) := by
    have i := (walk_lift k r (u/2^k)).1
    have j := (walk_lift k (r+d) (u/2^k)).1
    have f : r+2^k*(u/2^k)=u := by rw [← a,Nat.mod_add_div]
    rw [f] at i
    rw [add_right_comm _ d,f] at j
    exact ⟨i,j⟩
  rw [(w x rfl).1,(w y e.symm).2,(w x rfl).2,(w y e.symm).1] at p
  have t : (x/2^k:ℕ)=(y/2^k:ℕ) := by
    by_contra a
    rcases lt_or_gt_of_ne ne with u|u <;> rcases lt_or_gt_of_ne a with z|z <;> nlinarith
  have g := Nat.mod_add_div x (2^k)
  rw [e,t,Nat.mod_add_div] at g
  exact g.symm

theorem unresolved_card {d k n : ℕ} (e : k≤n) (h : radius d k ≤ 2^(n-k)) :
    (unresolved d k n).card ≤ (codes d k).card :=
  card_le_card_of_injOn (code d k n) (fun _ u => code_mem e u) (code_inj h)

theorem power_bound (n x : ℕ) : scale n x ≤ 3^n := by
  apply Nat.pow_le_pow_right (by decide)
  induction n with
  | zero => simp [oddCount]
  | succ n ih => rw [(binary_lifts n x).1]; omega

theorem single_pair_bound (d n x : ℕ) : pairMass d n x ≤ (9/10:ℝ)^n := by
  rw [pairMass,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have v : product d n x ≤ 9^n := by
    exact (Nat.mul_le_mul (power_bound n x) (power_bound n (x+d))).trans_eq (by
      rw [← mul_pow]; norm_num)
  exact_mod_cast v

def residueMass (d k n : ℕ) := ∑ x ∈ unresolved d k n, pairMass d n x

theorem residue_small (d k : ℕ) :
    Tendsto (residueMass d k) atTop (𝓝 0) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤9/10) (by norm_num)).const_mul ((codes d k).card:ℝ)
  rw [mul_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · exact Eventually.of_forall fun n => sum_nonneg fun _ _ => (pair_pos ..).le
  filter_upwards [eventually_ge_atTop (k+radius d k)] with n h
  have m : radius d k ≤ 2^(n-k) :=
    le_trans (by omega : radius d k ≤ n-k) (Nat.lt_two_pow_self).le
  apply (sum_le_card_nsmul _ _ _ (fun x _ => single_pair_bound d n x)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast unresolved_card (by omega : k≤n) m) (by positivity)

end

end CollatzAnalysis.Pairs
