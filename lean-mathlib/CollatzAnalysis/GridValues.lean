import CollatzAnalysis.GridScale
import CollatzAnalysis.GridCase

/-!
# From occurrences to different values

When the counts are $dp,dq$ with $p/q$ reduced, a value is
seen at most once in any $p$ consecutive steps. This follows by
counting odd inputs over a common multiple of two periods.
It gives a direct way to change the frequency estimate into
a lower bound on the size of a finite set.
-/

namespace CollatzAnalysis.Grid

open Finset Real Collatz LiftCut Gelfond

def times (H n x : ℕ) :=
  (range n).filter fun i => walk i x%2=1 ∧ walk i x<H

def values (H n x : ℕ) := (times H n x).image (fun i => walk i x)

theorem card_times (H n x : ℕ) : #(times H n x)=smallOdd H n x := by
  induction n with
  | zero => simp [times,smallOdd,SlotCount.count,SlotCount.total]
  | succ n ih =>
    unfold times at ih ⊢
    rw [range_add_one,filter_insert]
    change _ = smallOdd H n x + if walk n x%2=1 ∧ walk n x<H then 1 else 0
    split
    · rw [card_insert_of_notMem (by simp),ih]
    · simpa using ih

theorem spaced {p q d x i j : ℕ} (lap : walk (p*d) x=x) (o : oddCount (p*d) x=q*d)
    (cop : p.Coprime q) (hd : 0<d) (lt : i<j) (eq : walk i x=walk j x) :
    p≤j-i := by
  let r := j-i
  obtain ⟨a,w,_⟩ := Anchor.rotate lap i
  have b : walk r (walk i x)=walk i x := by
    rw [← show walk (i+r) x=walk r (walk i x) from orbit_add T _ _ _,
      show i+r=j by unfold r; omega]
    exact eq.symm
  have v := copies a r
  rw [w,o,Nat.mul_comm r,copies b] at v
  have dvd : p∣r := by
    apply cop.dvd_of_dvd_mul_right
    refine ⟨oddCount r (walk i x),?_⟩
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      r*q*d = r*(q*d) := Nat.mul_assoc ..
      _ = p*d*oddCount r (walk i x) := v.symm
      _ = _ := by ring
  exact Nat.le_of_dvd (by unfold r; omega : 0<r) dvd

theorem weighted_values {p q d x : ℕ} (lap : walk (p*d) x=x) (o : oddCount (p*d) x=q*d)
    (cop : p.Coprime q) (hp : 0<p) (hd : 0<d) (H : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ times H (p*d) x, g (walk i x)) ≤ d * ∑ y ∈ values H (p*d) x, g y := by
  let U := times H (p*d) x
  let V := values H (p*d) x
  let f (i : ℕ) := (i/p,walk i x)
  have same {i j : ℕ} (lt : i<j) (eq : i/p=j/p) (hit : walk i x=walk j x) : False := by
    have a := spaced lap o cop hd lt hit
    have u := Nat.mod_add_div i p
    have e := Nat.mod_add_div j p
    rw [eq] at u
    have v := Nat.mod_lt j hp
    omega
  have inj : Set.InjOn f ↑U := by
    intro i _ j _ h
    obtain ⟨eq,hit⟩ := Prod.mk.inj h
    rcases lt_trichotomy i j with lt|e|gt
    · exact (same lt eq hit).elim
    · exact e
    · exact (same gt eq.symm hit.symm).elim
  have sub : U.image f ⊆ range d ×ˢ V := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_image.mpr ⟨i,hi,rfl⟩⟩
    change i/p<d
    rw [Nat.div_lt_iff_lt_mul hp,mul_comm]
    exact mem_range.mp (mem_filter.mp hi).1
  calc
    (∑ i ∈ U, g (walk i x)) = ∑ z ∈ U.image f, g z.2 := (sum_image (f:=fun z => g z.2) inj).symm
    _ ≤ ∑ z ∈ range d ×ˢ V, g z.2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [sum_product]; simp [V]

theorem card_values {p q d x : ℕ} (lap : walk (p*d) x=x) (o : oddCount (p*d) x=q*d)
    (cop : p.Coprime q) (hp : 0<p) (hd : 0<d) (H : ℕ) :
    smallOdd H (p*d) x ≤ d * #(values H (p*d) x) := by
  simpa [card_times] using weighted_values lap o cop hp hd H (fun _ => 1)

/-- Integer comparison for the number of different odd inputs
below a threshold. The lower bound on $\log 2$ is rounded
down. An exact computation over the rationals checks the final
margin. -/
theorem different {p q d x H k D B : ℕ}
    (lap : walk (p*d) x=x) (o : oddCount (p*d) x=q*d)
    (cop : p.Coprime q) (hp : 0<p) (hq : 0<q) (hd : 0<d)
    (pd : 0<D) (gap : 1/(D:ℝ)<Lam p q)
    (floor : ∀ i, H≤2^k*walk i x)
    (compare : (B:ℚ)*(2^k-1) < 3*H/(D+d)-q/(2*(6931471803/10000000000:ℚ))-1/2) :
    B+1 ≤ #(values H (p*d) x) := by
  have a := distribution lap o cop hq hd (by positivity) gap floor
  have cap : (smallOdd H (p*d) x:ℝ) ≤ d*(#(values H (p*d) x):ℝ) := by
    exact_mod_cast card_values lap o cop hp hd H
  have c : (((B:ℚ)*(2^k-1):ℚ):ℝ) <
      ((3*H/(D+d)-q/(2*(6931471803/10000000000:ℚ))-1/2:ℚ):ℝ) := by
    exact_mod_cast compare
  push_cast at c
  have l : (6931471803:ℝ)/10000000000<log 2 := by linarith only [log_two_gt_d9]
  have bound : (B:ℝ)*(2^k-1)<3*H/(D+d)-q/(2*log 2)-1/2 := by
    refine lt_of_lt_of_le c ?_
    gcongr
  have nn : (0:ℝ)≤2^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  by_contra! bad
  have b : (#(values H (p*d) x):ℝ) ≤ B := by exact_mod_cast (Nat.le_of_lt_succ bad)
  have le := cap.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
  linarith only [a,mul_le_mul_of_nonneg_left le nn,
    mul_lt_mul_of_pos_left bound (show (0:ℝ)<d by positivity)]

end CollatzAnalysis.Grid
