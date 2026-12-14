import CollatzAnalysis.BinomialPeak

/-!
# A midpoint without a central limit theorem

Let $h$ be the number of heads in $4m$ independent tosses with
heads probability $3/4$. The mean is $3m$. Pair $3m-j$ with
$3m+1+j$. In every pair the left mass is at least the right
mass, by the ratios of adjacent coefficients.

The excess of the left side, weighted by $2j+1$, sums to
exactly one. This is the first moment about the half-integer
between the pairs. So distant pairs have little total excess,
and each of the remaining finitely many pairs is bounded by
the largest individual mass.
-/

namespace CollatzAnalysis.Visits

open Real Finset Filter Topology

noncomputable def leftMass (m j : ℕ) := mass (4*m) (3*m-j)

noncomputable def rightMass (m j : ℕ) := mass (4*m) (3*m+1+j)

theorem left_wins (m j : ℕ) (h : j≤3*m) : rightMass m j ≤ leftMass m j := by
  induction j with
  | zero => exact four_mode m _
  | succ j ih =>
    have a := ih (by omega)
    rw [rightMass,leftMass] at a ⊢
    by_cases b : m≤j+1
    · have u : 4*m < 3*m+1+(j+1) := by omega
      simpa only [mass,Nat.choose_eq_zero_of_lt u,Nat.cast_zero,zero_mul,zero_div] using
        mass_nonneg (4*m) (3*m-(j+1))
    have r := adjacent (4*m) (3*m+1+j)
    have l := adjacent (4*m) (3*m-(j+1))
    rw [show 3*m-(j+1)+1=3*m-j by omega] at l
    push_cast [Nat.cast_sub (by omega : j+1 ≤ 3*m),Nat.cast_sub (by omega : j ≤ 3*m)] at l r
    rw [show 3*(m:ℝ)-(j+1)+1=3*(m:ℝ)-j by ring] at l
    have e : (j:ℝ)+1 < m := by exact_mod_cast lt_of_not_ge b
    have u : 0 < (3*(m:ℝ)+1+j+1)* (3*(4*(m:ℝ)-(3*m-(j+1)))) := by
      apply mul_pos (by positivity);linarith
    have v : 0 ≤ 3*(4*(m:ℝ)-(3*m+1+j)) * (3*(4*m-(3*m-(j+1)))) :=
      mul_nonneg (by linarith) (by linarith)
    have c : 3*(4*(m:ℝ)-(3*m+1+j)) * (3*(4*m-(3*m-(j+1)))) ≤
        (3*m-j)*(3*m+1+j+1) := by
      nlinarith [sq_nonneg ((j:ℝ)+1)]
    apply le_of_mul_le_mul_right _ u
    calc
      _ = mass (4*m) (3*m+1+j) * (3*(4*(m:ℝ)-(3*m+1+j)) * (3*(4*m-(3*m-(j+1))))) := by
        rw [← Nat.add_assoc _ j 1,← mul_assoc,r,mul_assoc]
      _ ≤ mass (4*m) (3*m-j) * ((3*(m:ℝ)-j)*(3*m+1+j+1)) :=
        mul_le_mul a c v (mass_nonneg ..)
      _ = _ := by rw [← mul_assoc,l]; ring

theorem mass_mean (n : ℕ) : ∑ h ∈ range (n+1), mass n h * h = (3:ℝ)/4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mass_split n (fun h => (h:ℝ)),ih]
    simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,sum_add_distrib,ih,mass_sum]
    ring

theorem pairs (m : ℕ) (f : ℕ → ℝ) :
    (∑ h ∈ range (4*m+1), mass (4*m) h * f h) =
    ∑ j ∈ range (3*m+1),
      (leftMass m j*f (3*m-j)+rightMass m j*f (3*m+1+j)) := by
  let g := fun h => mass (4*m) h * f h
  have a : ∑ h ∈ range (4*m+1), g h = ∑ h ∈ range (3*m+1+(3*m+1)), g h := by
    apply sum_subset (range_mono (by omega))
    intro i _ h
    have c : 4*m < i := by rw [mem_range] at h; omega
    simp [g,mass,Nat.choose_eq_zero_of_lt c]
  change ∑ h ∈ range (4*m+1), g h = _
  rw [a,sum_range_add,sum_add_distrib,← sum_range_reflect g (3*m+1)]
  simp only [g,leftMass,rightMass,Nat.add_sub_cancel]

theorem pair_sum (m : ℕ) :
    ∑ j ∈ range (3*m+1), leftMass m j + ∑ j ∈ range (3*m+1), rightMass m j = 1 := by
  have k := pairs m (fun _ => 1)
  simp only [mul_one,mass_sum,sum_add_distrib] at k
  exact k.symm

theorem pair_moment (m : ℕ) :
    ∑ j ∈ range (3*m+1), (2*(j:ℝ)+1)*(leftMass m j-rightMass m j) = 1 := by
  let f := fun h : ℕ => (2*(3*(m:ℝ))+1)-2*h
  calc
    _ = ∑ h ∈ range (4*m+1), mass (4*m) h * f h := by
      rw [pairs]
      apply sum_congr rfl
      intro j hj
      have le := Nat.le_of_lt_succ (mem_range.mp hj)
      dsimp [f]
      push_cast [Nat.cast_sub le]
      ring
    _ = _ := by
      have e (h : ℕ) : mass (4*m) h * f h =
          mass (4*m) h*(2*(3*(m:ℝ))+1) - 2*(mass (4*m) h * h) := by
        unfold f; ring
      simp only [e,sum_sub_distrib,← mul_sum,← sum_mul,mass_sum,mass_mean]
      push_cast
      ring

noncomputable def difference (m : ℕ) :=
  ∑ j ∈ range (3*m+1), (leftMass m j - rightMass m j)

theorem difference_nonneg (m : ℕ) : 0 ≤ difference m :=
  sum_nonneg (fun j hj => sub_nonneg.mpr (left_wins m j (Nat.le_of_lt_succ (mem_range.mp hj))))

theorem difference_bound (m J : ℕ) (p : 0<J) :
    difference m ≤ J * (2/√((↑(4*m:ℕ):ℝ)+1)) + 1/J := by
  let b := 2/√((↑(4*m:ℕ):ℝ)+1)
  have small : (∑ j ∈ range (3*m+1), if j<J then b else 0) ≤ J*b := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold b; positivity)
    have sub : (range (3*m+1)).filter (fun j => j<J) ⊆ range J :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact_mod_cast (card_le_card sub).trans_eq (card_range _)
  have z : (0:ℝ)<J := by exact_mod_cast p
  calc
    _ ≤ ∑ j ∈ range (3*m+1), ((if j<J then b else 0) +
        (2*(j:ℝ)+1)*(leftMass m j-rightMass m j)/J) := by
      apply sum_le_sum
      intro j h
      have u := left_wins m j (Nat.le_of_lt_succ (mem_range.mp h))
      have v := sub_nonneg.mpr u
      split
      · have e : leftMass m j ≤ b := mass_bound ..
        have g : 0 ≤ rightMass m j := mass_nonneg ..
        exact le_add_of_le_of_nonneg (by linarith) (by positivity)
      · rename_i a
        rw [zero_add,le_div_iff₀ z,mul_comm]
        have t : (J:ℝ) ≤ j := by exact_mod_cast le_of_not_gt a
        exact mul_le_mul_of_nonneg_right (by linarith) v
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_div, pair_moment]
      exact add_le_add small le_rfl

theorem four_top : Tendsto (fun m : ℕ => 4*m) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun m => by dsimp; omega) tendsto_id

theorem peak_zero :
    Tendsto (fun m : ℕ => 2/√((↑(4*m:ℕ):ℝ)+1)) atTop (𝓝 0) :=
  (tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp four_top).atTop_add
    tendsto_const_nhds)).const_div_atTop 2

theorem difference_zero : Tendsto difference atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun x a => Eventually.of_forall (fun m => a.trans_le (difference_nonneg m))
  intro x a
  obtain ⟨J,b⟩ := exists_nat_gt (1/x)
  have z : (0:ℝ)<J := lt_trans (by positivity) b
  have v : 1/(J:ℝ)<x := (div_lt_iff₀ z).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ a).mp b)
  have l := (peak_zero.const_mul (J:ℝ)).add_const (1/(J:ℝ))
  rw [mul_zero,zero_add] at l
  filter_upwards [l.eventually (gt_mem_nhds v)] with m h
  exact (difference_bound m J (by exact_mod_cast z)).trans_lt h

theorem four_identity (m : ℕ) :
    bin (4*m) (speed*(4*m:ℕ)) =
      (1-difference m)/2+mass (4*m) (3*m) := by
  have a (h : ℕ) : speed*(4*m:ℕ) ≤ h*log 3 - (4*m:ℕ)*log 2 ↔ 3*m≤h := by
    have p := log_pos (by norm_num : (1:ℝ)<3)
    rw [speed_formula]
    push_cast
    rw [show (3/4*log 3-log 2)*(4*(m:ℝ))=3*m*log 3-4*m*log 2 by ring,
      sub_le_sub_iff_right,mul_le_mul_iff_left₀ p]
    norm_cast
  let f := fun h : ℕ => if 3*m≤h then (1:ℝ) else 0
  rw [bin_sum]
  simp_rw [a]
  have e : (∑ h ∈ range (4*m+1), if 3*m≤h then mass (4*m) h else 0) =
      ∑ h ∈ range (4*m+1), mass (4*m) h * f h := by simp [f]
  rw [e,pairs]
  have b (j : ℕ) : rightMass m j * f (3*m+1+j) = rightMass m j := by
    unfold f; rw [ite_eq_left (by omega),mul_one]
  have c : ∑ j ∈ range (3*m+1), leftMass m j * f (3*m-j) = mass (4*m) (3*m) := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [f,leftMass]
    intro j hj ne
    have := mem_range.mp hj
    simp [f,show ¬3*m≤3*m-j by omega]
  rw [sum_add_distrib,c, difference,sum_sub_distrib]
  simp_rw [b]
  linarith [pair_sum m]

theorem four_limit : Tendsto (fun m : ℕ => bin (4*m) (speed*(4*m:ℕ))) atTop (𝓝 (1/2)) := by
  have z : Tendsto (fun m => mass (4*m) (3*m)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => mass_nonneg ..) (fun _ => mass_bound ..) peak_zero
  have l := ((difference_zero.const_sub 1).div_const 2).add z
  rw [sub_zero,add_zero] at l
  exact l.congr (fun m => (four_identity m).symm)

end CollatzAnalysis.Visits
