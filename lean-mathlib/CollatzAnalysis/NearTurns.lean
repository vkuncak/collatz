import CollatzAnalysis.Cost
import Collatz.FreeTest

/-!
# Small forward movements of two phases

We will average $3^{-\{x-i\alpha\}}$ uniformly in $x$ for
$\alpha=\log_3 2$. Instead of invoking equidistribution, choose
two shifts whose fractional parts are very close. It is enough
to order the two phases, with no condition on the order of
the two integer shifts.
-/

namespace CollatzAnalysis.Survival

open Real Finset Filter Topology
open Collatz.Multiplier

noncomputable def turn (x : ℝ) (i : ℕ) := Int.fract (x-i*alpha)

theorem log3_pos : 0 < log 3 := log_pos (by norm_num)

theorem alpha_times : alpha * log 3 = log 2 := by
  rw [alpha, logb, div_mul_cancel₀ _ log3_pos.ne']

theorem two_exp (i : ℕ) : exp (i * alpha * log 3) = 2^i := by
  rw [mul_assoc,alpha_times,exp_natCast_mul,exp_log (by norm_num)]

theorem not_period {i j : ℕ} (l : i<j) (e : turn 0 i = turn 0 j) : False := by
  obtain ⟨z,g⟩ := Int.fract_eq_fract.mp e
  have h : 0 ≤ z := by
    have : (0:ℝ)≤z := by nlinarith [alpha_pos,show (i:ℝ)<j by exact_mod_cast l]
    exact_mod_cast this
  lift z to ℕ using h
  push_cast at g
  have f : (3:ℝ)^z*2^i=3^0*2^j := by
    have b : (3:ℝ)^z = exp (z*log 3) := by rw [exp_natCast_mul, exp_log (by norm_num)]
    rw [b,← two_exp,← two_exp, pow_zero,one_mul,← exp_add,← g]
    congr 1
    ring
  have a := tie_counts l.le (show 3^z*2^i=3^0*2^j by exact_mod_cast f)
  exact l.ne a.1

theorem turn_injective : Function.Injective (turn 0) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (not_period h e)
  · exact h
  · exact False.elim (not_period h e.symm)

theorem turn_pair {ε : ℝ} (e : 0<ε) :
    ∃ i j : ℕ, 0<turn 0 j-turn 0 i ∧ turn 0 j-turn 0 i<ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  have n0 : (0:ℝ)<N := lt_trans (by positivity) hN
  let f (i : ℕ) := ⌊turn 0 i*N⌋₊
  have pos (i : ℕ) : (0:ℝ)≤turn 0 i*N :=
    mul_nonneg (Int.fract_nonneg _) n0.le
  have maps : Set.MapsTo f ↑(range (N+1)) ↑(range N) := by
    intro i _
    exact mem_range.mpr ((Nat.floor_lt (pos i)).mpr
      (by simpa [turn] using mul_lt_mul_of_pos_right (Int.fract_lt_one (0-i*alpha)) n0))
  have sub {i j : ℕ} (a : f i=f j) : turn 0 j-turn 0 i<ε := by
    have t : turn 0 j*N < (f j:ℝ)+1 := Nat.lt_floor_add_one _
    rw [← a] at t
    have d : (f i:ℝ)≤turn 0 i*N := Nat.floor_le (pos _)
    apply lt_of_mul_lt_mul_right _ n0.le
    linarith [(div_lt_iff₀ e).mp hN]
  obtain ⟨i,_,j,_,u,g⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  rcases lt_or_gt_of_ne (turn_injective.ne u) with a|a
  · exact ⟨i,j,sub_pos.mpr a,sub g⟩
  exact ⟨j,i,sub_pos.mpr a,sub g.symm⟩

noncomputable def weight3 (z : ℝ) := exp (-z * log 3)
noncomputable def wave (x : ℝ) (i : ℕ) := weight3 (turn x i)

theorem weight3_anti {u v : ℝ} (h : u ≤ v) : weight3 v ≤ weight3 u :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) log3_pos.le)

theorem weight3_at_one : weight3 1 = 1/3 := by
  simp [weight3, exp_neg, exp_log, one_div]

theorem wave_bounds (x : ℝ) (i : ℕ) : 1/3<wave x i ∧ wave x i≤1 := by
  constructor
  · rw [← weight3_at_one]
    exact exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg (Int.fract_lt_one _)) log3_pos)
  exact (weight3_anti (Int.fract_nonneg _)).trans (by simp [weight3])

theorem turn_change (x : ℝ) (i j m : ℕ) :
    turn x (j+m)=Int.fract (turn x (i+m)+(turn 0 j-turn 0 i)) := by
  unfold turn
  rw [Int.fract_fract_add,← Int.fract_add_fract (x-_) (Int.fract _-Int.fract _)]
  have a (s t : ℝ) : Int.fract (Int.fract s-Int.fract t)=Int.fract (s-t) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨⌊t⌋-⌊s⌋,?_⟩
    rw [Int.cast_sub]
    unfold Int.fract
    ring
  rw [a,Int.fract_add_fract]
  push_cast
  congr 1
  ring

theorem wrap_weight {u δ : ℝ} (hu : 0≤u) (ho : u<1) (p : 0<δ) (l : δ<1) :
    let v := Int.fract (u+δ)
    let a := exp (δ * log 3)
    2/3*(u+δ-v) ≤ a*weight3 v-weight3 u ∧
    a*weight3 v-weight3 u ≤ a*(2/3)*(u+δ-v) := by
  dsimp only
  by_cases h : u+δ<1
  · rw [Int.fract_eq_self.mpr ⟨by linarith,h⟩,sub_self]
    simp only [weight3,← exp_add,show δ*log 3+-(u+δ)*log 3= -u*log 3 by ring]
    simp
  have v : Int.fract (u+δ)=u+δ-1 := by
    apply Int.fract_eq_iff.mpr
    exact ⟨by linarith,by linarith,1,by push_cast;ring⟩
  have b : exp (δ*log 3)*weight3 (u+δ-1)=3*weight3 u := by
    unfold weight3
    rw [← exp_add,show δ*log 3+-(u+δ-1)*log 3=log 3+ -u*log 3 by ring,
        exp_add,exp_log (by norm_num)]
  have lt := weight3_anti (show 1-δ≤u by linarith)
  have g : weight3 (1-δ)=exp (δ*log 3)/3 := by
    rw [weight3,show -(1-δ)*log 3=δ*log 3-log 3 by ring, exp_sub,exp_log (by norm_num)]
  rw [v,b,show u+δ-(u+δ-1)=1 by ring]
  rw [g] at lt
  have z := weight3_anti ho.le
  rw [weight3_at_one] at z
  constructor <;> linarith

theorem pair_sum (x : ℝ) (i j n : ℕ) {δ : ℝ} (h : δ=turn 0 j-turn 0 i) (p : 0<δ) :
    let a := exp (δ*log 3)
    let d := (∑ m ∈ range n, turn x (i+m)) + n*δ - ∑ m ∈ range n, turn x (j+m)
    let y := a*(∑ m ∈ range n, wave x (j+m)) - ∑ m ∈ range n, wave x (i+m)
    2/3*d ≤ y ∧ y ≤ a*(2/3)*d := by
  dsimp only
  have b : δ<1 := by
    have b₀ : 0≤turn 0 i := Int.fract_nonneg _
    have b₁ : turn 0 j<1 := Int.fract_lt_one _
    linarith
  have k (m : ℕ) := wrap_weight (show 0≤turn x (i+m) from Int.fract_nonneg _)
    (Int.fract_lt_one _) p b
  simp only [h,← turn_change] at k
  subst δ
  have u := sum_le_sum (s:=range n) (fun m _ => (k m).1)
  have v := sum_le_sum (s:=range n) (fun m _ => (k m).2)
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul] at u v
  rw [mul_sub (n:ℝ)]
  exact ⟨u,v⟩

theorem shift_bound (f : ℕ → ℝ) (a : ∀ i, 0≤f i ∧ f i≤1) (n i : ℕ) :
    |(∑ m ∈ range n, f (i+m))-∑ m ∈ range n, f m| ≤ (i:ℝ) := by
  have f₀ (u : ℕ → ℕ) : 0≤∑ m ∈ range i, f (u m) :=
    sum_nonneg (fun m _ => (a _).1)
  have f₁ (u : ℕ → ℕ) : ∑ m ∈ range i, f (u m)≤(i:ℝ) := by
    simpa using sum_le_sum (s:=range i) (fun m _ => (a (u m)).2)
  have eq := sum_range_add f i n
  rw [Nat.add_comm i n,sum_range_add] at eq
  exact abs_le.mpr ⟨by linarith [f₀ (n+·),f₁ (fun w => w)],by linarith [f₁ (n+·),f₀ (fun w => w)]⟩

noncomputable def turns (x : ℝ) (n : ℕ) := ∑ i ∈ range n, wave x i

theorem approx_turns (x : ℝ) (i j n : ℕ) {δ : ℝ} (h : δ=turn 0 j-turn 0 i) (p : 0<δ) :
    let a := exp (δ*log 3)
    let K := 2*a*(i+j)
    2/3*(n*δ)-K ≤ (a-1)*turns x n ∧
    (a-1)*turns x n ≤ a*(2/3)*(n*δ)+K := by
  dsimp only
  set a := exp (δ*log 3)
  have h₁ : 1≤a := one_le_exp_iff.mpr (mul_pos p log3_pos).le
  have h₀ : 0≤a := by linarith
  have at_ (m : ℕ) : 0≤turn x m ∧ turn x m≤1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have aw (m : ℕ) : 0≤wave x m ∧ wave x m≤1 :=
    ⟨(exp_pos _).le,(wave_bounds _ _).2⟩
  obtain ⟨d,e⟩ := pair_sum x i j n h p
  obtain ⟨u,v⟩ := abs_le.mp (shift_bound (turn x) at_ n i)
  obtain ⟨r,s⟩ := abs_le.mp (shift_bound (turn x) at_ n j)
  obtain ⟨l,m⟩ := abs_le.mp (shift_bound (wave x) aw n i)
  obtain ⟨f,g⟩ := abs_le.mp (shift_bound (wave x) aw n j)
  have ai := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg i)
  have aj := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg j)
  unfold a at *
  unfold turns
  constructor
  · linarith only [d,u,s,l,mul_le_mul_of_nonneg_left g h₀,ai,aj,
      (Nat.cast_nonneg i : (0:ℝ) ≤ i),(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  · linarith only [e,mul_le_mul_of_nonneg_left v h₀,mul_le_mul_of_nonneg_left r h₀,m,
      mul_le_mul_of_nonneg_left f h₀,ai,aj,
      (Nat.cast_nonneg i : (0:ℝ) ≤ i),(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

end CollatzAnalysis.Survival
