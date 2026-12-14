import CollatzAnalysis.RatioTests

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Real Multiplier Mixing

/-!
# Exponentially accurate approximation on a linear list of values

A ratio other than the absorbing value one comes from an
earlier arrival saving $d$ steps and using $k$ fewer rises.
The interval $2^d<3^k<2^{d+1}$ fixes $k$ once $d$ is given.
For $m>0$ at most $m+1$ distinct values suffice at depth $m$.
-/

variable {w : Word} {m d k : ℕ} {z : ℝ}

def RatioPair (d k : ℕ) := 2^d<3^k ∧ 2*3^k≤3*2^d

theorem ratio_pair (h : Live w) (l : 0<w.length) :
    ∃ d k : ℕ, 0<d ∧ d≤w.length ∧ RatioPair d k ∧
      barrier w=(2:ℝ)^d/3^k := by
  obtain ⟨r,d,k,a,b,_,_,c,e,f⟩ := gap_data h l
  rw [Neighbors.path_count (source_path w)] at c
  rw [Collatz.walk,(source_path w).orbit_eq] at e
  have g := earlier_floor h (List.length_pos_iff.mp l)
  rw [earlier,e,c,Nat.mul_left_comm 2,Nat.mul_left_comm 3] at g
  refine ⟨d,k,a,b,⟨f,Nat.le_of_mul_le_mul_left g (Nat.pow_pos (by decide))⟩,?_⟩
  have q : (3:ℝ)^ones w=3^r*3^k := by exact_mod_cast c
  rw [barrier,ite_eq_left h,earlier,e,q]
  push_cast
  rw [mul_div_mul_left _ _ (by positivity)]

theorem RatioPair.unique {j : ℕ} (a : RatioPair d k) (b : RatioPair d j) : k=j := by
  have one {k j : ℕ} (u : RatioPair d k) (v : RatioPair d j) : j≤k := by
    by_contra! f
    have p := Nat.pow_le_pow_right (by decide : 0<3) (show k+1≤j from f)
    rw [Nat.pow_succ] at p
    have t := u.1
    have e := v.2
    omega
  exact le_antisymm (one b a) (one a b)

def ratioAt (d : ℕ) : ℝ :=
  if h : ∃ k, RatioPair d k then (2:ℝ)^d / 3^(Classical.choose h) else 0

def candidates (m : ℕ) : Finset ℝ :=
  insert 1 ((range m).image fun j => ratioAt (j+1))

theorem candidate_count (m : ℕ) : (candidates m).card≤m+1 := by
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (card_range m).le) _)

theorem barrier_candidate (l : 0<w.length) : barrier w ∈ candidates w.length := by
  by_cases h : Live w
  · obtain ⟨d,k,p,b,c,e⟩ := ratio_pair h l
    refine mem_insert_of_mem (mem_image.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩)
    have a : ∃ j, RatioPair d j := ⟨k,c⟩
    rw [Nat.sub_add_cancel p,ratioAt,dite_eq_left a,c.unique (Classical.choose_spec a) |>.symm,e]
  simp [candidates,barrier,h]

/-!
The mass of each point is defined by the limiting equality
test. For any test in $[0,1]$ the weighted sum on a finite
set is the limit of the test restricted to this set.
-/

def point (b t : ℝ) : ℝ := if t=b then 1 else 0

def atom (hz : 0<z) (b : ℝ) := testLimit hz (point b)

theorem point_test (b : ℝ) : UnitTest (point b) := by
  intro t _
  rw [point]
  split <;> simp

theorem atom_nonneg (hz : 0<z) (b : ℝ) : 0≤atom hz b := by
  apply ge_of_tendsto (test_converges hz (point_test b))
  exact Eventually.of_forall fun _ =>
    Law.ge _ fun w _ => (point_test b _ (barrier_mem w)).1

theorem atom_one (hz : 0<z) : atom hz 1=1-share z Live := by
  apply tendsto_nhds_unique (test_converges hz (point_test 1))
  have c := (probability_limit hz live_closed).const_sub 1
  apply c.congr
  intro n
  rw [mass_mean hz,← (draw hz n).const 1,← Law.sub]
  apply Law.cong
  intro w _
  by_cases h : Live w
  · simp [flag,h,point,Law.const,((below_one w).mpr h).ne]
  simp [flag,h,point,Law.const,barrier]

def weighted (hz : 0<z) (f : ℝ → ℝ) (S : Finset ℝ) := ∑ b ∈ S, atom hz b*f b

theorem finite_atoms (hz : 0<z) (f : ℝ → ℝ) (S : Finset ℝ) :
    Tendsto (testMean hz (fun b => if b ∈ S then f b else 0)) atTop (𝓝 (weighted hz f S)) := by
  apply (tendsto_finsetSum S (fun b _ => (test_converges hz (point_test b)).mul_const (f b))).congr
  intro n
  simp only [testMean,← Law.rmul,← Law.sum]
  apply Law.cong
  intro w _
  simp [point,eq_comm]

theorem test_clip (hz : 0<z) {f : ℝ → ℝ} (h : UnitTest f) (l : 0<m) :
    0≤testLimit hz f-weighted hz f (candidates m) ∧
      testLimit hz f-weighted hz f (candidates m)≤1-share z (frozen m) := by
  have t := (test_converges hz h).sub (finite_atoms hz f (candidates m))
  have q (n : ℕ) (b : m≤n) :
      testMean hz f n -
        testMean hz (fun x => if x ∈ candidates m then f x else 0) n ∈
          Set.Icc 0 (1-mass z (frozen m) n) := by
    rw [testMean,testMean,← Law.sub]
    constructor
    · apply Law.ge
      intro w _
      split
      · exact sub_nonneg.mpr le_rfl
      exact sub_nonneg.mpr (h _ (barrier_mem w)).1
    rw [mass_mean hz,← (draw hz n).const 1,← Law.sub]
    apply Law.mono
    intro w hw
    have e : w.length=n := mem_words.mp hw
    by_cases a : frozen m w
    · have r : (w.take m).length=m := by simp [e,b]
      have k := barrier_candidate (w:=w.take m) (by omega)
      rw [r,← (show barrier w=barrier (w.take m) from a)] at k
      simp [flag,k,a]
    simp only [flag,ite_eq_right a,sub_zero]
    split
    · simp
    simpa using (h _ (barrier_mem w)).2
  constructor
  · exact ge_of_tendsto t ((eventually_ge_atTop m).mono fun n b => (q n b).1)
  exact le_of_tendsto_of_tendsto t ((probability_limit hz (frozen_closed m)).const_sub 1)
    ((eventually_ge_atTop m).mono fun n b => (q n b).2)

theorem atoms_limit (hz : 0<z) {f : ℝ → ℝ} (h : UnitTest f) :
    Tendsto (fun m => weighted hz f (candidates m)) atTop (𝓝 (testLimit hz f)) := by
  have g := tendsto_const_nhds (x:=testLimit hz f) (f:=atTop (α:=ℕ))
  have t := g.sub ((always_frozen hz).const_sub 1)
  rw [sub_self,sub_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t g ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n e
    exact sub_le_comm.mp (test_clip hz h e).2
  filter_upwards [eventually_gt_atTop 0] with n e
  exact sub_nonneg.mp (test_clip hz h e).1

theorem atoms_total (hz : 0<z) :
    Tendsto (fun m => ∑ b ∈ candidates m, atom hz b) atTop (𝓝 1) := by
  have h : UnitTest (fun _ => 1) := fun _ _ => ⟨zero_le_one,le_rfl⟩
  have e : testLimit hz (fun _ => 1)=1 := by
    apply tendsto_nhds_unique (test_converges hz h)
    apply tendsto_const_nhds.congr
    intro n
    exact ((draw hz n).const 1).symm
  simpa only [weighted,mul_one,e] using atoms_limit hz h

theorem live_atom (hz : 0<z) (d : 0<drift z) :
    ∃ b ∈ Set.Ico (0:ℝ) 1, 0<atom hz b := by
  have h := share_pos hz d
  obtain ⟨n,e⟩ := ((atoms_total hz).eventually
    (lt_mem_nhds (show atom hz 1<1 by rw [atom_one hz];linarith))).exists
  have a : 1 ∈ candidates n := mem_insert_self ..
  rw [← add_sum_erase _ _ a] at e
  have c : 0<∑ b ∈ (candidates n).erase 1, atom hz b := by linarith
  have g : ∃ b ∈ (candidates n).erase 1, 0<atom hz b := by
    by_contra! g
    exact c.not_ge (sum_nonpos g)
  obtain ⟨b,hb,q⟩ := g
  have t := (mem_erase.mp hb).1
  refine ⟨b,?_,q⟩
  by_contra g1
  have u : atom hz b=0 := by
    apply tendsto_nhds_unique (test_converges hz (point_test b))
    apply tendsto_const_nhds.congr
    intro i
    rw [testMean,← (draw hz i).const 0]
    apply Law.cong
    intro w _
    have r : barrier w≠b := by
      rintro rfl
      exact g1 ⟨(barrier_mem w).1,lt_of_le_of_ne (barrier_mem w).2 t⟩
    simp [point,r]
  exact q.ne' u

theorem test_pos (hz : 0<z) (d : 0<drift z) {f : ℝ → ℝ} (h : UnitTest f)
    (p : ∀ b ∈ Set.Ico (0:ℝ) 1, 0<f b) : 0<testLimit hz f := by
  obtain ⟨b,q,k⟩ := live_atom hz d
  refine lt_of_lt_of_le (mul_pos k (p b q)) ?_
  apply le_of_tendsto_of_tendsto ((test_converges hz (point_test b)).mul_const (f b))
    (test_converges hz h)
  apply Eventually.of_forall
  intro n
  dsimp only [testMean]
  rw [← Law.rmul]
  apply Law.mono
  intro w _
  by_cases e : barrier w=b
  · simp [point,e]
  simpa only [point,ite_eq_right e,zero_mul] using (h _ (barrier_mem w)).1

theorem test_dead (hz : 0<z) (d : drift z≤0) {f : ℝ → ℝ} (h : UnitTest f) :
    testLimit hz f=f 1 := by
  apply tendsto_nhds_unique (test_converges hz h)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (vanishing_wins hz d)
  intro n
  rw [testMean,Real.dist_eq,← (draw hz n).const (f 1),← Law.sub,wins,mass_mean hz]
  refine ((draw hz n).abs_le _).trans ?_
  apply Law.mono
  intro w _
  by_cases e : Live w
  · have p := h _ (barrier_mem w)
    have q := h 1 ⟨zero_le_one,le_rfl⟩
    rw [flag,ite_eq_left e]
    exact abs_le.mpr ⟨by linarith [p.1,q.2],by linarith [p.2,q.1]⟩
  simp [barrier,flag,e]

end

end CollatzAnalysis.Survival
