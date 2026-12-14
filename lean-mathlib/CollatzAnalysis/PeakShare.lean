import CollatzAnalysis.HighBand

namespace CollatzAnalysis.Peaks

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Neighbors Collatz.WordGrowth Near

/-!
# A finite estimate for the share of prominent starts

We compare two binomial coefficients with upper indices
t+d and t-P. Each deleted position can destroy at most as
many subsets as contain a particular position. This gives
an explicit relative error even for varying parameters.
-/

theorem sum_le_one (t d : ℕ) :
    (∑ j ∈ range (d+1), t.choose j) ≤ (t+d).choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,Nat.add_succ t,Nat.choose_succ_succ]
    exact Nat.add_le_add ih (Nat.choose_le_choose _ (Nat.le_add_right ..))

theorem high_upper {t d : ℕ} (dt : d<t) :
    (highRows t d).card ≤ (t+d).choose d := by
  rw [high_count dt]
  exact sum_le_one t d

theorem delete_cost (u p e : ℕ) :
    (u+p).choose (e+1) ≤ u.choose (e+1)+p*(u+p).choose e := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.add_succ,Nat.choose_succ_succ,Nat.succ_mul]
    have a := Nat.choose_le_choose e (Nat.le_succ (u+p))
    have b := Nat.mul_le_mul_left p a
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem relative_delete {N d u p : ℕ} (positive : 0<d) (l : u≤N) (s : N≤u+p) :
    N*N.choose d ≤ N*u.choose d + p*d*N.choose d := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  by_cases eq : N=0
  · subst N
    simp
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero eq
  have b : (v+1).choose (e+1) ≤ u.choose (e+1)+p*v.choose e := by
    by_cases same : u=v+1
    · rw [same]
      omega
    have t := delete_cost u (v-u) e
    rw [Nat.add_sub_of_le (by omega : u≤v)] at t
    rw [Nat.choose_succ_succ]
    have k := Nat.mul_le_mul_right (v.choose e) (show v-u+1≤p by omega)
    rw [Nat.succ_mul] at k
    simp only [Nat.succ_eq_add_one] at *
    omega
  have r := Nat.mul_le_mul_left (v+1) b
  rw [Nat.mul_add,Nat.mul_left_comm _ p,Nat.add_one_mul_choose_eq] at r
  simpa only [Nat.succ_eq_add_one,mul_assoc,mul_comm,mul_left_comm] using r

theorem compare_counts {N U S C D : ℕ} (su : S≤U)
    (r : N*U≤N*C+D*U) : N*S ≤ N*C+D*S := by
  by_cases h : N≤D
  · exact le_trans (Nat.mul_le_mul_right S h) (Nat.le_add_left ..)
  have q := Nat.mul_le_mul_right (U-S) (Nat.le_of_not_ge h)
  have a := Nat.add_sub_of_le su
  have u := congrArg (fun z : ℕ => N*z) a
  have v := congrArg (fun z : ℕ => D*z) a
  rw [Nat.mul_add] at u v
  omega

def lossBound (t d m g : ℕ) : ℝ :=
  (((reserve d m g+d)*d : ℕ) : ℝ) / (t+d : ℕ)

def share (t d m g : ℕ) : ℝ :=
  ((highHeights t d m g).card : ℝ) / (highRows t d).card

theorem finite_share {d m t : ℕ} (pos : 0<d) (room : d≤m) (dt : d<t) (g : ℕ) :
    (t+d)*(highRows t d).card ≤ (t+d)*(highHeights t d m g).card +
      (reserve d m g+d)*d*(highRows t d).card := by
  apply compare_counts (high_upper dt)
  apply (relative_delete (p:=reserve d m g+d) (u:=t-reserve d m g) pos
    (by omega) (by omega)).trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (padded_count pos room g t)) _

theorem rows_pos {t d : ℕ} (dt : d<t) : 0 < (highRows t d).card := by
  have p := high_count dt
  rw [p]
  exact sum_pos' (fun _ _ => by omega) ⟨0,mem_range.mpr (by omega),by simp⟩

theorem share_bounds {d m t : ℕ} (pos : 0<d) (room : d≤m) (dt : d<t) (g : ℕ) :
    1-lossBound t d m g ≤ share t d m g ∧ share t d m g ≤ 1 := by
  have hp : (0:ℝ)<(highRows t d).card := by exact_mod_cast rows_pos dt
  have tp : (0:ℝ)<((t+d:ℕ):ℝ) := by positivity
  unfold share lossBound
  constructor
  · have q : ((t+d:ℕ):ℝ) * (highRows t d).card ≤ ((t+d:ℕ):ℝ) *
        (highHeights t d m g).card + (((reserve d m g+d)*d:ℕ):ℝ) *
        (highRows t d).card := by exact_mod_cast finite_share pos room dt g
    rw [le_div_iff₀ hp,sub_mul,one_mul,div_mul_eq_mul_div,sub_le_iff_le_add,
        ← sub_le_iff_le_add',le_div_iff₀ tp]
    linarith
  · rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast at_most_rows t d m g

theorem share_tends_one {d m g : ℕ → ℕ}
    (params : ∀ᶠ t in atTop, 0<d t ∧ d t≤m t ∧ d t<t)
    (small : Tendsto (fun t => lossBound t (d t) (m t) (g t)) atTop (𝓝 0)) :
    Tendsto (fun t => share t (d t) (m t) (g t)) atTop (𝓝 1) := by
  have h : Tendsto (fun t => 1-lossBound t (d t) (m t) (g t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub small
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [params] with t p
    exact (share_bounds p.1 p.2.1 p.2.2 _).1
  · filter_upwards [params] with t p
    exact (share_bounds p.1 p.2.1 p.2.2 _).2

end

end CollatzAnalysis.Peaks
