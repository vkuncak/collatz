import CollatzAnalysis.TurnGap

/-!
# Universal error bound and the greedy example

The leading coefficient $1/(6\log 3)$ is exact for the
cost of the last-rise word. For actual inverse errors
we prove an upper bound with the same coefficient,
uniformly over all targets, without a return hypothesis.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

noncomputable def slope3 := 1 / (6 * log 3)

theorem slope3_eq : 4*slope3=mean3 := by
  unfold slope3 mean3
  have := log3_pos
  field_simp
  ring

theorem slope3_pos : 0<slope3 := by unfold slope3; positivity

theorem charged_law {ε : ℝ} (e : 0<ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n y : ℕ} {w : Word}, Line w (leastInput n y) y →
        w.length ≤ n →
        (excess n y:ℝ)+penalty n y w/4 ≤ (slope3+ε)*n+K := by
  obtain ⟨K,c,h⟩ := turns_uniform e
  refine ⟨K+1,by positivity,?_⟩
  intro n y w a l
  have d := (abs_le.mp (h (phase3 (payRatio n y w)) n)).2
  rw [← slope3_eq] at d
  linarith [error_wave a l,show 0≤ε*n by positivity]

theorem inverse_law {ε : ℝ} (e : 0<ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n y : ℕ, (excess n y:ℝ) ≤ (slope3+ε)*n+K := by
  obtain ⟨K,c,h⟩ := charged_law e
  refine ⟨K,c,fun n y => ?_⟩
  obtain ⟨s,l,a⟩ := (least_spec n y).1
  obtain ⟨w,rfl,p⟩ := path_word (leastInput n y) s
  rw [show orbit T w.length (leastInput n y)=y from a] at p
  exact le_trans (le_add_of_nonneg_right (div_nonneg (penalty_nonneg p l)
    (by norm_num : (0:ℝ)≤4))) (h p l)

theorem uniform_inverse_error {ε : ℝ} (e : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, (excess n y:ℝ) ≤ (slope3+ε)*n := by
  obtain ⟨K,_,h⟩ := inverse_law (ε:=ε/2) (by linarith)
  obtain ⟨N,H⟩ := exists_nat_gt (2*K/ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y
  have d := (div_lt_iff₀ e).mp (H.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  linarith [h n y]

theorem greedy_pay {w : Word}
    (a : ∀ i, i<w.length → w.take i=lowWord i) : allPay w=turns 0 w.length := by
  have h : ∀ i, i<w.length → 1/3<1*prefixPay w i ∧ 1*prefixPay w i≤1 := by
    intro i g
    rw [one_mul,prefixPay,a _ g]
    obtain ⟨_,d,k⟩ := low_strip i
    exact ⟨by rw [div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm];exact_mod_cast k,
      (div_le_one (by positivity)).mpr (by exact_mod_cast d)⟩
  simpa [phase3] using full_pay (q:=1) (by norm_num) h

theorem greedy_ends (n : ℕ) : allPay (errorWord n)=turns 0 n := by
  have d := (errorWord_spec n).1
  rw [greedy_pay (w:=errorWord n),d]
  intro i h
  have e : (errorWord n).drop i≠[] := by
    intro g
    have u := congrArg List.length g
    simp at u;omega
  cases n with
  | zero => omega
  | succ n =>
    have m := last_low n
    have r := low_before_end (m.symm.trans (List.take_append_drop i (errorWord (n+1))).symm) e
    rwa [List.length_take,Nat.min_eq_left h.le] at r

theorem greedy_plain (n : ℕ) : allPay (lowWord n)=turns 0 n := by
  rw [greedy_pay (w:=lowWord n),(low_strip n).1]
  intro i h
  have r := low_prefix (List.take_append_drop i (lowWord n)).symm
  rwa [List.length_take,Nat.min_eq_left h.le] at r

theorem turn_tag {w : Word} {n : ℕ} (b : Ballot w) (h : allPay w=turns 0 n) :
    |4*(tag w:ℝ) - turns 0 n| ≤ 4 := by
  have q := b.bound
  have l : (0:ℝ) ≤ 2^w.length/3^ones w := by positivity
  have u : (2:ℝ)^w.length/3^ones w ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast q)
  have t := all_pay_cost w
  obtain ⟨a,g⟩ := tag_cost w
  rw [h] at t
  apply abs_le.mpr
  constructor <;> linarith

theorem low_ballot (n : ℕ) : Ballot (lowWord n) := by
  intro p q e
  have g := (low_strip p.length).2.1
  rwa [← low_prefix e] at g

theorem tag_law (w : ℕ → Word) (b : ∀ n, Ballot (w n))
    (h : ∀ n, allPay (w n)=turns 0 n) :
    Tendsto (fun n : ℕ => (tag (w n):ℝ)/n) atTop (𝓝 slope3) := by
  apply affine_limit (fun n => (tag (w n):ℝ))
  intro ε e
  obtain ⟨K,g,u⟩ := turns_uniform e
  refine ⟨K+1,fun n => ?_⟩
  have f := u 0 n
  rw [← slope3_eq] at f
  obtain ⟨x,y⟩ := abs_le.mp f
  obtain ⟨l,r⟩ := abs_le.mp (turn_tag (b n) (h n))
  have : 0≤ε*n := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem last_limit :
    Tendsto (fun n : ℕ => (tag (errorWord n):ℝ)/n) atTop (𝓝 slope3) :=
  tag_law errorWord (fun n => (errorWord_spec n).2) greedy_ends

theorem low_limit :
    Tendsto (fun n : ℕ => (tag (lowWord n):ℝ)/n) atTop (𝓝 slope3) :=
  tag_law lowWord low_ballot greedy_plain

theorem large_rate {ε : ℝ} (e : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ B, Live (lowWord n) ∨ Live (errorWord n) →
      ∃ y, B<y ∧ (slope3-ε)*n < (excess n y:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,
    low_limit.eventually (Ioi_mem_nhds (sub_lt_self slope3 e)),
    last_limit.eventually (Ioi_mem_nhds (sub_lt_self slope3 e))] with n hn u v
  have p : (0:ℝ) < n := by positivity
  intro B a
  rcases a with g|g
  · obtain ⟨y,k,h,_⟩ := late_error g B
    rw [(low_strip n).1] at h
    exact ⟨y,k,by rw [h];exact (lt_div_iff₀ p).mp u⟩
  obtain ⟨y,k,h,_⟩ := attained_bound g B
  exact ⟨y,k,by rw [h];exact (lt_div_iff₀ p).mp v⟩

end CollatzAnalysis.Survival
