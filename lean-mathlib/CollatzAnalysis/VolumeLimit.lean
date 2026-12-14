import CollatzAnalysis.VolumeTail
import CollatzAnalysis.Reals

/-!
# A limit as the interval and time grow together

A sample counts distinct visited values. Think of all values,
or just the ones below twice the initial cutoff. For a fixed
time we can find an interval size $p$ on whose multiples the
count scales exactly, with $m$ values per block. The limiting
ratio at that time is $m/p$.

The argument needs three facts, spelled out in `Visits.Sample`.

* The count increases weakly with either cutoff or time.
* Each additional value costs a discovery in the full table.
* At fixed time, some block size gives the exact count on
  every multiple.

This separates the limit argument from the particular choice
of heights we want to study. We can even let the block size
grow very quickly with the time.
-/

namespace CollatzAnalysis.Visits

open Collatz Collatz.FirstRows Filter Topology

structure Sample where
  count : ℕ → ℕ → ℕ
  block : ℕ → ℕ
  amount : ℕ → ℕ
  pos : ∀ t, 0 < block t
  scale : ∀ t q, count (q*block t) t = q*amount t
  mono : ∀ {M N t u}, M ≤ N → t ≤ u → count M t ≤ count N u
  extra : ∀ {N t u}, t ≤ u →
    count N u + volume T N t ≤ count N t + volume T N u

variable (S : Sample)

noncomputable def Sample.ratio (N t : ℕ) := (S.count N t : ℝ) / N

noncomputable def Sample.coeff (t : ℕ) := (S.amount t : ℝ) / S.block t

noncomputable def Sample.limit := ⨆ t, S.coeff t

theorem Sample.round (N t : ℕ) :
    S.count N t * S.block t ≤ (N+S.block t)*S.amount t ∧
    N*S.amount t ≤ (S.count N t + S.amount t)*S.block t := by
  let q := N / S.block t
  have lo : q * S.block t ≤ N := Nat.div_mul_le_self _ _
  have hi : N ≤ (q+1)*S.block t := (Nat.div_lt_iff_lt_mul (S.pos t)).mp
    (Nat.lt_succ_self q) |>.le
  have a := S.mono lo (Nat.le_refl t)
  have b := S.mono hi (Nat.le_refl t)
  rw [S.scale] at a b
  constructor
  · apply le_trans (Nat.mul_le_mul_right _ b)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (by rw [Nat.add_mul,Nat.one_mul]; omega)
  apply le_trans (Nat.mul_le_mul_right _ hi)
  rw [Nat.mul_right_comm,Nat.add_mul,Nat.one_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right a _)

theorem Sample.fixed_error {N : ℕ} (p : 0<N) (t : ℕ) :
    |S.ratio N t - S.coeff t| ≤ (S.amount t : ℝ) / N := by
  have hn : 0 < (N:ℝ) := by positivity
  have hp : 0 < (S.block t : ℝ) := by exact_mod_cast S.pos t
  have a : (S.count N t : ℝ) * S.block t ≤ ((N:ℝ)+S.block t)*S.amount t := by
    exact_mod_cast (S.round N t).1
  have b : (N:ℝ)*S.amount t ≤ ((S.count N t:ℝ)+S.amount t)*S.block t := by
    exact_mod_cast (S.round N t).2
  unfold ratio coeff
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [a,b]

theorem Sample.fixed (t : ℕ) :
    Tendsto (fun N => S.ratio N t) atTop (𝓝 (S.coeff t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have h := tendsto_natCast_atTop_atTop.const_div_atTop (S.amount t : ℝ)
  filter_upwards [h.eventually_lt_const ep,eventually_ge_atTop 1] with N l p
  rw [Real.dist_eq]
  exact (S.fixed_error p t).trans_lt l

/-!
## A uniform approximation

When the time and cutoff are large enough we have a useful
sandwich. Both the answer at our finite deadline and the
limiting constant are close to the coefficient for time $20j$.
The possible discrepancy for rounding $N$ goes to zero for
fixed $j$. The other error, $82/2^j$, goes to zero as $j$
increases. The supremum in `Visits.Sample.limit` is thus
finite and comes with an error estimate.
-/

theorem Sample.step_bound {N j t : ℕ} (p : 0<N) (pt : 0<t) (big : budget j*t^20≤N) :
    S.ratio N t ≤ S.ratio N (20*j) + 82/(2:ℝ)^j := by
  have b : 2^j*S.count N t ≤ 2^j*S.count N (20*j)+82*N := by
    rcases le_total t (20*j) with lo|hi
    · exact (Nat.mul_le_mul_left _ (S.mono (Nat.le_refl _) lo)).trans (Nat.le_add_right _ _)
    have u := Nat.mul_le_mul_left (2^j) (S.extra (N:=N) hi)
    rw [Nat.mul_add,Nat.mul_add] at u
    have v := tail pt big
    omega
  have hn : 0 < (N:ℝ) := by positivity
  have a : (2:ℝ)^j*S.count N t ≤ 2^j*S.count N (20*j)+82*N := by exact_mod_cast b
  unfold ratio
  field_simp
  linarith only [a]

theorem Sample.increasing : Monotone S.coeff := by
  intro t u h
  apply le_of_tendsto_of_tendsto (S.fixed t) (S.fixed u)
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
    (by exact_mod_cast S.mono (Nat.le_refl n) h) (by positivity)

theorem Sample.coeff_bound (j t : ℕ) :
    S.coeff t ≤ S.coeff (20*j) + 82/(2:ℝ)^j := by
  apply (S.increasing (Nat.le_succ t)).trans
  apply le_of_tendsto_of_tendsto (S.fixed (t+1)) ((S.fixed (20*j)).add tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (budget j*(t+1)^20)] with N p g
  exact S.step_bound p (Nat.succ_pos _) g

theorem Sample.bounded : BddAbove (Set.range S.coeff) := by
  refine ⟨S.coeff (20*0)+82/(2:ℝ)^0,?_⟩
  rintro _ ⟨t,rfl⟩
  exact S.coeff_bound _ t

theorem Sample.coeff_le (t : ℕ) : S.coeff t ≤ S.limit :=
  le_ciSup S.bounded t

theorem Sample.limit_le (j : ℕ) : S.limit ≤ S.coeff (20*j) + 82/(2:ℝ)^j :=
  ciSup_le (S.coeff_bound j)

theorem Sample.deadline_error {N j t : ℕ} (p : 0<N) (pt : 0<t) (long : 20*j≤t)
    (big : budget j*t^20≤N) :
    |S.ratio N t - S.limit| ≤ 82/(2:ℝ)^j + S.amount (20*j)/N := by
  have a : S.ratio N (20*j) ≤ S.ratio N t :=
    div_le_div_of_nonneg_right (by exact_mod_cast S.mono (Nat.le_refl N) long) (by positivity)
  have b := S.step_bound p pt big
  have e := abs_le.mp (S.fixed_error p (20*j))
  rw [abs_le]
  constructor <;> linarith only [a,b,e.1,e.2,S.coeff_le (20*j),S.limit_le j]

/-!
## Growing time windows

Take any sequence of experiments with $N,h\to\infty$ and
$h^{20}/N\to0$. These include every fixed power of $\log N$
as a time budget. The limiting count per start depends only on
the sample. The order of the sampled values along the paths
can still be very complicated. We make no assumption that a
path is eventually periodic.
-/

theorem Sample.converges {N h : ℕ → ℕ}
    (large : Tendsto N atTop atTop) (long : Tendsto h atTop atTop)
    (short : Tendsto (fun n => (h n : ℝ)^20 / N n) atTop (𝓝 0)) :
    Tendsto (fun n => S.ratio (N n) (h n)) atTop (𝓝 S.limit) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have half : 0<ε/2 := by positivity
  have a := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop 82
  obtain ⟨j,l⟩ := (a.eventually_lt_const half).exists
  have b : Tendsto (fun n => (N n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp large
  have c := (b.const_div_atTop (S.amount (20*j):ℝ)).eventually_lt_const half
  have bp : 0 < (budget j:ℝ) := by unfold budget; positivity
  have d := short.eventually_lt_const (show 0 < 1 / (budget j:ℝ) by positivity)
  filter_upwards [large.eventually (eventually_ge_atTop 1),
    long.eventually (eventually_ge_atTop 1),
    long.eventually (eventually_ge_atTop (20*j)),c,d] with n p t le r s
  have big : budget j*(h n)^20 ≤ N n := by
    have pn : 0<(N n:ℝ) := by exact_mod_cast p
    have hi := (div_lt_div_iff₀ pn bp).mp s
    rw [mul_comm,one_mul] at hi
    exact_mod_cast hi.le
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (S.deadline_error p t le big)
  exact (add_lt_add l r).trans_eq (add_halves ε)

theorem Sample.coeff_tendsto : Tendsto S.coeff atTop (𝓝 S.limit) :=
  tendsto_atTop_ciSup S.increasing S.bounded

/-- The unrestricted sample counts all distinct states. -/
def whole : Sample where
  count N t := volume T N t
  block t := 6^t
  amount := FirstRows.mass
  pos _ := by positivity
  scale := aligned_volume
  mono := volume_mono
  extra := fun {_ _ _} _ => le_of_eq (Nat.add_comm _ _)

theorem volume_limit {N h : ℕ → ℕ}
    (large : Tendsto N atTop atTop) (long : Tendsto h atTop atTop)
    (short : Tendsto (fun n => (h n : ℝ)^20 / N n) atTop (𝓝 0)) :
    Tendsto (fun n => (volume T (N n) (h n) : ℝ) / N n) atTop
      (𝓝 (⨆ t, (FirstRows.mass t : ℝ) / 6^t)) := by
  have e : whole.limit = ⨆ t, (FirstRows.mass t : ℝ) / 6^t := by
    simp [Sample.limit,Sample.coeff,whole]
  rw [← e]
  exact whole.converges large long short

end CollatzAnalysis.Visits
