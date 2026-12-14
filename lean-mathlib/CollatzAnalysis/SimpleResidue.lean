import CollatzAnalysis.Heights
import Collatz.ClockLap
import Collatz.LastTwoTicks

/-!
# A correction bound independent of both length and starting value

For a segment with positive distinct inputs, sum the reciprocal bound on
dyadic shells from the very bottom. This is enough for qualitative and
additive-error statements. In particular it gives a uniform upper bound on
Roosendaal's residue for trajectories that reach 1. We never need to know
which trajectories those are.

The exact integer estimates live in `Collatz.BandRecord.geometric`.
We clear the denominators with a single factorial, used only in the
proof. No factorial is evaluated.
-/

namespace CollatzAnalysis.Clock

open Collatz Collatz.WordGrowth Collatz.BandRecord Collatz.FallClock Real

noncomputable def reciprocal (x i : ℕ) : ℝ := 1 / (3*(walk i x : ℝ))

theorem reciprocal_sum {x t : ℕ} (pos : 0 < x) (sp : Simple t x) :
    ((List.range t).map (reciprocal x)).sum ≤ 3712/9 := by
  let M := ((List.range t).map (fun i => walk i x)).sum
  let D := M.factorial
  let c (i : ℕ) := D / walk i x
  have bound (i : ℕ) (hi : i ∈ List.range t) : walk i x ≤ M :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩ :
      walk i x ∈ (List.range t).map (fun j => walk j x))
  have g := geometric sp c (fun i _ => Nat.mul_div_le D (walk i x))
    (m:=0) (d:=M) (L:=List.range t) List.nodup_range (fun i hi =>
      ⟨List.mem_range.mp hi,by have := walk_pos pos i; rw [pow_zero]; omega,
        by rw [Nat.zero_add]; exact (bound i hi).trans_lt (Nat.lt_pow_self (by decide))⟩)
  simp only [Nat.pow_zero,Nat.one_mul] at g
  have gr : 3 * (((List.range t).map c).sum:ℝ) ≤ 3712 * (D:ℝ) := by
    exact_mod_cast g
  have eq : (((List.range t).map c).sum:ℝ) =
      (3*(D:ℝ))*((List.range t).map (reciprocal x)).sum := by
    rw [Nat.cast_list_sum,List.map_map,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have wp := walk_pos pos i
    have prod : (walk i x:ℝ) * (c i:ℝ) = D := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_factorial wp (bound i hi)))
    change (c i:ℝ) = _
    unfold reciprocal
    have h : (0:ℝ) < walk i x := by exact_mod_cast wp
    field_simp
    nlinarith only [prod]
  rw [eq] at gr
  have dp : (0:ℝ) < D := by exact_mod_cast Nat.factorial_pos M
  apply le_of_mul_le_mul_left _ dp
  linarith only [gr]

noncomputable def correction (x t : ℕ) : ℝ :=
  (t:ℝ)*log 2 + log (walk t x) - (oddCount t x:ℝ)*log 3 - log x

private theorem step_correction {x : ℕ} (pos : 0<x) :
    log 2 + log (T x) - (x%2:ℕ)*log 3 - log x ≤ 1/(3*(x:ℝ)) := by
  have xp : (0:ℝ)<x := by exact_mod_cast pos
  have tp : (0:ℝ)<T x := by exact_mod_cast (walk_pos pos 1 : 0 < T x)
  rw [← log_mul (by norm_num) tp.ne']
  by_cases e : x%2 = 0
  · have a : (2:ℝ)*T x=x := by
      exact_mod_cast (show 2*T x=x by rw [T,ite_eq_left e]; omega)
    rw [a,e]
    simp only [Nat.cast_zero,zero_mul,sub_zero,sub_self]
    positivity
  have a : (2:ℝ)*T x = 3*(x:ℝ)+1 := by
    exact_mod_cast (show 2*T x=3*x+1 by rw [T,ite_eq_right e]; omega)
  have b : log ((3*(x:ℝ)+1)/(3*x)) ≤ 1 / (3*x) := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) xp.ne'] at b
  rw [a,show x%2=1 by omega,Nat.cast_one]
  linarith

theorem log_bound {x : ℕ} (pos : 0 < x) (t : ℕ) :
    correction x t ≤ ((List.range t).map (reciprocal x)).sum := by
  induction t with
  | zero => simp [correction,oddCount,walk,orbit]
  | succ t ih =>
    have step := step_correction (walk_pos pos t)
    unfold correction at ih ⊢
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton,oddCount_add,show oddCount 1 (walk t x)=walk t x % 2 by rfl,
        show walk (t+1) x=T (walk t x) from orbit_succ T _ _]
    push_cast
    unfold reciprocal at *
    linarith only [ih,step]

theorem simple_log {x t : ℕ} (pos : 0 < x) (sp : Simple t x) :
    correction x t ≤ 3712/9 :=
  (log_bound pos t).trans (reciprocal_sum pos sp)

theorem half_log_two : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by norm_num)
  rw [log_inv] at h
  linarith

theorem product_upper {x t n : ℕ} (hn : 1000 ≤ n) (pos : 0 < x) (sp : Simple t x) :
    2^t*walk t x < 2^n*(3^oddCount t x*x) := by
  have wp := walk_pos pos t
  have wr : (0:ℝ) < walk t x := by exact_mod_cast wp
  have xr : (0:ℝ) < x := by exact_mod_cast pos
  have e := simple_log pos sp
  unfold correction at e
  have h : (2:ℝ)^t * walk t x < 2^n*(3^oddCount t x*(x:ℝ)) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by positivity) wr.ne',log_mul (by positivity) (by positivity),
      log_mul (by positivity) xr.ne',log_pow,log_pow,log_pow]
    have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
    have big := mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [e,hn',big]
  exact_mod_cast h

theorem distinct_to_one {x t : ℕ} (first : FirstOne x t) : Simple t x := by
  intro i j lt hi e
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi.le
  apply first.2 (i+d) (by omega)
  have h := first.1
  rw [hd, walk,orbit_add] at h
  rw [walk,orbit_add,show orbit T i x = orbit T j x from e]
  exact h

/-- A finite uniform bound for the residue through the first visit to one,
over all positive starts for which there is such a visit. -/
theorem weak_residue {x t : ℕ} (pos : 0 < x) (first : FirstOne x t) :
    2^t < 2^1000*(3^oddCount t x*x) := by
  simpa only [first.1,mul_one] using product_upper (n:=1000) le_rfl pos (distinct_to_one first)

/-!
## One low multiplier certifies eventual repetition

Suppose $2^{k+1000} 3^{S_b-b}\le2^{S_b}$ just once.
With $b$ fixed, $3^{s-b}/2^s$ is increasing for $s\ge b$.
So if a row were still simple at its own time $s_b(x)$,
our upper bound would put a positive integer strictly below
one. Thus every row has already repeated an input.

Conversely, if every row eventually repeats, the multipliers
tend to zero. This is a necessary and sufficient finite
certificate for boundedness of the band. The bound 1000 is
a convenient round number. Its size affects when the test
can succeed, not the equivalence.
-/

private theorem later_test {s u b M : ℕ} (h : 2^s < M*3^(s-b)) (before : b ≤ s)
    (le : s ≤ u) : 2^u < M*3^(u-b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show s+d-b=s-b+d by omega,pow_add,pow_add,← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos d)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d))

theorem repeat_before {k b x n : ℕ} (hk : 0 < k) (hn : 1000 ≤ n)
    (dip : 2^(n+k)*3^(latest k b-b) ≤ 2^latest k b) (sx : bits k x) :
    ∃ i j, i < j ∧ j < lastTime x b ∧ walk i x = walk j x := by
  by_contra no
  let s := lastTime x b
  have simple : Simple s x := fun i j h l e => no ⟨i,j,h,l,e⟩
  have pos := (Nat.two_pow_pos _).trans_le sx.1
  have f : falls s x = b := (at_peak x b).1
  have o := split_count s x
  have large : 2^s < 2^(n+k)*3^(s-b) := by
    calc
      _ ≤ 2^s*walk s x := Nat.le_mul_of_pos_right _ (walk_pos pos _)
      _ < 2^n*(3^oddCount s x*x) := product_upper hn pos simple
      _ ≤ 2^n*(3^oddCount s x*2^k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sx.2.le)
      _ = _ := by rw [show s-b=oddCount s x by omega,pow_add]; ac_rfl
  exact (not_lt_of_ge dip) (later_test large (by omega) ((latest_spec hk b).2 _ sx))

theorem one_dip {k n : ℕ} (hk : 0 < k) (hn : 1000 ≤ n) : BoundedBand k ↔
    ∃ b, 2^(n+k)*3^(latest k b-b) ≤ 2^latest k b := by
  constructor
  · intro bd
    obtain ⟨b,small⟩ := fades_of_bounded hk bd (2^(n+k))
    exact ⟨b,(small b le_rfl).le⟩
  · rintro ⟨b,dip⟩
    apply bounded_iff_repeat.mpr
    intro x sx
    obtain ⟨i,j,h,_,e⟩ := repeat_before hk hn dip sx
    exact ⟨i,j,h,e⟩

end CollatzAnalysis.Clock
