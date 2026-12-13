import CollatzAnalysis.Heights
import Collatz.LandingCost

/-!
# Paying for all the falls in a single landing

Take alpha = log base three of two. The root converts the end of
a long climb back into binary units. The price below multiplies
the result by 4/3 for each even input. We prove an upper bound and
a gap to every non-extremal value simultaneously.
-/

namespace CollatzAnalysis

open Collatz Collatz.FirstHeights Collatz.LandingCost

/-- The inverse of the one-climb growth exponent, $\log_3 2$. -/
noncomputable def alpha := Real.logb 3 2

theorem alpha_pos : 0 < alpha := Real.logb_pos (by norm_num) (by norm_num)

theorem alpha_lt : alpha < 1 := by
  have a : Real.logb 3 2 < Real.logb 3 3 := by
    apply lt_of_not_ge
    intro bad
    have := (Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mp bad
    norm_num at this
  simpa [alpha] using a

theorem alpha_eq : alpha = 1/kappa := by simp [alpha,kappa,lg,Real.logb]

theorem root_three (n : ℕ) : ((3:ℝ)^n)^alpha = (2:ℝ)^n := by
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num),alpha,
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

theorem root_comparison {y : ℝ} {n : ℕ} (low : 3^n ≤ y) :
    3^n * y^alpha ≤ 2^n * y := by
  have p : 0 < y := lt_of_lt_of_le (by positivity) low
  have dec := Real.rpow_le_rpow_of_nonpos (by positivity) low (show alpha-1 ≤ 0 by linarith [alpha_lt])
  have grow := mul_le_mul_of_nonneg_right dec (show 0 ≤ 3^n*y by positivity)
  have cancel {z : ℝ} (pos : 0 < z) : z^(alpha-1)*z = z^alpha := by
    rw [← Real.rpow_add_one pos.ne',sub_add_cancel]
  rw [mul_left_comm, cancel p,← mul_assoc, cancel (by positivity), root_three] at grow
  exact grow

/-- Apply the power $\log_3 2$ to $4y+1$ and subtract the boundary constant 4. -/
noncomputable def value (y : ℕ) : ℝ := ((4*y+1:ℕ):ℝ)^alpha-4

/-- The transformed landing value adjusted by a factor $4/3$ for each even input before it. -/
noncomputable def price (x : ℕ) : ℝ := (4/3:ℝ)^count x * value (landing x)

/-- The upper allowance determined by the starting residue and size. -/
noncomputable def budget (x : ℕ) : ℝ := 8/81*((potential x:ℝ)-54)

/-- The corresponding allowance when the state is treated as the last point of the estimate. -/
noncomputable def finishBudget (x : ℕ) : ℝ := 8/81*((finalPotential x:ℝ)-54)

theorem value_one : value 1 < 0 := by
  have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num : (5:ℝ) < 3^2) alpha_pos
  rw [root_three] at h
  unfold value
  norm_num at h ⊢
  exact h

theorem final_value {y : ℕ} (mem : InS y) (big : y ≠ 20) :
    value y ≤ finishBudget y := by
  have dy : 47 ≤ y := by unfold InS at mem; omega
  have realy : 47 ≤ (y:ℝ) := by exact_mod_cast dy
  have f : finalPotential y = 8*(y+1) := by
    rw [finalPotential,terminal,ite_eq_left (show y%27 = 20 from mem)]
  unfold value finishBudget
  rw [f]
  push_cast
  by_cases low : 4*(y:ℝ)+1 ≤ 3^5
  · have h := Real.rpow_le_rpow (by positivity) low alpha_pos.le
    rw [root_three] at h
    linarith only [realy,h]
  · have h := root_comparison (le_of_not_ge low)
    linarith only [realy,h]

/-- Equality carries a witness to the last power of three. -/
def ExactCost (x : ℕ) : Prop :=
  price x = budget x ∧ ∃ a : ℕ, 2 ≤ a ∧ 4*landing x+1 = 3^(a+2)

/-- The price fits the allowance. At an aligned starting point, either equality
holds in the specified way or less than two thirds is used. -/
def Dichotomy (x : ℕ) : Prop :=
  price x ≤ budget x ∧ (Aligned x → ExactCost x ∨ price x < (2/3)*budget x)

theorem price_last {x r q b : ℕ} (e : count x = b)
    (y : 4*landing x+1 = 3^r*q) :
    price x = (4/3:ℝ)^b * (2^r*(q:ℝ)^alpha-4) := by
  unfold price value
  rw [e,y]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity),root_three]

theorem last_cost {x : ℕ} (hit : x%27=26) : Dichotomy x := by
  obtain ⟨r,q,fac,qcases,last⟩ := LandingCost.last hit
  have pot : potential x = 8*(x+1) := by rw [potential,factor,VisitPieces.grade,hit]; rfl
  have bd : budget x = 8/81*(8*((2:ℝ)^r*q)-54) := by
    unfold budget
    rw [pot,fac]
    push_cast
    rfl
  have positive : 0 ≤ budget x := by
    have px : 8*(x+1) ≥ 54 := by omega
    have p : 54 ≤ ((potential x:ℕ):ℝ) := by rw [pot]; exact_mod_cast px
    unfold budget
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr p)
  have gap : price x < (2/3)*budget x → Dichotomy x :=
    fun less => ⟨by linarith only [less,positive],fun _ => .inr less⟩
  rcases last with ⟨e,y⟩|⟨e,y⟩
  · rcases qcases with rfl|large
    · have same : price x = budget x := by
        rw [bd,price_last e y,pow_succ (2:ℝ) r]
        have root : (27:ℝ)^alpha = 8 := by
          rw [show (27:ℝ) = 3^3 by norm_num,root_three]; norm_num
        push_cast
        rw [root]
        ring
      refine ⟨same.le,fun _ => .inl ⟨same,r+2,by omega,?_⟩⟩
      rw [y,show r+2+2=r+1+3 by omega,pow_add 3 (r+1)]
      rfl
    · have size : (3:ℝ)^4 ≤ q := by exact_mod_cast (show 3^4 ≤ q from large)
      have c := mul_le_mul_of_nonneg_left (root_comparison size)
        (show 0 ≤ (2:ℝ)^r by positivity)
      apply gap
      rw [bd,price_last e y,pow_succ (2:ℝ) r]
      linarith only [c]
  · have size : (3:ℝ)^3 ≤ q := by exact_mod_cast (show 3^3 ≤ q by omega)
    have c := mul_le_mul_of_nonneg_left (root_comparison size)
      (show 0 ≤ (2:ℝ)^r by positivity)
    apply gap
    rw [bd,price_last e y]
    linarith only [c]

/-- The endpoint allowance after one step, including the factor $4/3$ on an even input. -/
noncomputable def debit (x : ℕ) : ℝ := (4/3:ℝ)^fall x * finishBudget (T x)

private theorem inequalities {x : ℕ} (p : 0 < x) (out : x%27 ≠ 26) (pre : x%27 ≠ 13) :
    debit x ≤ budget x ∧
    (Aligned x → (¬ InS (T x) ∧ Aligned (T x) ∧ debit x = budget x) ∨
      debit x < (2/3)*budget x) := by
  obtain ⟨_,he,ho,good⟩ := local_bound p out pre
  have fe (a : x%2=0) : fall x = 1 := by rw [fall,a]
  have fo (a : x%2=1) : fall x = 0 := by rw [fall,a]
  constructor
  · unfold debit finishBudget budget
    by_cases e : x%2=0
    · have b : 4*(finalPotential (T x):ℝ) ≤ 3*potential x+54 := by exact_mod_cast he e
      rw [fe e]
      linarith only [b]
    · have o : x%2=1 := by omega
      have b : (finalPotential (T x):ℝ) ≤ potential x := by exact_mod_cast ho o
      rw [fo o]
      linarith only [b]
  intro a
  rcases good a with ⟨m,s,e⟩|⟨even,b⟩
  · refine .inl ⟨m,s,?_⟩
    unfold debit finishBudget budget
    rcases e with ⟨even,eq⟩ | ⟨odd,eq⟩
    · have bb : 4*(finalPotential (T x):ℝ) = 3*potential x+54 := by exact_mod_cast eq
      rw [fe even]
      linarith only [bb]
    rw [fo odd,eq,pow_zero,one_mul]
  · right
    have bb : 2*(finalPotential (T x):ℝ) < (potential x:ℝ)+54 := by exact_mod_cast b
    unfold debit finishBudget budget
    rw [fe even]
    linarith only [bb]

private theorem inherit_cost {x : ℕ} (upper : debit x ≤ budget x)
    (good : Aligned x → (¬ InS (T x) ∧ Aligned (T x) ∧ debit x = budget x) ∨
      debit x < (2/3)*budget x)
    (u : price x ≤ debit x)
    (f : ¬ InS (T x) → Aligned (T x) → debit x = budget x →
      ExactCost x ∨ price x < (2/3)*budget x) : Dichotomy x := by
  refine ⟨u.trans upper,fun a => ?_⟩
  rcases good a with ⟨z,m,e⟩|e
  · exact f z m e
  · exact .inr (u.trans_lt e)

theorem cost_dichotomy (x : ℕ) (p : 0 < x) (pre : x%27 ≠ 13) : Dichotomy x := by
  by_cases self : x%27 = 26
  · exact last_cost self
  obtain ⟨upper,good⟩ := inequalities p self pre
  have positive : 0 < (4/3:ℝ)^fall x := by positivity
  by_cases hit : Stop (T x)
  · obtain ⟨cnt,arr⟩ := (counts x).1 hit
    have h : price x = (4/3:ℝ)^fall x * value (T x) := by rw [price,cnt,arr]
    have first : value (T x) ≤ finishBudget (T x) := by
      rcases hit with eq|mem
      · rw [eq,show finishBudget 1=0 by
          unfold finishBudget; rw [show finalPotential 1=54 by decide]; norm_num]
        exact value_one.le
      exact final_value mem (local_bound p self pre).1.2
    apply inherit_cost upper good (by rw [h,debit]; exact mul_le_mul_of_nonneg_left first positive.le)
    intro no _ eq
    have one := hit.resolve_right no
    right
    rw [← eq,h,debit,one,show finishBudget 1=0 by
      unfold finishBudget; rw [show finalPotential 1=54 by decide]; norm_num,mul_zero,mul_zero]
    exact mul_neg_of_pos_of_neg positive value_one
  obtain ⟨cnt,arr,lt⟩ := (counts x).2 hit p
  obtain ⟨less,split⟩ := cost_dichotomy (T x) (T_pos p) (local_bound p self pre).1.1
  have prod : price x = (4/3:ℝ)^fall x * price (T x) := by
    rw [price,cnt,pow_add,arr,price,mul_comm _ ((4/3:ℝ)^fall x),mul_assoc]
  have same : debit x = (4/3:ℝ)^fall x * budget (T x) := by
    have miss : T x%27 ≠ 20 := fun h => hit (.inr h)
    unfold debit finishBudget budget finalPotential terminal potential
    rw [ite_eq_right miss]
  apply inherit_cost upper good (by rw [prod,same]; exact mul_le_mul_of_nonneg_left less positive.le)
  intro _ a eq
  rcases split a with ⟨s,ex⟩|small
  · refine .inl ⟨?_,by rw [arr]; exact ex⟩
    rw [← eq,prod,same,s]
  · right
    rw [← eq,prod,same,mul_left_comm (2/3:ℝ)]
    exact mul_lt_mul_of_pos_left small positive
termination_by gap x

/-- The section bound for the transformed landing value after charging all falls. -/
noncomputable def capacity (x : ℕ) : ℝ :=
  16/9 * (3/4:ℝ)^count x * ((x:ℝ)-2)

theorem rescale_price (x : ℕ) :
    (3/4:ℝ)^count x * price x = value (landing x) := by
  rw [price,← mul_assoc,← mul_pow]
  norm_num

theorem rescale_budget {x : ℕ} (mem : InS x) :
    (3/4:ℝ)^count x * budget x = capacity x := by
  rw [budget,(on_section mem).1,capacity]
  push_cast
  ring

theorem capacity_pos {x : ℕ} (mem : InS x) : 0 < capacity x := by
  have bound : 20 ≤ (x:ℝ) := by exact_mod_cast inS_large mem
  have pos : 0 < (x:ℝ)-2 := by linarith
  unfold capacity
  positivity

/-- The sharp bound and the gap to the next possible height.
The equality alternative supplies the exact terminal power. -/
theorem landing_gap {x : ℕ} (mem : InS x) :
    value (landing x) ≤ capacity x ∧
    ((value (landing x) = capacity x ∧ ∃ a : ℕ, 2 ≤ a ∧ 4*landing x+1 = 3^(a+2)) ∨
     value (landing x) < (2/3)*capacity x) := by
  obtain ⟨_,good,pre⟩ := on_section mem
  obtain ⟨bound,gap⟩ := cost_dichotomy x (inS_pos mem) pre
  have pos : 0 < (3/4:ℝ)^count x := by positivity
  rw [← rescale_price,← rescale_budget mem]
  refine ⟨mul_le_mul_of_nonneg_left bound pos.le,?_⟩
  rcases gap good with ⟨eq,ex⟩ | lt
  · exact .inl ⟨by rw [eq],ex⟩
  rw [mul_left_comm (2/3:ℝ)]
  exact .inr (mul_lt_mul_of_pos_left lt pos)

/-- Version in terms of the shortcut count and a real power alone. -/
theorem landing_fall_bound {x : ℕ} (mem : InS x) :
    let e := WordGrowth.falls (gap x) x
    let Y := (4*(landing x:ℝ)+1)^alpha-4
    let U := (16/9:ℝ)*(3/4:ℝ)^e*((x:ℝ)-2)
    Y ≤ U ∧ (Y = U ∨ Y < (2/3)*U) := by
  obtain ⟨bound,gap⟩ := landing_gap mem
  have h : value (landing x) = capacity x ∨ value (landing x) < (2/3)*capacity x :=
    gap.imp_left And.left
  simpa [value,capacity,count] using And.intro bound h

end CollatzAnalysis
