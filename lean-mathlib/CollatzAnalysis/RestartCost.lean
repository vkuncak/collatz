import CollatzAnalysis.VisitPrice
import Collatz.PeriodTransfer

/-!
# What do the finite windows buy us?

The preceding theorem gives 90 visits with no tree calculation.
Here we explain the additional hypothesis for 96. A window may
restart at a point strictly between two visits. The count of
visits up to that point is known exactly even when the elapsed
time is unknown.

Write $a$ for the new coefficient in thousandths. For a cut at
level $i$, assume the restart comes no later than row 23 and its
initial offset $d$ is at most $i$. If the restart is after $s$
visits, its new budget must satisfy
$$
                    B+2000<a(317/200)^{d+s}.
$$
This gives the rule with $D=a/1000$. A climb within 23 visits
can be treated with the elementary bound alone.
-/

namespace CollatzAnalysis.Lap

open Collatz Ledger Windows FloorRank VisitPieces

set_option maxRecDepth 4000

def Restart (a m i : ℕ) : Prop :=
  ∃ d t I B : ℕ, d ≤ i ∧ I≤23 ∧ d+arrivals t m=I ∧
    Bound (walk t m) B ∧ (B+2000)*200^I<a*317^I

theorem start_small {m i : ℕ} (hi : i≤4) (small : m<threshold i) :
    Bound m (88000:ℕ) := by
  have table : ∀ t : Fin 5, threshold t≤19*2^(71+15) := by decide +kernel
  exact cut_bound (s:=15) (lt_of_lt_of_le small (table ⟨i,by omega⟩)) (by decide)

theorem restart_rule {a : ℕ}
    (windows : ∀ (m i : ℕ), i≤4 → Large m → Recurrent m → m<threshold i → Restart a m i) :
    Rule (a/1000) := by
  intro m i hi l again small e j ok path
  have rp := rate_pos
  by_cases early : j≤23
  · have first := from_powers (Entry.later ok l (start_small hi small) path)
    push_cast at first
    have lim : (90:ℝ)*rate^j ≤ 10^7 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rate_one early)
        (by norm_num : (0:ℝ)≤90)).trans ?_
      norm_num [rate]
    have g : (0:ℝ) ≤ a/1000*rate^i*rate^j := by positivity
    linarith only [lim,g,first]
  obtain ⟨d,t,I,B,off,stop,idx,b,h⟩ := windows m i hi l again small
  have v := from_powers (Entry.restarted ok l path (t:=t) (by omega) idx b h).le
  rw [pow_add,← mul_assoc] at v
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rate_one off)
      (show (0:ℝ)≤a/1000 by positivity)) (pow_pos rp j).le
  linarith only [v,w]

/-!
## The twelve-row calculation

The four earlier budgets cover the five thresholds. For the
last threshold use row three. We may use its smaller offset
since the general summation allows any $d\le i$.
-/

theorem original_rule (remaining : Windows.Remaining) : Rule (4700/1000) := by
  have r : Rule ((4700:ℕ)/ (1000:ℝ)) := by
    apply restart_rule
    intro m i hi l again small
    let d := min i 3
    have h : d<4 := by unfold d; omega
    have table : ∀ t : Fin 5, threshold t≤19*2^(71+shift (min t.val 3)) := by decide +kernel
    have b := start_level h (lt_of_lt_of_le small (table ⟨i,by omega⟩))
    obtain ⟨t,I,_,cap,eq,bound,price⟩ := restart (complete remaining) (by omega) l again b
    exact ⟨d,t,I,_,Nat.min_le_left _ _,by omega,eq,bound,price⟩
  exact_mod_cast r

/-- The large trees are explicit hypotheses, separate from
the lower bound on the minimum. -/
theorem ninety_six {x P : ℕ} (c : MinCycle x P) (floor : 2^71≤x)
    (remaining : Windows.Remaining) : 96≤arrivals P x := by
  have f : Fits 95 (4700/1000) :=
    ⟨by decide,by norm_num,by norm_num,by norm_num [rate]⟩
  exact Lap.visits c floor (original_rule remaining) f

/-!
## Applying the result to the three evaluators

The only extra premise for the first theorem is convergence
below $2^{71}$. The second also takes the remainder of the
finite computation as an explicit premise. Each conclusion
includes the bound for positive cycles of the index map.
-/

theorem periods90 (verified : LapPeriod.Below (2^71)) : LapPeriod.Periods 90 :=
  LapPeriod.transfer (by decide) verified (fun c h => ninety c h)

theorem periods96 (verified : LapPeriod.Below (2^71)) (remaining : Windows.Remaining) :
    LapPeriod.Periods 96 :=
  LapPeriod.transfer (by decide) verified (fun c h => ninety_six c h remaining)

end CollatzAnalysis.Lap
