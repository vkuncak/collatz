import Collatz.WindowPlan
import CollatzAnalysis.BasicAccount

/-!
# Pricing a climb inside a partly used table

Suppose we start at row $i$, looking at a climb $j$ visits
later. We take as many windows as possible while the visit
count ensures we are still before that climb. The last row
$u$ reached has $v$ visits left with $u+v=i+j$.

If the budget is $B_u+2000\le a k^u+C$, the elementary estimate
on the remaining distance gives
$$
         1000r+2000 \le a k^{i+j}+C k^v.
$$
Only early rows need the term in $C$. In those rows the distance
left is at most the window cap. This argument makes the additive
allowance independent of the number of rows in the table.
-/

namespace CollatzAnalysis.Lap

open Collatz Windows Ledger

theorem cost_at_row {p : Plan} {a C u : ℕ} (price : p.Priced a C)
    (room : u<p.rows+p.cap) :
    ((p.budget u+2000:ℕ):ℝ)/1000 ≤ a/1000*rate^u +
      (if u<p.rows then (C:ℝ)/1000 else 0) := by
  have e := price u room
  have h : ((p.budget u:ℝ)+2000)*200^u ≤ (a:ℝ)*317^u +
      (if u<p.rows then (C:ℝ)*200^u else 0) := by
    split at e <;> split <;> first | exact_mod_cast e | omega
  rw [rate,div_pow,← mul_div_assoc]
  push_cast
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  split at h <;> split <;> first | linarith only [h] | omega

theorem control_of_plan {p : Plan} {x i a C : ℕ} {A : ℝ} (ready : p.Ready)
    (ok : p.Tested) (price : p.Priced a C) (limit : C/1000*rate^p.cap ≤ A)
    (room : i<p.rows+p.cap) (l : Large x) (again : Recurrent x)
    (start : Bound x (p.budget i)) :
    Controls x A (a/1000*rate^i) := by
  intro e j good path
  obtain ⟨u,v,eq,space,short,b⟩ := Plan.finish ready ok good room l again start path
  have rp := rate_pos
  have r := from_powers b
  have h := cost_at_row price space
  have bound := r.trans (mul_le_mul_of_nonneg_right h (pow_pos rp v).le)
  rw [add_mul,mul_assoc,← pow_add,eq,pow_add,← mul_assoc] at bound
  have budget : (if u<p.rows then (C:ℝ)/1000 else 0)*rate^v ≤ A := by
    split
    · rename_i early
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rate_one (short early))
        (by positivity)).trans limit
    · rw [zero_mul]
      exact le_trans (by positivity) limit
  linarith only [bound,budget]

end CollatzAnalysis.Lap
