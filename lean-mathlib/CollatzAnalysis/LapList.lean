import Collatz.ReturnTrace
import CollatzAnalysis.ShortLap

/-!
# One list for the two estimates on a cycle

Each entry records a value $w$ on a section and the number $r$
of loop steps there. In the same cyclic order we need
$$
  P\log 2-O\log 3 < \sum \frac{2}{w-1},\qquad
  (83/317)P < 2J+\sum r.
$$
The first inequality forces small values when the difference of
the two logarithms is large. The second forces long climbs when
the period is large and the visit count $J$ is small. We will
use the former to put restrictions on the latter.
-/

namespace CollatzAnalysis.Lap

open Collatz Ledger VisitPieces Gelfond FloorRank Windows

/-- Only the value at the cut enters the correction estimate. -/
noncomputable def payment (e : Entry) : ℝ := 2/((e.value:ℝ)-1)

/-- Both the elementary climb bound and the optional finite
window bound apply at this cut. -/
def Usable (M : ℕ) (e : Entry) : Prop :=
  M≤e.value ∧ e.valid ∧ Large e.value ∧ Recurrent e.value

theorem list_to_visit {x t M : ℕ} (l : Large x) (again : Recurrent x) (ht : 0<t)
    (last : InS (walk t x)) (low : ∀ i, M≤walk i x) :
    ∃ rows : List Entry, Trace x rows (walk t x) ∧ (∀ e ∈ rows, Usable M e) ∧
      rows.length=arrivals t x ∧ (rows.map Entry.loops).sum=selfSteps t x ∧
      charge t x < (rows.map payment).sum := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    obtain ⟨u,h,le,hit,early⟩ := Anchor.first_stop ht last
    obtain ⟨i,lt,none,paid⟩ := cut (x:=x) (l 0).2 h early
      (fun n _ => by have a := (l n).1; omega)
    let row : Entry := ⟨walk i x,selfSteps u x⟩
    obtain ⟨pre,post,ok⟩ := Ledger.record lt hit early none
    have good : Usable M row := ⟨low i,ok,l.after i,again.after i⟩
    have cost : charge u x < payment row := paid
    have vis := Anchor.one_visit h hit early
    rcases Nat.eq_or_lt_of_le le with rfl|short
    · refine ⟨[row],.cons pre post (.nil _),?_,?_,?_,?_⟩
      · simpa using good
      · simp [vis]
      · simp [row]
      · simpa using cost
    let d := t-u
    have dt : u+d=t := by unfold d; omega
    have w (n : ℕ) : walk n (walk u x)=walk (u+n) x := (orbit_add T _ _ _).symm
    obtain ⟨r,trace,usable,len,count,price⟩ :=
      ih d (by omega) (l.after u) (again.after u) (by omega)
        (by rw [w,dt]; exact last) (fun n => by rw [w]; exact low _)
    refine ⟨row::r,?_,?_,?_,?_,?_⟩
    · rw [← dt,← w]
      exact .cons pre post trace
    · intro e mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact good
      · exact usable e m
    · rw [List.length_cons,len,← dt,arrivals_add,vis,Nat.add_comm 1]
    · rw [List.map_cons,List.sum_cons,count,← dt,Anchor.self_add]
    · rw [List.map_cons,List.sum_cons,← dt,charge_add]
      exact add_lt_add cost price

/-!
## The coefficient for the period

If $P/O\ge317/200$ the gap is at least
$(317\log 2-200\log 3)/200>1/40000$, even with only one odd
input. At minimum $2^{71}$ this already contradicts the
correction estimate for at most 97 visits. More generally
$80000J+1<M$ suffices at minimum $M$.
-/

theorem count_ratio_at {x P M : ℕ} (c : MinCycle x P) (floor : M≤x)
    (few : 80000*arrivals P x+1<M) : 200*P < 317*oddCount P x := by
  have small := lap c (by omega : 1<M) floor
  have j : 80000*(arrivals P x:ℝ)+1<M := by exact_mod_cast few
  have z : (0:ℝ)<(M:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<M by omega))
  have cert : Farey.check 317 200 84 53 401 (1/200) := by decide +kernel
  have h := (Farey.edges cert).2
  have o : (1:ℝ) ≤ oddCount P x := by
    have a := c.counts.1
    exact_mod_cast (show 1 ≤ oddCount P x by omega)
  by_contra! bad
  have d : (317:ℝ)*oddCount P x≤200*P := by exact_mod_cast bad
  have a := mul_le_mul_of_nonneg_right d (Real.log_pos (show (1:ℝ)<2 by norm_num)).le
  have b := mul_lt_mul_of_pos_right h (by linarith only [o] : 0<(oddCount P x:ℝ))
  unfold Lam at b
  push_cast at b
  have gap : 1/40000<Lam P (oddCount P x) := by
    unfold Lam
    linarith only [a,b,o]
  linarith only [j,mul_lt_mul_of_pos_right gap z,small]

theorem count_ratio {x P : ℕ} (c : MinCycle x P) (floor : 2^71≤x)
    (few : arrivals P x≤97) : 200*P < 317*oddCount P x :=
  count_ratio_at c floor (by omega)

/-- The two estimates now refer to exactly the same list. -/
structure Account (P O J : ℕ) (rows : List Entry) (M : ℕ := 2^71) : Prop where
  base : 2048≤M
  trace : ∃ y, Trace y rows y
  good : ∀ e ∈ rows, Usable M e
  size : rows.length=J
  gap : 0<Lam P O
  price : Lam P O < (rows.map payment).sum
  period : (83/317:ℝ)*P < 2*J + ((rows.map Entry.loops).sum:ℝ)
  odd : P<2*O
  subset : O≤P

theorem account_at {x P M : ℕ} (c : MinCycle x P) (base : 2048≤M) (floor : M≤x)
    (few : 80000*arrivals P x+1<M) :
    ∃ rows, Account P (oddCount P x) (arrivals P x) rows M := by
  have a := c.big
  have cyc : NontrivialCycle x := ⟨by omega,⟨P,c.pos,c.loop⟩,by omega,by omega⟩
  obtain ⟨u,_,hit⟩ := cycle_hits_20 cyc
  obtain ⟨e,o,v,r⟩ := Anchor.rotate c.loop u
  have low (i : ℕ) : M≤walk i (walk u x) := by
    have w : walk i (walk u x)=walk (u+i) x := (orbit_add T _ _ _).symm
    rw [w]
    exact floor.trans (c.lower _)
  obtain ⟨high,again⟩ := on_cycle c.pos e (fun i => by have := low i; omega)
  obtain ⟨rows,t,good,len,count,paid⟩ :=
    list_to_visit high again c.pos (by rw [e]; exact hit) low
  rw [e] at t
  rw [closed e,o] at paid
  rw [v] at len
  rw [r] at count
  have ratio := count_ratio_at c floor few
  have sub := WordGrowth.split_count P x
  refine ⟨rows,base,⟨_,t⟩,good,len,(CyclePair.positive c).2,paid,?_,by omega,by omega⟩
  have m := (visit_balance P x).1
  rw [c.loop] at m
  have n : 83*P < 317*(2*arrivals P x+selfSteps P x) := by omega
  rw [count,div_mul_eq_mul_div,div_lt_iff₀ (by norm_num),mul_comm _ (317:ℝ)]
  exact_mod_cast n

theorem account {x P : ℕ} (c : MinCycle x P) (floor : 2^71≤x)
    (few : arrivals P x≤97) :
    ∃ rows, Account P (oddCount P x) (arrivals P x) rows :=
  account_at c (by decide) floor (by omega)

theorem Account.nonempty {P O J M : ℕ} {rows : List Entry} (a : Account P O J rows M) :
    rows ≠ [] := by
  have h := a.gap.trans a.price
  intro e
  simp [e] at h

end CollatzAnalysis.Lap
