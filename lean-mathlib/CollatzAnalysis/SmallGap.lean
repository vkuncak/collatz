import Collatz.SmallPlan
import Collatz.PeriodTransfer
import CollatzAnalysis.PlanPrice

/-!
# A smaller bound with the local interval proof

Let $M=2^{22}$. At this scale the gap between the logarithms
has a useful feature. For $P<17087915$ we have $M\Lambda>0.27$.
For $P<301994$ this jumps to more than 15. At $P<125743$
the lower bound is already more than 45. Thus three bounds
will suffice for $J\le22$.

Use just one threshold, $T=168M$. A recorded cut at least
this large costs less than $0.012$ after multiplying by $M$.
The other cuts cost at most $2.001$. For at most 22 visits
the first comparison will force at least one small cut, the
second at least eight, and the third more than 22.
-/

namespace CollatzAnalysis.Lap

open Collatz Ledger Windows Gelfond FloorRank VisitPieces

set_option maxRecDepth 4000

def smallCut : ℕ := 21*2^25

theorem small_prices {r : List Entry} (high : ∀ e ∈ r, 2^22≤e.value) :
    (r.map payment).sum*2^22 ≤
      (12/1000:ℝ)*r.length + (2001/1000:ℝ)*below smallCut r := by
  induction r with
  | nil => simp [below]
  | cons e r ih =>
    have big := high e List.mem_cons_self
    have b := payment_bound (e:=e) (by omega)
    have h := ih (fun f mem => high f (List.mem_cons_of_mem _ mem))
    have p : 0≤payment e := by
      have v : (2:ℝ)^22≤e.value := by exact_mod_cast big
      exact div_nonneg (by norm_num) (by linarith only [v])
    rw [List.map_cons,List.sum_cons,add_mul,below_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,Nat.cast_add]
    by_cases d : e.value<smallCut
    · rw [ite_eq_left d,Nat.cast_one]
      have v : (2:ℝ)^22≤e.value := by exact_mod_cast big
      linarith only [b,h,mul_le_mul_of_nonneg_left v p]
    · rw [ite_eq_right d,Nat.cast_zero]
      have v : (168:ℝ)*2^22≤e.value := by
        exact_mod_cast (show 168*2^22≤e.value by unfold smallCut at d; omega)
      linarith only [b,h,mul_le_mul_of_nonneg_left v p]

theorem small_ranges {P O : ℕ} (gap : 0<Lam P O) :
    (P<17087915 → 27/(100*2^22)<Lam P O) ∧
    (P<301994 → 15/2^22<Lam P O) ∧ (P<125743 → 45/2^22<Lam P O) := by
  have c1 : Farey.check 301994 190537 16785921 10590737 17087915 (27/(100*2^22)) :=
    by decide +kernel
  have c2 : Farey.check 125743 79335 176251 111202 301994 (15/2^22) := by decide +kernel
  have c3 : Farey.check 75235 47468 50508 31867 125743 (45/2^22) := by decide +kernel
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · simpa using Farey.lower c1 gap h
  · simpa using Farey.lower c2 gap h
  · simpa using Farey.lower c3 gap h

/-!
## The arithmetic needed from a climb bound

Assume $J\le n$. With at least $b+1$ small cuts, the index of
the largest power is at most $n-b$. This is where the earlier
ordered list argument is used.
-/

def FitsRange (n p b : ℕ) (A D : ℝ) : Prop :=
  2*(n:ℝ)+n*(A+D)+D/(117/200)*rate^(n-b) ≤ 83/317*p

/-- The passage from counted cuts to an upper bound on the period
uses only the account, so the starting threshold can be arbitrary. -/
theorem Account.below_period {P O J n p b T M : ℕ} {A D : ℝ} {r : List Entry}
    (a : Account P O J r M) (few : J≤n) (pa : 0≤A) (pd : 0≤D)
    (cost : ∀ e ∈ r, e.value<T → Controls e.value A D)
    (many : b<below T r) (room : FitsRange n p b A D) : P<p := by
  have start := a.total pd cost (by omega)
  have size := below_le T r
  rw [a.size] at size
  have lim : rate^(1+(J-below T r))≤rate^(n-b) := pow_le_pow_right₀ rate_one (by omega)
  have c := mul_le_mul_of_nonneg_left lim (show 0≤D/(117/200) by positivity)
  have h : (J:ℝ)≤n := by exact_mod_cast few
  have d := mul_le_mul_of_nonneg_right h (show 0≤A+D by positivity)
  unfold FitsRange at room
  have l : (P:ℝ)<p := by linarith only [start,c,h,d,room]
  exact_mod_cast l

theorem small_test {n : ℕ} {A D : ℝ} (le : n≤22) (pa : 0≤A) (pd : 0≤D)
    (rule : ∀ m, Large m → Recurrent m → m<smallCut → Controls m A D)
    (first : FitsRange n 301994 0 A D) (second : FitsRange n 125743 7 A D) :
    LapPeriod.AtMinimum (2^22) (n+1) := by
  intro x P c low
  by_contra! bad
  have few : arrivals P x≤n := by omega
  have j := few.trans le
  obtain ⟨r,a⟩ := account_at c (by decide) low (by omega)
  have y := (a.reduction (by omega)).2
  have init : P<17087915 := by
    apply a.below_period (b:=0) j (A:=0) (D:=92) le_rfl (by norm_num) _ y
      (by norm_num [FitsRange,rate])
    intro e m small
    have h := basic_control (n:=90) (a.good e m).2.2.1 (by omega)
    norm_num at h
    exact h
  have bound := small_prices (r:=r) (fun e m => (a.good e m).1)
  rw [a.size] at bound
  have cost := (mul_lt_mul_of_pos_right a.price (by norm_num : (0:ℝ)<2^22)).trans_le bound
  have maxCount : (arrivals P x:ℝ)≤22 := by exact_mod_cast j
  obtain ⟨f,g,h⟩ := small_ranges a.gap
  have active : ∀ e ∈ r, e.value<smallCut → Controls e.value A D :=
    fun e m => rule _ (a.good e m).2.2.1 (a.good e m).2.2.2
  have one : 0<below smallCut r := by
    by_contra! empty
    have z : (below smallCut r:ℝ)≤0 := by exact_mod_cast empty
    linarith only [cost,z,maxCount,f init]
  have p1 := a.below_period few pa pd active one first
  have eight : 7<below smallCut r := by
    by_contra! small
    have z : (below smallCut r:ℝ)≤7 := by exact_mod_cast small
    linarith only [cost,z,maxCount,g p1]
  have p2 := a.below_period few pa pd active eight second
  have m := below_le smallCut r
  rw [a.size] at m
  have z : (below smallCut r:ℝ)≤22 := by exact_mod_cast m.trans j
  linarith only [cost,z,maxCount,h p2]

/-!
## Two prices for the same threshold

The starting budget 26400 gives $D=28.4$ directly. This
suffices to exclude all counts through 16. With the table
the extra cost is at most $30k^6<500$ and the coefficient
is $1.55$. We state the second implication separately from
the native computation which discharges its premise.
-/

theorem local17 : LapPeriod.AtMinimum (2^22) 17 := by
  refine small_test (n:=16) (A:=0) (D:=284/10) (by decide) le_rfl (by norm_num) ?_
    (by norm_num [FitsRange,rate]) (by norm_num [FitsRange,rate])
  intro m high _ small e j ok path
  have b : Bound m (26400:ℕ) := Small.begin_at small
  have h := from_powers (Entry.later ok high b path)
  push_cast at h
  linarith only [h]

theorem local23 (checks : Small.plan.Tested) : LapPeriod.AtMinimum (2^22) 23 := by
  refine small_test (n:=22) (A:=500) (D:=1550/1000) (by decide) (by norm_num) (by norm_num) ?_
    (by norm_num [FitsRange,rate]) (by norm_num [FitsRange,rate])
  intro m high again small
  have u : ((30000:ℕ):ℝ)/1000*rate^Small.plan.cap≤500 := by norm_num [Small.plan,rate]
  have h := control_of_plan (i:=0) Small.ready checks Small.priced u (by decide)
    high again (Small.begin_at small)
  simpa using h

end CollatzAnalysis.Lap
