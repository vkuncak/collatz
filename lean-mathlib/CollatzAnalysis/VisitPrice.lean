import CollatzAnalysis.CutPrices

/-!
# A common test for several bounds on the number of visits

Let $k=317/200$. At level $i$ a cut below the threshold lets us
bound the number of loop steps $j$ visits later by
$10^7+Dk^{i+j}$. The first term covers a fixed number of early
visits. The coefficient $D$ measures how much the windows save
over elementary growth.

Suppose $J\le97$ and $Dk^J\le 499\cdot10^{17}$. If at least
$b+1+i$ cuts are small at some level $i$, then in the sum over
the cycle the largest exponent is at most $J-b$. This gives
an upper bound on the period. Conversely, if the period is too
large for this, the four counts are all small and we get an
upper bound on $2^{71}\Lambda$. A sequence of comparisons
between the two logarithms rules out both possibilities.
-/

namespace CollatzAnalysis.Lap

open Collatz Ledger Windows Gelfond FloorRank VisitPieces

set_option maxRecDepth 4000

/-- This is the interface between the local climb bounds and
the rest of the argument. -/
def Rule (D : ℝ) : Prop :=
  ∀ (m i : ℕ), i≤4 → Large m → Recurrent m → m<threshold i →
    Controls m (10^7) (D*rate^i)

structure Fits (J : ℕ) (D : ℝ) : Prop where
  few : J ≤ 97
  low : 0 ≤ D
  high : D ≤ 75
  power : D*rate^J ≤ 499*10^17

/-- A purely numerical comparison. We allow an offset $h$ for
the very first reduction, where we have just one cut at level
four. All further uses have $h=0$. -/
def Enough (p b h : ℕ) : Prop :=
  ((83/317:ℝ)*p-10^12)*(117/200)*rate^b ≥ 499*10^17*rate^h

theorem Account.improve {P O J p b i h : ℕ} {r : List Entry} {D : ℝ}
    (a : Account P O J r) (cost : Rule D) (fit : Fits J D) (lev : i≤4)
    (hit : 0<below (threshold i) r) (many : i+1+b ≤ below (threshold i) r+h)
    (room : Enough p b h) : P<p := by
  have rp := rate_pos
  have d := fit.low
  have pos : 0≤D*rate^i := by positivity
  have start := a.total pos
    (fun e mem lt => cost e.value i lev (a.good e mem).2.2.1 (a.good e mem).2.2.2 lt) hit
  let n := 1+(J-below (threshold i) r)
  have s := below_le (threshold i) r
  rw [a.size] at s
  have exp : i+n+b≤J+h := by unfold n; omega
  have total : D*rate^i*rate^n*rate^b ≤ 499*10^17*rate^h := by
    rw [mul_assoc D,← pow_add,mul_assoc D,← pow_add]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rate_one exp) d).trans ?_
    rw [pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right fit.power (by positivity)
  have small : D*rate^i≤500 := by
    refine (mul_le_mul fit.high (pow_le_pow_right₀ rate_one lev)
      (by positivity) (by norm_num)).trans ?_
    norm_num [rate]
  have count : (J:ℝ)≤97 := by exact_mod_cast fit.few
  have overhead : (2:ℝ)*J + J*(10^7+D*rate^i) ≤ 10^12 := by
    have f := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) J)
    linarith only [f,count]
  have limit : ((83/317:ℝ)*P-10^12)*(117/200) < D*rate^i*rate^n := by
    unfold n
    linarith only [start,overhead]
  have cmp := (mul_lt_mul_of_pos_right limit (pow_pos rp b)).trans_le total
  by_contra! bad
  have pp : (p:ℝ)≤P := by exact_mod_cast bad
  have imp : ((83/317:ℝ)*p-10^12)*(117/200) ≤ ((83/317:ℝ)*P-10^12)*(117/200) := by
    linarith only [pp]
  exact (not_lt_of_ge room) ((mul_le_mul_of_nonneg_right imp (pow_pos rp b).le).trans_lt cmp)

theorem Account.exchange {P O J p b : ℕ} {r : List Entry} {D : ℝ}
    (a : Account P O J r) (cost : Rule D) (fit : Fits J D)
    (high : 203068+2000978*(b:ℝ)≤Lam P O*(1000000*2^71))
    (room : Enough p b 0) : P<p := by
  by_contra bad
  apply (not_lt_of_ge high)
  apply a.price_limit fit.few
  intro i hi
  by_contra! many
  apply bad
  exact a.improve (i:=i) cost fit (by omega) (by omega) (by omega) room

/-!
## Closing the ranges

After the first reduction it suffices to use counts with
$b=0,3,9$. At the last of these the new bound on the period
already jumps over a row of the previous calculation. The
final gap would require more payment than all 97 cuts combined.
-/

theorem Account.impossible {P O J : ℕ} {r : List Entry} {D : ℝ}
    (a : Account P O J r) (cost : Rule D) (fit : Fits J D) : False := by
  have hit : 0<below (threshold 4) r := (a.reduction fit.few).2
  have p1 : P<12587715785705330118969 :=
    a.improve (i:=4) (b:=0) (h:=4) cost fit le_rfl hit (by omega)
      (by norm_num [Enough,rate])
  have d1 := Farey.first a.gap p1
  have p2 : P<325919355854421968365 :=
    a.exchange (b:=0) cost fit (by push_cast; linarith only [d1]) (by norm_num [Enough,rate])
  have d2 := Farey.second a.gap p2
  have p3 : P<123139092617126647266 :=
    a.exchange (b:=3) cost fit (by push_cast; linarith only [d2]) (by norm_num [Enough,rate])
  have d3 := Farey.third a.gap p3
  have p4 : P<7354673373747273033 :=
    a.exchange (b:=9) cost fit (by push_cast; linarith only [d3]) (by norm_num [Enough,rate])
  have d4 := Farey.last a.gap p4
  have paid := pay_at_least (m:=2^71) (r:=r) (by decide) (fun e m => (a.good e m).1)
  rw [a.size] at paid
  have j : (J:ℝ) ≤ 97 := by exact_mod_cast fit.few
  have bad := (mul_lt_mul_of_pos_right a.price
    (by positivity : (0:ℝ)<((2^71:ℕ):ℝ))).trans_le paid
  push_cast at bad
  linarith only [bad,d4,j]

theorem visits {x P n : ℕ} {D : ℝ} (c : MinCycle x P) (floor : 2^71≤x)
    (cost : Rule D) (fit : Fits n D) : n+1≤arrivals P x := by
  by_contra! bad
  have le : arrivals P x≤n := by omega
  have f : Fits (arrivals P x) D :=
    ⟨le.trans fit.few,fit.low,fit.high,
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rate_one le) fit.low).trans fit.power⟩
  obtain ⟨r,a⟩ := account c floor f.few
  exact a.impossible cost f

/-!
## Ninety visits with no binary search

The original growth rule gives $D=75$. The lowest threshold
fits a budget of 73000, including the residue height allowance.
The remaining four thresholds fit 88000. Already
$75k>90$ covers these larger starting budgets. In this case
the extra $10^7$ term is unnecessary.
-/

theorem elementary : Rule 75 := by
  intro m i hi high _ small e j ok path
  have rp := rate_pos
  by_cases z : i=0
  · subst i
    have size : m<19*2^(71+0) := lt_of_lt_of_le small (by decide)
    have b := cut_bound (B:=73000) size (by decide)
    have h := from_powers (Entry.later ok high b path)
    push_cast at h
    rw [pow_zero,mul_one]
    linarith only [h]
  have size : m<19*2^(71+15) := by
    have table : ∀ t : Fin 5, threshold t≤19*2^(71+15) := by decide +kernel
    exact lt_of_lt_of_le small (table ⟨i,by omega⟩)
  have b := cut_bound (B:=88000) size (by decide)
  have h := from_powers (Entry.later ok high b path)
  push_cast at h
  have u : 90≤75*rate^i := by
    have v := pow_le_pow_right₀ rate_one (show 1 ≤ i by omega)
    rw [pow_one] at v
    have a : 90≤75*rate := by norm_num [rate]
    linarith only [a,v]
  have w := mul_le_mul_of_nonneg_right u (pow_pos rp j).le
  linarith only [h,w]

/-- No tree results, coverage assertion, or external estimate
on logarithms is assumed in this implication. -/
theorem ninety {x P : ℕ} (c : MinCycle x P) (floor : 2^71≤x) :
    90≤arrivals P x := by
  have f : Fits 89 75 := ⟨by decide,by norm_num,le_rfl,by norm_num [rate]⟩
  exact Lap.visits c floor elementary f

end CollatzAnalysis.Lap
