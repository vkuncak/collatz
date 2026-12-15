import CollatzAnalysis.SmallGap

/-!
# Returning to 20 modulo 27 after checking the larger interval

Use the earlier account of a lap by cuts, one from each
return to the section. If $J\le32$, we already have one cut
below $2^{90}$. Now compare the numbers $A,B$ of cuts below
$2^{37}$ and $2^{42}$. The smaller threshold gives a stronger
bound on the climb after a cut. The second one makes cuts
beyond it almost negligible in the price estimate. No new
binary window trees are needed.

The argument is by contradiction. A large logarithm gap
requires enough small cuts. Those cuts keep the period
short enough for the next, larger gap bound.
-/

namespace CollatzAnalysis.DropVisits32

open Collatz Ledger Windows Gelfond FloorRank VisitPieces Lap

set_option maxRecDepth 4000

/-- Upper price in units of $1/(1000\cdot 2^{32})$. -/
def charge (e : Entry) : ℕ :=
  2 + 63*(if e.value < 2^42 then 1 else 0) + 2001*(if e.value < 2^37 then 1 else 0)

theorem upper {e : Entry} (big : 2^32 ≤ e.value) :
    payment e * (1000*2^32) ≤ (charge e:ℝ) := by
  have low : 2001*2^32 ≤ charge e*e.value := by
    simp only [charge]
    split <;> split <;> norm_num <;> omega
  have h := payment_bound (e:=e) (by omega)
  have b : (2001:ℝ)*2^32 ≤ charge e*(e.value:ℝ) := by exact_mod_cast low
  have pos : (0:ℝ)<e.value := by exact_mod_cast (show 0<e.value by omega)
  apply le_of_mul_le_mul_right _ pos
  linarith only [h,b]

theorem prices {r : List Entry} (big : ∀ e ∈ r, 2^32 ≤ e.value) :
    (r.map payment).sum * (1000*2^32) ≤
      (2:ℝ)*r.length + 63*below (2^42) r + 2001*below (2^37) r := by
  induction r with
  | nil => simp [below]
  | cons e r ih =>
    have a := upper (big e List.mem_cons_self)
    have b := ih (fun f m => big f (List.mem_cons_of_mem _ m))
    rw [List.map_cons,List.sum_cons,add_mul,List.length_cons,below_cons,below_cons]
    unfold charge at a
    push_cast at a b ⊢
    linarith only [a,b]

theorem ranges {P O : ℕ} (gap : 0 < Lam P O) :
    (P < 10439860591 → 400 < Lam P O * (1000*2^32)) ∧
    (P < 630138897 → 7000 < Lam P O * (1000*2^32)) ∧
    (P < 272500658 → 22000 < Lam P O * (1000*2^32)) ∧
    (P < 17087915 → 270000 < Lam P O * (1000*2^32)) := by
  have c1 : Farey.check 630138897 397573379 9809721694 6189245291 10439860591
      (400/(1000*2^32)) := by decide +kernel
  have c2 : Farey.check 272500658 171928773 357638239 225644606 630138897
      (7000/(1000*2^32)) := by decide +kernel
  have c3 : Farey.check 187363077 118212940 85137581 53715833 272500658
      (22000/(1000*2^32)) := by decide +kernel
  have c4 : Farey.check 301994 190537 16785921 10590737 17087915
      (270000/(1000*2^32)) := by decide +kernel
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<1000*2^32)).mp
    simpa using Farey.lower c1 gap h
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<1000*2^32)).mp
    simpa using Farey.lower c2 gap h
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<1000*2^32)).mp
    simpa using Farey.lower c3 gap h
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<1000*2^32)).mp
    simpa using Farey.lower c4 gap h

theorem short {P O J b p n : ℕ} {r : List Entry}
    (a : Account P O J r (2^32)) (few : J ≤ 32)
    (many : b < below (2^(n+1)) r) (room : FitsRange 32 p b 0 (n+2)) : P < p := by
  apply a.below_period few le_rfl (by positivity) _ many room
  intro e m small
  exact basic_control (a.good e m).2.2.1 small

theorem impossible {P O J : ℕ} {r : List Entry}
    (a : Account P O J r (2^32)) (few : J ≤ 32) : False := by
  have init : P < 10439860591 :=
    short (n:=89) a few (a.reduction (by omega)).2 (by norm_num [FitsRange,rate])
  have upper := prices (r:=r) (fun e m => (a.good e m).1)
  rw [a.size] at upper
  have cost := (mul_lt_mul_of_pos_right a.price (by norm_num : (0:ℝ)<1000*2^32)).trans_le upper
  have l : (J:ℝ) ≤ 32 := by exact_mod_cast few
  have cap (T : ℕ) : (below T r:ℝ) ≤ 32 := by
    have h := below_le T r
    rw [a.size] at h
    exact_mod_cast h.trans few
  obtain ⟨f,g,h,k⟩ := ranges a.gap
  have p1 : P < 630138897 := by
    by_cases one : 0 < below (2^37) r
    · exact short (n:=36) a few one (by norm_num [FitsRange,rate])
    have two : 1 < below (2^42) r := by
      by_contra! small
      have v : (below (2^42) r:ℝ) ≤ 1 := by exact_mod_cast small
      have z : (below (2^37) r:ℝ) ≤ 0 := by exact_mod_cast Nat.le_of_not_gt one
      linarith only [cost,l,v,z,f init]
    exact short (n:=41) a few two (by norm_num [FitsRange,rate])
  have three : 2 < below (2^37) r := by
    by_contra! small
    have z : (below (2^37) r:ℝ) ≤ 2 := by exact_mod_cast small
    linarith only [cost,l,z,cap (2^42),g p1]
  have p2 : P < 272500658 := short (n:=36) a few three (by norm_num [FitsRange,rate])
  have ten : 9 < below (2^37) r := by
    by_contra! small
    have z : (below (2^37) r:ℝ) ≤ 9 := by exact_mod_cast small
    linarith only [cost,l,z,cap (2^42),h p2]
  have p3 : P < 17087915 := short (n:=36) a few ten (by norm_num [FitsRange,rate])
  linarith only [cost,l,cap (2^42),cap (2^37),k p3]

theorem visits : LapPeriod.AtMinimum (2^32) 33 := by
  intro x P c low
  by_contra! bad
  obtain ⟨r,a⟩ := account_at c (by decide) low (by omega)
  exact impossible a (by omega)

end CollatzAnalysis.DropVisits32
