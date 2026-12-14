import CollatzAnalysis.LogCut
import CollatzAnalysis.Farey
import CollatzAnalysis.CyclePair

/-!
# A short cycle would need many visits

We count three things on the shortcut cycle, its length $P$,
the number $O$ of odd inputs and the number $J$ of visits to
$20\bmod27$. If all values are at least $M>1$ then
$$
 (M-1)(P\ln2-O\ln3)<2J.
$$
Every positive difference of the two logarithms has a useful
lower bound when $P$ is bounded. This leads to very large
lower bounds on $J$ for hypothetical cycles of limited length.
It leaves the question of arbitrarily large periods open.
-/

namespace CollatzAnalysis.Lap

open Collatz VisitPieces Gelfond FloorRank

theorem to_visit {x t M : ℕ} (unit : x%3≠0) (ht : 0<t) (last : InS (walk t x))
    (pm : 1<M) (low : ∀ i, M≤walk i x) :
    charge t x*((M:ℝ)-1) < 2*arrivals t x := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    obtain ⟨u,h,le,hit,early⟩ := Anchor.first_stop ht last
    have paid := upper unit h early pm (fun i _ _ => low i)
    have vis := Anchor.one_visit h hit early
    rw [lt_div_iff₀ (by exact sub_pos.mpr (by exact_mod_cast pm) : 0<(M:ℝ)-1)] at paid
    rcases Nat.eq_or_lt_of_le le with rfl|short
    · simpa [vis] using paid
    let d := t-u
    have dt : u+d=t := by unfold d; omega
    have e (n : ℕ) : walk n (walk u x)=walk (u+n) x := (orbit_add T _ _ _).symm
    have tail := ih d (by omega) (Windows.units_after unit u) (by omega)
      (by rw [e,dt]; exact last) (fun n => by rw [e]; exact low _)
    rw [← dt,charge_add,arrivals_add,vis,Nat.cast_add,Nat.cast_one]
    linarith only [paid,tail]

/-- The quantitative bound on the whole lap needs no computation
about the verified interval. It applies to each specified minimum. -/
theorem lap {x P M : ℕ} (c : MinCycle x P) (pm : 1<M) (floor : M≤x) :
    Lam P (oddCount P x)*((M:ℝ)-1) < 2*arrivals P x := by
  have a := c.big
  have cyc : NontrivialCycle x := ⟨by omega,⟨P,c.pos,c.loop⟩,by omega,by omega⟩
  obtain ⟨u,_,hit⟩ := cycle_hits_20 cyc
  obtain ⟨e,o,v,_⟩ := Anchor.rotate c.loop u
  have low (i : ℕ) : M≤walk i (walk u x) := by
    have w : walk i (walk u x)=walk (u+i) x := (orbit_add T _ _ _).symm
    rw [w]
    exact floor.trans (c.lower _)
  have b := to_visit (by omega : walk u x%3≠0) c.pos
    (by rw [e]; exact hit) pm low
  rw [closed e,o,v] at b
  exact b

theorem visits_of_gap {x P M D : ℕ} (c : MinCycle x P) (pm : 1<M) (floor : M≤x)
    (pd : 0<D) (gap : 1/(D:ℝ) < Lam P (oddCount P x)) :
    M-1<2*arrivals P x*D := by
  have l := lap c pm floor
  have h : 0<(M:ℝ)-1 := sub_pos.mpr (by exact_mod_cast pm)
  have g := (mul_lt_mul_of_pos_right gap h).trans l
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity)] at g
  have a : ((M-1:ℕ):ℝ)=(M:ℝ)-1 := by rw [Nat.cast_sub pm.le,Nat.cast_one]
  rw [← a] at g
  exact_mod_cast g

/-- The next Farey pair after the one used in the suffix test. -/
theorem billion {x P : ℕ} (c : MinCycle x P) (floor : 2^71≤x)
    (limit : P<539722056247) : 1060710159≤arrivals P x := by
  have h := (CyclePair.positive c).2
  have cert : Farey.check 217976794617 137528045312 321745261630 202998658633
      539722056247 (1/1113020000000) := by decide +kernel
  have b := Farey.lower cert h limit
  push_cast at b
  have a := visits_of_gap (D:=1113020000000) c (by decide) floor
    (by decide) (by push_cast; exact b)
  omega

theorem six_billion {x P : ℕ} (c : MinCycle x P) (floor : 2^71≤x)
    (limit : P<217976794617) : 6504637029≤arrivals P x := by
  have h := (CyclePair.positive c).2
  have cert : Farey.check 114208327604 72057431991 103768467013 65470613321
      217976794617 (1/181500000000) := by decide +kernel
  have b := Farey.lower cert h limit
  push_cast at b
  have a := visits_of_gap (D:=181500000000) c (by decide) floor
    (by decide) (by push_cast; exact b)
  omega

end CollatzAnalysis.Lap
