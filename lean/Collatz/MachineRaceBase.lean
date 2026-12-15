import Collatz.MachineRival

/-!
# Comparing an exact rival with an unsigned prefix

Put $y=W_{64}^t(x)$ for the least nonterminating
start $x$. Count only the $r$ odd steps that did
**not** wrap (`Wrap.rises`). Take an exact path from
$v\ge x$ to $y$ in $s$ steps with $a\le r$ odd inputs.
We have
$$
          75235a-47468s\le75235r-47468t
$$
through $t\le125742$ (`Competitor.Least.inequality`).

Indeed the exact path gives $3^a x\le2^s y$.
The machine has the opposite estimate (`Wrap.expense`)
with a small allowance for the added ones. If
the score comparison failed we would have $s<t$ and
the power gap at $t-s$ would exceed that allowance.
The proof works even if the machine wrapped **before**
we reached $y$.
-/

namespace Collatz.Competitor

open Wrap WordGrowth

variable {x t v s j : Nat}

theorem Least.inequality (m : Least x) (time : t ≤ 125742)
    (e : walk s v=orbit (step 64) t x) (p : x≤v)
    (a : oddCount s v ≤ rises t x) :
    75235*oddCount s v + 47468*t ≤ 75235*rises t x + 47468*s := by
  apply Nat.le_of_not_gt
  intro high
  have l : s<t := by omega
  let r := rises t x
  let h := oddCount s v
  let y := orbit (step 64) t x
  have d : 3^h*x ≤ 2^s*y :=
    Nat.le_trans (Nat.mul_le_mul_left _ p) (by unfold y;rw [← e];exact TwoSided.backward s v)
  have q : (budget-t)*2^(t-s)*(2^s*y) ≤ budget*3^(r-h)*(2^s*y) := by
    rw [Nat.mul_assoc,← Nat.mul_assoc (2^(t-s)),← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt l)]
    refine Nat.le_trans (expense m.size m.1 t (Nat.le_refl _)) ?_
    rw [Nat.mul_assoc budget (3^(r-h))]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left budget (Nat.mul_le_mul_left _ d))
    rw [← Nat.mul_assoc (3^(r-h)),← Nat.pow_add,Nat.sub_add_cancel a]
    exact Nat.le_refl _
  have z : 2^32<y := lower_limit m.1 t
  have b := Nat.le_of_mul_le_mul_right q (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
  have f := Nat.le_trans (Nat.mul_le_mul_right (2^(t-s))
    (show budget-125742 ≤ budget-t by omega)) b
  have u := DropScan.local_pair (h:=r-h) (t:=t-s) (by omega) (by omega)
  have w := Nat.two_pow_pos (t-s)
  unfold budget at f
  unfold r h at u f
  omega

theorem exists_least {y : Nat} (bad : ¬Stops 64 y) : ∃ x ≤ y, Least x := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : ∀ x<y, Stops 64 x
    · exact ⟨y,Nat.le_refl _,bad,e⟩
    apply Classical.byContradiction
    intro no
    apply e
    intro v l
    apply Classical.byContradiction
    intro ab
    obtain ⟨x,h,m⟩ := ih _ l ab
    exact no ⟨x,by omega,m⟩

end Collatz.Competitor
