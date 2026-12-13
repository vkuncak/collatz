import Collatz.OneFall
import Collatz.ShiftCost

/-!
# Do the winners stay optimal on the landing clock?

Chapter 3 compared starts of the same bit length at the same time. Now fix
just the endpoint $y$ in $S=27\mathbb N+20$. The least source
(`CleanReturn.Least`) is the smallest $x\in S$ whose first return is $y$.
Competing paths may have different lengths.

If a return has exactly one even input (`CleanReturn.Single`), its source is
the unique minimum. Every other source $z$ in the section for the same return
satisfies $49(x+1)<48(z+1)$ (`CleanReturn.rival_gap`). This is a conclusion
about one return. Does choosing a least source twice minimize the starting
value for two returns?
-/

namespace Collatz.CleanReturn

open LandingBalance
open WordGrowth (falls split_count falls_add shifted_lower behind)

/-- A first return between two section values with precisely one even input. -/
def Single (x : Nat) : Prop :=
  InS x ∧ InS (landing x) ∧ falls (gap x) x = 1

/-- The section value $x$ is the smallest section start whose next landing is $y$. -/
def Least (x y : Nat) : Prop :=
  InS x ∧ InS y ∧ landing x = y ∧
    ∀ z, InS z → landing z = y → x ≤ z

/-!
## Two ways of keeping score

On a segment between visits to $S$, the excess of rises over falls
is the sum of arrival weights minus losses. The score from Chapter 3
charges *two* per fall. Hence one more subtraction of the fall count
translates between these measurements. At a return with just one
fall the loss is zero. The inputs through that fall are all 2 modulo
3, since we start in $S$ and any rise gives this residue.
-/

theorem score_balance {x t : Nat} (hx : InS x) (hy : InS (walk t x)) :
    WordGrowth.weight t x + (losses t x : Int) + (falls t x : Int) = weights t x := by
  have := section_balance hx hy
  have := split_count t x
  unfold WordGrowth.weight
  omega

theorem no_loss {t x : Nat} (h : falls t x = 0 ∨ (x%3 = 2 ∧ falls t x ≤ 1)) :
    losses t x = 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have eq := falls_add 1 t x
    rw [Nat.add_comm 1] at eq
    change falls (t+1) x = falls 1 x + falls t (T x) at eq
    rw [losses]
    by_cases p : x%2 = 0
    · have one : falls 1 x = 1 := by simp [falls,oddCount,p]
      have residue : x%3=2 := by omega
      rw [ih (.inl (by omega))]
      simp [loss,p,residue]
    · have residue : T x % 3 = 2 := by rw [T,ite_eq_right p]; omega
      rw [ih (.inr ⟨residue,by omega⟩)]
      simp [loss,p]

theorem single_count {x : Nat} (single : Single x) :
    gap x = LandingBalance.weight (landing x) + 2 ∧
    oddCount (gap x) x = LandingBalance.weight (landing x) + 1 ∧
    WordGrowth.weight (gap x) x = (LandingBalance.weight (landing x) : Int) - 1 := by
  obtain ⟨hx,hy,count⟩ := single
  have h := landing_balance hx hy
  have loss0 : losses (gap x) x = 0 :=
    no_loss (.inr ⟨by unfold InS at hx; omega,by omega⟩)
  have := split_count (gap x) x
  unfold WordGrowth.weight
  omega

theorem single_rises {x : Nat} (single : Single x) :
    9*(x+1) < 8*(landing x+1) := by
  have r := single_count single
  have pos := (weight_iff _).mpr single.2.1
  have h := shifted_lower (gap x) x
  have one := single.2.2
  change 3^oddCount (gap x) x*(x+1)+falls (gap x) x ≤ 2^gap x*(landing x+1) at h
  let d := LandingBalance.weight (landing x)-1
  rw [one,show oddCount (gap x) x = d+2 by unfold d; omega,
      show gap x = d+3 by unfold d; omega, Nat.pow_add,Nat.pow_add 2,
      Nat.mul_assoc,Nat.mul_assoc (2^d)] at h
  have le := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  have lower := Nat.mul_le_mul_right (3^2*(x+1)) le
  have strict : 2^d*(3^2*(x+1)) < 2^d*(2^3*(landing x+1)) := by
    omega
  exact Nat.lt_of_mul_lt_mul_left strict

private theorem floor {x t : Nat} (hit : InS (walk t x)) : 7 ≤ x+1 := by
  suffices h : ¬(x ≤ 6 ∨ x = 8) by omega
  intro small
  induction t generalizing x with
  | zero =>
    change x%27 = 20 at hit
    omega
  | succ t ih =>
    have check : ∀ a : Fin 9, a.val ≤ 6 ∨ a.val = 8 → T a.val ≤ 6 ∨ T a.val = 8 :=
      by decide
    exact ih (x:=T x) hit (check ⟨x,by omega⟩ small)

/-!
## Why more falls cost more

A path reaching the section cannot enter the small closed set
$\{0,1,2,3,4,5,6,8\}$. So at each fall, even allowing for the
added one, the shifted value is multiplied by at most $4/7$.
Let $r$ be the arrival weight. A competitor with $e$ falls can
use at most $r+e$ rises by the balance identity. Together these
give a shifted growth factor at most
$$
 (3/2)^r(6/7)^e.
$$
For $e\ge2$ the last factor is at most $36/49$. The original
return with one fall grows strictly faster than $(3/2)^r(3/4)$.
Dividing $3/4$ by $36/49$ gives $49/48$. Finally, two paths with
a single fall have equal times. The strict ordering from Chapter 3
rules out distinct sources in that case.
-/

theorem rival_cost {z : Nat} (hz : InS z) (hit : InS (landing z)) :
    let e := falls (gap z) z
    let r := LandingBalance.weight (landing z)
    2^r * 7^e * (landing z+1) ≤ 3^r * 6^e * (z+1) := by
  let h := oddCount (gap z) z
  let e := falls (gap z) z
  let r := LandingBalance.weight (landing z)
  have eq : h+e = gap z := split_count _ _
  have balance : 2*h + losses (gap z) z = gap z+r := landing_balance hz hit
  have large (i) (hi : i < gap z) : 7 ≤ walk i z + 1 := by
    apply floor (t := gap z-i)
    rw [show walk (gap z-i) (walk i z) = walk (i+(gap z-i)) z
        from (orbit_add T _ _ _).symm, Nat.add_sub_of_le (by omega)]
    exact hit
  have cost : 2^gap z * 7^e * (landing z+1) ≤ 3^h * 8^e * (z+1) := shifted_cost large
  let d := r+e-h
  have ex : d+h = r+e := by unfold d; omega
  have cmp := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d) cost
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,
      ← Nat.mul_assoc (3^d),← Nat.mul_assoc (3^d),← Nat.pow_add,
      ex,show d+gap z=r+2*e by omega,Nat.pow_add,Nat.pow_mul,Nat.pow_add 3] at cmp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 4) (n := e))
  calc
    _ = 2^r*(2^2)^e * 7^e * (landing z+1) := by
        change 4^e * (2^r * 7^e * (landing z+1)) = 2^r*4^e * 7^e * (landing z+1)
        ac_rfl
    _ ≤ 3^r*3^e * 8^e * (z+1) := cmp
    _ = 4^e * (3^r * 6^e * (z+1)) := by
      rw [Nat.mul_assoc (3^r),← Nat.mul_pow, show 3*8 = 4*6 by decide, Nat.mul_pow]
      ac_rfl

theorem rival_gap {x z : Nat} (single : Single x) (hz : InS z)
    (same : landing z = landing x) (different : z ≠ x) :
    49*(x+1) < 48*(z+1) := by
  have hit : InS (landing z) := same.symm ▸ single.2.1
  have epos : 0 < falls (gap z) z :=
    Nat.sub_pos_of_lt (has_even hz hit)
  have more : 2 ≤ falls (gap z) z := by
    apply Nat.le_of_not_gt
    intro lt
    have one : falls (gap z) z = 1 := by omega
    have times := (single_count (x := z) ⟨hz,hit,one⟩).1
    rw [same, ← (single_count single).1] at times
    have equal : walk (gap x) z = walk (gap x) x := by
      unfold landing at same
      rwa [times] at same
    rw [times] at one
    rcases Nat.lt_or_gt_of_ne different with less | greater
    · have := behind (Nat.le_of_eq one.symm) single.2.2 (by decide) (by omega)
      omega
    · have := behind (Nat.le_of_eq single.2.2.symm) one (by decide) (by omega)
      omega
  let r := LandingBalance.weight (landing x)
  let e := falls (gap z) z
  have up := rival_cost hz hit
  dsimp only at up
  rw [same] at up
  have low := shifted_lower (gap x) x
  rw [single.2.2, (single_count single).2.1, (single_count single).1,
      Nat.pow_succ, Nat.pow_add 2] at low
  rw [← (single_count single).1] at low
  have l : 3^r*3*(x+1) < 2^r*4*(landing x+1) := low
  have cost : 49*6^e ≤ 36*7^e := by
    rw [show e=e-2+2 by unfold e; omega,Nat.pow_add,Nat.pow_add 7]
    have := Nat.pow_le_pow_left (by decide : 6 ≤ 7) (e-2)
    omega
  have strict := Nat.mul_lt_mul_of_pos_left l (Nat.pow_pos (by decide : 0 < 7) (n := e))
  apply Nat.lt_of_mul_lt_mul_left (a := 3^r*7^e)
  have lower : 7^e * (3^r*3*(x+1)) < 4*(3^r*6^e*(z+1)) := by
    refine Nat.lt_of_lt_of_le strict ?_
    rw [show 7^e*(2^r*4*(landing x+1))=4*(2^r*7^e*(landing x+1)) by ac_rfl]
    exact Nat.mul_le_mul_left _ up
  have hi := Nat.mul_le_mul_right (3^r*(z+1)) cost
  grind

theorem single_least {x : Nat} (single : Single x) : Least x (landing x) := by
  refine ⟨single.1,single.2.1,rfl,?_⟩
  intro z hz same
  by_cases eq : z = x
  · omega
  · have := rival_gap single hz same eq
    omega

theorem single_score {x : Nat} (single : Single x) :
    0 ≤ WordGrowth.weight (gap x) x := by
  have := (single_count single).2.2
  have := (weight_iff _).mpr single.2.1
  omega

end Collatz.CleanReturn
