import Collatz.FiberCarry
import Collatz.DigitCost

/-!
# How long can the carry keep changing?

The observed list is decreasing in the weak sense, so we read
one digit $a$ repeatedly before moving on to a smaller digit.
During such a block the rival has a current ceiling $s$ and
a carry $q$. If it chooses $b<s$, its ceiling decreases. If
it chooses $b=s$, put $D=2^a-2^s$. Then
$$
  3(q'-D)=2(q-D).
$$
So either $q=D$ and we have a loop, or the difference stays
nonzero and gains exactly one factor of two. The difference
has magnitude **less** than $2^{d+1}$. It can gain only so
many factors of two.

## A decreasing integer

Use $s(d+2)$ for the main part of a rank (`Fibers.rank`).
Add zero at a loop, and $d+1-\nu_2(|q-D|)$ otherwise.
This last term is between 1 and $d+1$ away from a loop.
Every successful transition other than a loop decreases the
rank, which is always less than $(d+1)(d+2)$.
-/

namespace Collatz.Fibers

def rank (d a s : Nat) (q : Int) :=
  s*(d+2) + if q=offset a s then 0 else d+1-twos (q-offset a s).natAbs

def cap (d : Nat) := (d+1)*(d+2)

theorem lower_rank (d a s : Nat) (q : Int) : s*(d+2) ≤ rank d a s q :=
  Nat.le_add_right ..

theorem upper_rank (d a s : Nat) (q : Int) : rank d a s q < (s+1)*(d+2) := by
  rw [rank,Nat.add_mul,Nat.one_mul]
  split <;> omega

theorem below_cap {s d : Nat} (h : s≤d) (a : Nat) (q : Int) : rank d a s q < cap d :=
  Nat.lt_of_lt_of_le (upper_rank d a s q)
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))

theorem distance_lt {d a s : Nat} {q : Int} (ha : a≤d) (hs : s≤d)
    (hq : q.natAbs≤2^d) : (q-offset a s).natAbs < 2^(d+1) := by
  have l := Nat.pow_le_pow_right (by decide : 0<2) ha
  have r := Nat.pow_le_pow_right (by decide : 0<2) hs
  have := Nat.two_pow_pos a
  have := Nat.two_pow_pos s
  unfold offset
  rw [Nat.pow_succ, show (2:Int)^a=((2^a:Nat):Int) by simp,
    show (2:Int)^s=((2^s:Nat):Int) by simp]
  omega

theorem twos_room {d a s : Nat} {q : Int} (ha : a≤d) (hs : s≤d)
    (hq : q.natAbs≤2^d) (ne : q ≠ offset a s) :
    twos (q-offset a s).natAbs < d+1 := by
  have pos : 0 < (q-offset a s).natAbs := by omega
  have p := Nat.le_of_dvd pos ((DigitCost.twos_ge pos).mp (Nat.le_refl _))
  have lt := distance_lt ha hs hq
  apply Nat.lt_of_not_ge
  intro h
  have := Nat.pow_le_pow_right (by decide : 0<2) h
  omega

theorem move_difference {a s : Nat} {q : Int} (p : 3 ∣ num a s q) :
    3*(num a s q / 3 - offset a s) = 2*(q-offset a s) := by
  unfold num at *
  omega

theorem same_level {a s : Nat} {q : Int} (p : 3 ∣ num a s q)
    (ne : q ≠ offset a s) :
    num a s q / 3 ≠ offset a s ∧
    twos (num a s q / 3-offset a s).natAbs = twos (q-offset a s).natAbs+1 := by
  have h := move_difference p
  refine ⟨by omega,?_⟩
  have u := congrArg (fun x : Int => twos x.natAbs) h
  have e : ∀ n : Nat, 0<n → twos (2*n)=twos n+1 := by
    intro n hn
    rw [twos,ite_eq_right (by omega),ite_eq_left (by omega),show 2*n/2=n by omega]
  simp only [Int.natAbs_mul,show (3:Int).natAbs=3 by rfl,
    show (2:Int).natAbs=2 by rfl,twos_three] at u
  exact u.trans (e _ (by omega))

theorem rank_drops {a b s d : Nat} {q : Int} (ha : a≤d) (hs : s≤d)
    (hq : q.natAbs≤2^d) (le : b≤s) (ok : 3 ∣ num a b q)
    (change : b≠s ∨ q≠offset a s) :
    rank d a b (num a b q/3) < rank d a s q := by
  by_cases h : b=s
  · subst b
    have ne := change.resolve_left (by simp)
    have u := same_level ok ne
    have v := twos_room ha hs hq ne
    rw [rank,rank,ite_eq_right u.1,ite_eq_right ne,u.2]
    omega
  · exact Nat.lt_of_lt_of_le (upper_rank ..)
      (Nat.le_trans (Nat.mul_le_mul_right _ (show b+1≤s by omega)) (lower_rank ..))

/-!
## There is no second loop

If the carry is strictly below $D$, a successful transition
leaves it strictly below the next comparison value. The new
comparison value is at least $D$ since the next ceiling
cannot increase. If the carry starts at $D$, any choice
$b<s$ makes the new comparison value strictly larger and
puts the next carry below it. A path that leaves a loop can
therefore never reach another loop while $a$ stays fixed.

This fact matters for counting. Two loops would allow us
to divide a long block between them in many different ways.
-/

theorem leaving {a b s : Nat} {q : Int} (le : b≤s)
    (low : q ≤ offset a s) (change : b≠s ∨ q≠offset a s) :
    num a b q / 3 < offset a b := by
  have h : q < offset a b := by
    by_cases h : b=s
    · subst b; omega
    have smaller := Nat.pow_lt_pow_right (by decide : 1<2) (show b<s by omega)
    unfold offset at *
    rw [show (2:Int)^s=((2^s:Nat):Int) by simp] at low
    rw [show (2:Int)^b=((2^b:Nat):Int) by simp]
    omega
  unfold num
  omega

theorem on_loop (a s : Nat) : 3 ∣ num a s (offset a s) ∧
    num a s (offset a s) / 3 = offset a s := by unfold num; omega

end Collatz.Fibers
