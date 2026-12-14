import Collatz.FallDigits

/-!
# A carry in place of a large modulus

We could test each pair of words by computing two big
numbers modulo $3^h$. Instead read the digit lists together
from the last rise back to the first. Start with carry $q=0$.
For the next pair of digits $a,b$ try to replace $q$ by
$$
 q'=\frac{2^a-2^b+2q}{3}.
$$
Reject the pair if this is ever nonintegral (`Fibers.pass`).
After reading the last digits **any** integer carry is accepted.
For example the one-digit lists $0$ and $2$ give $-1$ and pass.

Why does this work? With $n$ rises left, test divisibility by
$3^n$ of the difference of the remaining numerators plus $2^n q$.
One pair of digits leaves three times the difference for the
tails, plus $2^{n-1}(2^a-2^b+2q)$. Since 2 is invertible
modulo 3 we must pass the division test. Cancel a factor of
three and we get the same question for the tails.
-/

namespace Collatz.Fibers

def offset (a b : Nat) : Int := (2:Int)^a-2^b

def num (a b : Nat) (q : Int) := offset a b + 2*q

def pass : List Nat → List Nat → Int → Bool
  | [], [], _ => true
  | a::u, b::v, q =>
    if 3 ∣ num a b q then pass u v (num a b q / 3) else false
  | _, _, _ => false

def difference (u v : List Nat) (q : Int) :=
  (value u:Int) - value v + 2^u.length*q

theorem difference_pair {u v : List Nat} (l : u.length=v.length) (a b : Nat) (q : Int) :
    difference (a::u) (b::v) q =
      3*((value u:Int)-value v) + 2^u.length*num a b q := by
  unfold difference num offset
  rw [value,value,List.length_cons,← l]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
    Int.pow_add,Int.pow_succ]
  grind

theorem three_cancel (n : Nat) (q : Int) (p : 3 ∣ 2^n*q) : 3 ∣ q := by
  induction n with
  | zero => simpa using p
  | succ n ih =>
    rw [Int.pow_succ',Int.mul_assoc] at p
    apply ih
    omega

theorem take_carry (n : Nat) (k q : Int) :
    (3:Int)^(n+1) ∣ 3*k+2^n*q ↔ 3∣q ∧ 3^n ∣ k+2^n*(q/3) := by
  rw [Int.pow_succ']
  have fact (p : 3∣q) : 3*k+2^n*q = 3*(k+2^n*(q/3)) := by
    rw [Int.mul_add,Int.mul_left_comm 3 (2^n),Int.mul_ediv_cancel' p]
  constructor
  · intro dv
    have h := Int.dvd_trans (Int.dvd_mul_right ..) dv
    have r := Int.dvd_sub h (Int.dvd_mul_right 3 k)
    rw [show 3*k+2^n*q-3*k=2^n*q by omega] at r
    have p := three_cancel n q r
    rw [fact p,Int.mul_dvd_mul_iff_left (by decide : (3:Int) ≠ 0)] at dv
    exact ⟨p,dv⟩
  · rintro ⟨p,h⟩
    rw [fact p,Int.mul_dvd_mul_iff_left (by decide : (3:Int) ≠ 0)]
    exact h

theorem passes {u v : List Nat} (l : u.length=v.length) (q : Int) :
    pass u v q = true ↔ 3^u.length ∣ difference u v q := by
  induction u generalizing v q with
  | nil =>
    cases v with
    | nil => simp [pass]
    | cons b v => simp at l
  | cons a u ih =>
    cases v with
    | nil => simp at l
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      rw [pass,difference_pair l,List.length_cons,take_carry]
      split
      · rw [ih l]
        simp_all only [true_and,difference]
      · simp_all

theorem test_output {d : Nat} {u v : List Nat} (a : legal d u) (b : legal d v)
    (l : u.length=v.length) :
    pass u v 0 = true ↔ output d u=output d v := by
  rw [passes l,output_eq a b l,← Int.natCast_inj,Int.natCast_emod,Int.natCast_emod,
    Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.natCast_pow]
  simp [difference,Int.dvd_iff_emod_eq_zero]

/-!
## Count every rival with the same output

Keep one observed digit list fixed. To construct a rival
choose its next digit $b$ among $0,\ldots,s$, where $s$ is
its previous digit, initially $d$. Follow all the choices
passing the test above and add their counts (`Fibers.routes`).
For the empty observed list there is one choice, the empty
rival list. The answer, including the observed list itself,
is its **multiplicity** (`Fibers.multiplicity`).

The integer carry stays in the interval $[-2^d,2^d]$ because
$|2^a-2^b|\le 2^d$ and $|2q|\le 2\cdot2^d$.
This bound is independent of the number of rises.
-/

def candidates (s : Nat) := List.range (s+1)

def routes (s : Nat) (q : Int) : List Nat → Nat
  | [] => 1
  | a::u => ((candidates s).map fun b =>
      if 3 ∣ num a b q then routes b (num a b q/3) u else 0).sum

def multiplicity (d : Nat) (u : List Nat) := routes d 0 u

theorem fits {s b : Nat} : b ∈ candidates s ↔ b≤s := by
  rw [candidates,List.mem_range,Nat.lt_succ_iff]

theorem carry_size {a b d : Nat} (ha : a≤d) (hb : b≤d) :
    (offset a b).natAbs ≤ 2^d := by
  have l := Nat.pow_le_pow_right (by decide : 0<2) ha
  have r := Nat.pow_le_pow_right (by decide : 0<2) hb
  have := Nat.two_pow_pos a
  have := Nat.two_pow_pos b
  unfold offset
  rw [show (2:Int)^a=((2^a:Nat):Int) by simp,show (2:Int)^b=((2^b:Nat):Int) by simp]
  omega

theorem next_size {a b d : Nat} {q : Int} (ha : a≤d) (hb : b≤d)
    (hq : q.natAbs ≤ 2^d) : (num a b q/3).natAbs ≤ 2^d := by
  have := carry_size ha hb
  unfold num
  omega

/-!
## Exercise 16.2

**Statement.** Hold $d=2$ fixed. For two rises the complete
list of possible digits is $00,10,11,20,21,22$. Which choices
lead to the same height?

<details class="proof" markdown="1">
<summary>Solution</summary>

The numerators modulo nine are $5,7,1,2,5,2$ in the displayed
order. Thus $00$ pairs with $21$ and $20$ pairs with $22$.
The other two heights have one witness each. The check below
uses the carry, so it needs no modular inverse.

</details>
-/

def sixLists := [[0,0],[1,0],[1,1],[2,0],[2,1],[2,2]]

theorem six_test :
    sixLists.map (multiplicity 2) = [2,1,1,2,2,2] ∧
    pass [0,0] [2,1] 0 ∧ pass [2,0] [2,2] 0 := by decide +kernel

end Collatz.Fibers
