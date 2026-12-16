import Collatz.StreamSurvival

/-!
# Counting arbitrary blocks of high digits

Let $N(r,d,h)$ count the successful continuations. Put the
count to zero immediately if $2^d>3^h$. With no unread bits a
surviving state has count one. Otherwise
$$
 N(r+1,d,h)=N(r,d+1,h)+N(r,d+1,h+1).
$$
This is the backward version of the classical
[positive-prefix count](Chapter04.html). It holds for **any**
affine continuation $a u+c$ with $a$ odd, as $u$ ranges over
$0,\ldots,2^r-1$. In particular the carry $c$ disappears.

Pair the two possible low digits of $u$. One gives an odd
current value and one gives an even value, in some order.
After a step the new coefficient of the remaining high part
is either $3a$ or $a$. Both are odd, so the argument repeats.
-/

namespace Collatz.Survival

open WordGrowth Coverage

def number : Nat → Nat → Nat → Nat
  | 0, d, h => if 2^d≤3^h then 1 else 0
  | r+1, d, h => if 2^d≤3^h then number r (d+1) h + number r (d+1) (h+1) else 0

def count (r d h a c : Nat) :=
  (List.range (2^r)).countP (fun u => check r d h (a*u+c))

theorem pair (p : Nat → Bool) (n : Nat) :
    (List.range (2*n)).countP p = (List.range n).countP (fun u => p (2*u)) +
      (List.range n).countP (fun u => p (2*u+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, List.range_succ,List.range_succ (n:=2*n),
      List.countP_append,List.countP_append,ih,List.range_succ,
      List.countP_append,List.countP_append]
    simp only [List.countP_cons,List.countP_nil]
    omega

variable {d h r a c : Nat}

theorem side (ok : 2^d≤3^h) (r a c b u : Nat) :
    check (r+1) d h (a*(2*u+b)+c)=
    check r (d+1) (h+(a*b+c)%2) (3^((a*b+c)%2)*a*u+T (a*b+c)) := by
  let z := a*b+c
  have e : a*(2*u+b)+c=z+2^1*(a*u) := by
    unfold z
    rw [Nat.mul_add,Nat.mul_left_comm a 2,Nat.pow_one]
    omega
  have v := (walk_lift 1 z (a*u)).1
  change T (z+2^1*(a*u))=T z+3^(z%2)*(a*u) at v
  rw [e,check,v,Nat.pow_one,Nat.add_mul_mod_self_left,decide_eq_true ok,
    Bool.true_and,Nat.add_comm (T z),← Nat.mul_assoc]

theorem count_eq (r d h a c : Nat) (odd : a%2=1) : count r d h a c=number r d h := by
  induction r generalizing d h a c with
  | zero =>
    simp [count,check,number,List.range_succ]
  | succ r ih =>
    by_cases ok : 2^d≤3^h
    · have sub (b : Nat) :
          (List.range (2^r)).countP (fun u => check (r+1) d h (a*(2*u+b)+c)) =
            number r (d+1) (h+(a*b+c)%2) := by
        simp only [side ok]
        apply ih
        rw [Nat.mul_mod,odd_three_pow,odd]
      rw [count,Nat.pow_succ',pair,number,ite_eq_left ok]
      change (List.range (2^r)).countP (fun u => check (r+1) d h (a*(2*u)+c)) +
        (List.range (2^r)).countP (fun u => check (r+1) d h (a*(2*u+1)+c))=_
      rw [show (fun u => check (r+1) d h (a*(2*u)+c))=
        (fun u => check (r+1) d h (a*(2*u+0)+c)) from rfl,sub 0,sub 1]
      rcases Nat.mod_two_eq_zero_or_one c with e|e <;>
        simp [Nat.add_mod,odd,e,Nat.add_comm]
    · simp [count,number,check,ok]

theorem actual (r : Nat) {x : Nat} (live : ¬Contracts d x) :
    (List.range (2^r)).countP (fun u =>
      check (d+r) 0 0 (x+2^d*u)) = number r d (oddCount d x) := by
  rw [← count_eq _ _ _ _ (walk d x) (odd_three_pow (oddCount d x)),count]
  apply List.countP_congr
  intro u _
  rw [spec,spec,← ((split d r x u).trans (and_iff_right live))]
  simp only [Safe,Good,Contracts,Nat.zero_add,not_exists,not_and,Nat.not_lt]

end Collatz.Survival
