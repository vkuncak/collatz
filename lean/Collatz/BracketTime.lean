import Collatz.RowReturn
import Collatz.AllCuts

/-!
# Checking the return condition in one pass

That handles competition. To get a maximum over **all**
targets we still need to check that whenever a multiplier
first falls below one the orbit has already come back to
or below its initial value. Recall the sufficient inequality
from [Chapter 27](Chapter27.html). With $i$ steps, $h$
rises and a proposed cutoff $K$, it reads
$$
 (i-h)2^i<2(K+1)(2^i-3^h)
$$
when $3^h<2^i$. The proof using `Multiplier.PowerLimit`
then only requires following starts $x<K$.

At each $i>0$ try just the largest $j$ with $3^j<2^i$.
Every smaller count satisfies $3^h<2^i/3$ so that $K\ge i$
is more than enough. On doubling $2^i$ we raise $j$ by
at most one. Check the bracket explicitly on each step
so that the proof does not depend on how we guessed $j$.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {i j k m n h N : Nat}

def bracket (k : Nat) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | i, j, m+1 =>
    let p := 2^i
    let q := 3^j
    decide (q<p ∧ p≤3*q ∧ (i-j)*p<2*(k+1)*(p-q)) &&
      bracket k (i+1) (if 3*q<2*p then j+1 else j) m

theorem one_bracket (b : 3^j<2^i) (a : 2^i≤3*3^j) (l : i≤k)
    (e : (i-j)*2^i<2*(k+1)*(2^i-3^j)) (d : 3^h<2^i) :
    (i-h)*2^i<2*(k+1)*(2^i-3^h) := by
  have t : h<j+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp
    (by rw [Nat.pow_succ'];omega)
  by_cases f : h=j
  · rwa [f]
  have r := Nat.pow_le_pow_right (by decide : 0<3) (by omega : h+1≤j)
  rw [Nat.pow_succ'] at r
  have g := Nat.mul_le_mul_right (2^i) (by omega : i-h≤k)
  have c := Nat.mul_le_mul_left (k+1) (by omega : 2^i≤2*(2^i-3^h))
  have p := Nat.two_pow_pos i
  rw [← Nat.mul_assoc,Nat.mul_comm (k+1) 2,Nat.succ_mul] at c
  omega

theorem all_brackets (a : bracket k i j m=true)
    (l : i≤n) (u : n<i+m) (f : n≤k) (d : 3^h<2^n) :
    (n-h)*2^n<2*(k+1)*(2^n-3^h) := by
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
    simp only [bracket,Bool.and_eq_true,decide_eq_true_eq] at a
    rcases Nat.eq_or_lt_of_le l with rfl|r
    · exact one_bracket a.1.1 a.1.2.1 f a.1.2.2 d
    exact ih a.2 r (by omega)

theorem bracket_limit (a : bracket k 1 0 N=true) (l : N≤k) : PowerLimit N k := by
  intro n h d _ e
  have g : 1≤n := by
    cases n with
    | zero => have := Nat.pow_pos (n:=h) (by decide : 0<3);simp at e
    | succ => omega
  exact all_brackets a g (by omega) (by omega) e

/-!
# Computing the tag without recounting

We also want to read off the numerical error. Traverse
the word from the right, keeping $3^h$ and $C$. Prepending
a fall doubles $C$. Prepending a rise doubles $C$, adds
the old power of three, then triples that power.
Thus only one traversal of the word is needed.
-/

def costPair : Word → Nat × Nat
  | [] => (1,0)
  | i::w =>
    let (q,c) := costPair w
    if i then (3*q,q+2*c) else (q,2*c)

theorem pair_spec (w : Word) : costPair w=(3^ones w,C w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i <;> simp [costPair,ih,C,before_fall,before_rise,Nat.pow_succ']

def boundAt (n : Nat) :=
  let (q,c) := costPair (errorWord n)
  c/q

theorem boundAt_eq (n : Nat) : boundAt n=tag (errorWord n) := by
  simp [boundAt,pair_spec,tag]

/-!
# The three checks together

A single implication combines the word test, the exponent
check and the direct tests on small starts. It proves
both inequalities at once. There is a height beyond
every proposed bound attaining the error. The proof
is independent of the evaluation method used to
supply the three checks.
-/

theorem checked_max (c : checkOrder N=true) (g : bracket k 1 0 (N+1)=true)
    (l : N+1≤k) (t : ∀ x : Fin k, returnTest x.val (N+1) x.val 1 1=true)
    (d : n≤N+1) (B : Nat) :
    (∀ y, excess n y≤boundAt n) ∧ ∃ y, B<y ∧ excess n y=boundAt n := by
  have r : ReturnByContraction n :=
    fun x i u => finite_return (bracket_limit g l) t x i (Nat.le_trans u d)
  rw [boundAt_eq]
  exact exact_all (checked_order c d).1 r B

/-!
# The example at 19

Here the kernel suffices even for the evaluation.
Apply the order test and the return check already
proved through step 51. The large copies of the
ordinary greedy word give error two by
`Multiplier.live_error`. The modified ending
attains the maximum of three.
-/

theorem two_or_three (B : Nat) :
    lowWord 19=[true,true,false,true,true,false,true,true,false,true,false,true,
      true,false,true,true,false,true,false] ∧ Live (lowWord 19) ∧ tag (lowWord 19)=2 ∧
    (∀ y, excess 19 y≤3) ∧ ∃ y, B<y ∧ excess 19 y=3 := by
  obtain ⟨p,q⟩ := checked_order (n:=19) order51 (by decide)
  refine ⟨by decide +kernel,q,by decide +kernel,?_⟩
  have a := exact_all p (fun x i l => return51 x i (by omega)) B
  rwa [show tag (errorWord 19)=3 by decide +kernel] at a

end Collatz.Multiplier
