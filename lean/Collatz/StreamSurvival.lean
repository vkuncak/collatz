import Collatz.StreamSmall
import Collatz.DropDates

/-!
# Chapter overview

Consider the input to a circuit after it has consumed $d$
bits of the starting integer. We have $r$ unread bits and
want to know whether the coefficient stays at least one
throughout the first $d+r$ steps (`Coverage.Contracts` tests
for failure). We will compare two tasks.

* **Counting.** How many of the $2^r$ possible continuations
  survive?
* **Deciding.** Will the particular continuation we are about
  to read survive?

Take $d=4$, $r=1$ and prefixes 7 and 11. Both have survived
with three rises. Their carries after four steps are 13 and 20.
Exactly **one** of the two possible fifth bits works in each
case. For 7 we must append a zero and for 11 a one.
The count (`Survival.number`) agrees but the test
(`Survival.Safe`) depends on the carry.

The distinction matters for a proof. A count of zero leaves
nothing to check. A positive count tells us how many starts
remain. Identifying which starts they are calls for a different
representation.
-/

/-!
# What is left after a prefix?

Assume the $d$ low bits have survived with $h$ rises.
For a high part $u$, the current value is $z=3^h u+c$ where
$c$ is the carry left by the low bits. Check all $i$ from
zero through $r$. The coefficient test is
$$
                  2^{d+i}\le 3^{h+h_i(z)}.
$$
The Boolean function `Survival.check` implements this test.
For $d=0$ it decides the language of
[Chapter 72](Chapter72.html). A previously failed prefix
makes every continuation fail.
-/

namespace Collatz.Survival

open Coverage

def Good (d h : Nat) := 2^d≤3^h

def Safe (r d h z : Nat) := ∀ i, i≤r → Good (d+i) (h+oddCount i z)

def check : Nat → Nat → Nat → Nat → Bool
  | 0, d, h, _ => decide (2^d≤3^h)
  | r+1, d, h, z => decide (2^d≤3^h) && check r (d+1) (h+z%2) (T z)

variable {d h r z x i j : Nat}

theorem step : Safe (r+1) d h z ↔ Good d h ∧ Safe r (d+1) (h+z%2) (T z) := by
  have next (i : Nat) : Good (d+(i+1)) (h+oddCount (i+1) z) ↔
      Good (d+1+i) (h+z%2+oddCount i (T z)) := by
    rw [oddCount,Nat.add_assoc h,show d+(i+1)=d+1+i by omega]
  constructor
  · intro p
    exact ⟨p 0 (Nat.zero_le _),fun i l => (next i).mp (p _ (by omega))⟩
  · rintro ⟨p,q⟩ (_|i) l
    · exact p
    exact (next i).mpr (q i (by omega))

theorem spec (r d h z : Nat) : check r d h z=true ↔ Safe r d h z := by
  induction r generalizing d h z with
  | zero => simp [check,Safe,Good,oddCount]
  | succ r ih => rw [step,check,Bool.and_eq_true,decide_eq_true_eq,ih,Good]

theorem low (e : x%2^r=z%2^r) : Safe r d h x ↔ Safe r d h z := by
  have a (i : Nat) (l : i≤r) : oddCount i x=oddCount i z := by
    apply Bands.same_low
    have p := Nat.pow_dvd_pow 2 l
    rw [← Nat.mod_mod_of_dvd x p,e,Nat.mod_mod_of_dvd z p]
  exact forall_congr' fun i => forall_congr' fun l => by rw [a i l]

theorem split (d r x u : Nat) :
    (¬Contracts (d+r) (x+2^d*u)) ↔
      (¬Contracts d x) ∧ Safe r d (oddCount d x) (3^oddCount d x*u+walk d x) := by
  constructor
  · intro live
    constructor
    · intro c
      obtain ⟨i,l,p⟩ := (contract_lift (Nat.le_refl d) x u).mpr c
      exact live ⟨i,by omega,p⟩
    · intro i l
      apply Nat.le_of_not_gt
      intro p
      exact live ⟨d+i,by omega,by rw [Bands.split]; exact p⟩
  · rintro ⟨live,pass⟩ ⟨i,l,p⟩
    rcases Nat.le_total i d with lt|lt
    · exact live ((contract_lift (Nat.le_refl d) x u).mp ⟨i,lt,p⟩)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lt
    rw [Bands.split] at p
    exact Nat.not_lt_of_ge (pass j (by omega)) p

end Collatz.Survival
