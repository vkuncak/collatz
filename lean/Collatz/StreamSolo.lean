import Collatz.StreamParityCount
import Collatz.VisitorGap

/-!
# Chapter overview

Can a better sieve eliminate an exponential fraction of
the remaining computations? Here is a demanding test for
whether an integer is still unresolved. At *each* prefix
compare against **every** start no larger than ours. Even
give the other start a choice of two clocks.

* It may use as many shortcut steps as we used.
* Or it may use as many odd steps as we used, with no
  time limit at all.

A start is called isolated through time $t$ (`Obdd.Solo`)
if the only meeting under either allowance is the identical
start at the identical time. This rules out a drop, a repeat,
and even a meeting with a smaller start. The definition
refers to actual integers and exact $T$. Equivalently we
can just test the last height (`Obdd.Alone`), since an
earlier visitor can continue along the common path.

We show that on the band $[2^n,2^{n+1})$, even checking
$n+o(n)$ steps leaves $2^{(\eta+o(1))n}$ such starts, where
$\eta=H_2(\log_3 2)\approx0.949956$. The same holds in
every full block above it. The **count** of tasks left for
an explicit list has the same exponent as for a simple drop
test. A small symbolic representation can still be useful.
-/

/-!
# The clocks test different ways of catching up

Suppose the word wins the multiplier comparison even with
ties broken in favor of the smaller start. If another path
arrives by the same time but has more rises, we can delete
its first few steps until the rise counts agree. It would
then have strictly fewer steps and hence a better multiplier.
So a winner which passes the odd-step test automatically
passes the shortcut test as well (`Obdd.both_clocks`).

The hypothesis about actual visitors matters. The winning
rule orders multipliers. The [visitor bound](Chapter32.html)
will supply this second hypothesis for all our large starts.
-/

namespace Collatz.Obdd

open Multiplier Coverage

def Solo (t x : Nat) :=
  ∀ i, i≤t → ∀ v s, v≤x → (s≤i ∨ oddCount s v≤oddCount i x) →
    walk s v=walk i x → v=x ∧ s=i

variable {t d i s x y v : Nat}

theorem both_clocks (win : ¬Loss x t) (odd : OddPrefixes x t) : Solo t x := by
  intro i l v s u cap e
  apply odd i l v s u _ e
  rcases cap with p|a
  · exact Nat.le_of_not_gt fun g => no_loss_prefix win l (more_rises e p g).loss
  exact a

theorem Solo.earlier (p : Solo t x) (l : d≤t) : Solo d x :=
  fun i a => p i (Nat.le_trans a l)

theorem Solo.climb (p : Solo t x) (b : 0<i) (l : i≤t) : x<walk i x := by
  apply Nat.lt_of_not_ge
  intro q
  have := (p i l (walk i x) 0 q (Or.inl (Nat.zero_le _)) rfl).2
  omega

theorem Solo.no_drop (p : Solo t x) : ¬Drops t x := by
  rintro ⟨i,l,g⟩
  rcases Nat.eq_zero_or_pos i with rfl|b
  · exact Nat.lt_irrefl _ g
  exact Nat.not_le_of_gt (p.climb b l) (Nat.le_of_lt g)

theorem Solo.separate (p : Solo t x) (q : Solo t y) (l : i≤t)
    (h : walk i x=walk i y) : x=y := by
  rcases Nat.le_total x y with a|a
  · exact (q i l x i a (Or.inl (Nat.le_refl _)) h).1
  exact (p i l y i a (Or.inl (Nat.le_refl _)) h.symm).1.symm

theorem Solo.costs (p : Solo t x) (l : i≤t) (small : v<x) (e : walk s v=walk i x) :
    i<s ∧ oddCount i x<oddCount s v := by
  have u := p i l v s (Nat.le_of_lt small)
  exact ⟨Nat.lt_of_not_ge fun a => Nat.ne_of_lt small (u (.inl a) e).1,
    Nat.lt_of_not_ge fun a => Nat.ne_of_lt small (u (.inr a) e).1⟩

end Collatz.Obdd
