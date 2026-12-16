import Collatz.StreamOffsets
import Collatz.LaterScore
import Collatz.StreamPrices

/-!
# Chapter overview

How can a small program rule out a whole arithmetic
progression as the location of a least counterexample?
One way is to find a smaller start reaching the same height
(`Multiplier.LeastBy` tests whether we are already the
minimum). We have compared paths arriving by the same date.
Now give the competitor $c$ **extra steps**, independently
of the date $d$ of our visit. This can remove starts left
over by [both clocks](Chapter86.html).

We first study the convenient comparison by multiplier
(`Multiplier.Wins`), then prove where it gives the exact
integer answer. One counter can measure extra time or
extra rises. Switching the counter also tells us how many
ternary digits of the start to inspect, in addition to its
$d$ low binary digits.
-/

/-!
# Two ways to give the rival a head start

Suppose $X$ reaches a height in $d$ steps including $h$
rises. A rival from $v$ reaches it in $s$ steps including
$a$ rises. It wins if
$$
                  3^a/2^s>3^h/2^d
$$
or if the multipliers agree and $v<X$. We will obtain
the very same rejection test with either allowance

* $s\le d+c$, with any rise count (`Credit.byTime`),
* $a\le h+r$, with any time (`Credit.byRises`),

whenever $2^c<2\cdot3^r$ and $3^r<2^{c+1}$
(`Credit.Matched`). One can even impose both bounds.

The first inequality lets us **trim** a competitor with
too many rises. Delete part of the beginning to leave
exactly $h+r$ rises. It arrives at least one step earlier,
so it beats us strictly. The second inequality rules out
a competitor with at most $h+r$ rises but too many steps.
-/

namespace Collatz.Credit

open Multiplier

def Matched (c r : Nat) := 2^c<2*3^r ∧ 3^r<2^(c+1)

def byTime (d c x : Nat) := ∃ v s, s≤d+c ∧ walk s v=walk d x ∧ Wins v s x d

def byRises (d r x : Nat) := ∃ v s, oddCount s v≤oddCount d x+r ∧
  walk s v=walk d x ∧ Wins v s x d

def capped (d c r x : Nat) := ∃ v s, s≤d+c ∧ oddCount s v≤oddCount d x+r ∧
  walk s v=walk d x ∧ Wins v s x d

variable {d c r x v s a : Nat}

theorem cut_price (l : Matched c r) (b : s<d+c) : 2^s < 3^r*2^d := by
  have w := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) b)
    (by rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_left l.1 (Nat.two_pow_pos d))
  rw [Nat.pow_succ,show 2^d*(2*3^r)=3^r*2^d*2 from by ac_rfl] at w
  exact Nat.lt_of_mul_lt_mul_right w

theorem trim_price (l : Matched c r) (b : s≤d+c) (h : oddCount d x+r<oddCount s v)
    (e : walk s v=walk d x) : capped d c r x := by
  obtain ⟨w,i,g,k,y⟩ := trim h
  refine ⟨w,i,by omega,Nat.le_of_eq k,y.trans e,Or.inl ?_⟩
  rw [k,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (cut_price l (by omega)) (Nat.pow_pos (by decide))

theorem no_later (l : Matched c r) (b : oddCount s v≤oddCount d x+r)
    (h : Wins v s x d) : s≤d+c := by
  apply Nat.le_of_not_gt
  intro u
  have w : 3^oddCount s v*2^d<3^oddCount d x*2^s := by
    calc
      _ ≤ 3^(oddCount d x+r)*2^d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b)
      _ < 3^oddCount d x*2^(d+c+1) := by
        rw [Nat.pow_add 3,Nat.add_assoc,Nat.pow_add 2 d,Nat.mul_assoc,Nat.mul_comm (2^d)]
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right l.2 (Nat.two_pow_pos d))
          (Nat.pow_pos (by decide))
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u)
  unfold Wins Prefer at h
  omega

theorem time_cap (l : Matched c r) (d x : Nat) : byTime d c x ↔ capped d c r x := by
  constructor
  · rintro ⟨v,s,b,e,w⟩
    rcases Nat.lt_or_ge (oddCount d x+r) (oddCount s v) with h|h
    · exact trim_price l b h e
    exact ⟨v,s,b,h,e,w⟩
  rintro ⟨v,s,b,_,e,w⟩
  exact ⟨v,s,b,e,w⟩

theorem clocks (l : Matched c r) (d x : Nat) : byTime d c x ↔ byRises d r x := by
  rw [time_cap l]
  constructor
  · rintro ⟨v,s,_,h,e,w⟩
    exact ⟨v,s,h,e,w⟩
  rintro ⟨v,s,h,e,w⟩
  exact ⟨v,s,no_later l h w,h,e,w⟩

end Collatz.Credit
