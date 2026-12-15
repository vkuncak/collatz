import Collatz.ScoreBridge
import Collatz.WrapBudget

/-!
# What would be enough for bit 63?

For the 64-bit program the exact inequality
(`Digit.horizon64`) has a stronger test at
one length (`Digit.thin_iff`).

**Theorem.** Termination for every unsigned word
is equivalent to the existence of a length $n$
such that every positive exact start missing bit 63
on its first $n$ inputs satisfies
$$
                    401h_n<253n .
$$

Why can we raise the fraction from $32/53$ to
$253/401$? The 32-bit exact height check tells
us that every term on a nonterminating machine
path is above $2^{32}$. We can use the tighter
height comparison from [Chapter 52](Chapter52.html).
The least failure never drops, so $401h_i\ge253i$
at every prefix.

Lifting it to exact arithmetic gives entire
progressions satisfying these lower bounds
up to any prescribed $n$. On each such progression
the exact value also stays strictly **above its
own start** at every positive time through
$\min(n,125742)$ (`Digit.failure64`). For this
last claim we used the finite power comparison
in [Chapter 48](Chapter48.html).

**Open question.** Does this length $n$ exist?
The equivalence gives no small value to try.
An estimate on the fraction of exceptional
starts would need to rule out even a single
such progression.
-/

namespace Collatz.Digit

open Wrap

def Thin (n : Nat) : Prop := ∀ x > 0, hits 63 T n x=0 → 401*oddCount n x < 253*n

theorem FirstBad.dense {x : Nat} (a : FirstBad 63 x) (t : Nat) :
    253*t ≤ 401*odds 64 t x := by
  have h : High (step 64) t x := by
    intro i _
    have := lower_limit a.1 i
    omega
  have e := allowance (f:=step 64) (k:=0) (fun _ => Nat.mod_le _ _) h
    (by rw [Nat.pow_zero,Nat.one_mul];exact a.low t)
    (Nat.lt_trans (by decide : 0<2^32) (lower_limit a.1 t))
  rwa [wrap_count,Nat.mul_zero,Nat.add_zero] at e

theorem failure64 (no : ¬Ends 63) :
    ∃ r < 2^63, ∀ n k, let y := seed 63 r n + 2^(64+n)*k
      ZeroRun 63 n y ∧ (∀ i ≤ n, 253*i ≤ 401*oddCount i y) ∧
        (∀ i ≤ n, 0<i → i≤125742 → y<walk i y) := by
  obtain ⟨r,a⟩ := least_exists no
  refine ⟨r,a.word,fun n k => ?_⟩
  let y := seed 63 r n + 2^(64+n)*k
  obtain ⟨z,o⟩ := copy_all a.word n k
  refine ⟨z,fun i h => by rw [o i h];exact a.dense i,?_⟩
  intro i lim p u
  have d : rises i r ≤ odds 64 i r := (Wrap.weight a.word).1
  have q : 2^i<3^oddCount i y := by
    rw [o i lim]
    exact Nat.lt_of_lt_of_le (profitable a.word a.1 p u (a.low i))
      (Nat.pow_le_pow_right (by decide) d)
  have v : 0<y := by
    have eq : y%2^64=r :=
      realize (b:=63) (r:=r) (Nat.lt_trans a.word (by decide)) n k 0 (by omega)
    have w := Nat.mod_le y (2^64)
    have := a.seven
    omega
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right q v) (TwoSided.backward i y))

theorem thin_iff : Ends 63 ↔ ∃ n, Thin n := by
  constructor
  · intro h
    obtain ⟨B,c⟩ := (missing_test (by decide : 0<63)).mp h
    refine ⟨401*B/62+1,fun x p z => ?_⟩
    have := c x p _ z
    omega
  rintro ⟨n,h⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,_,u⟩ := failure64 bad
  obtain ⟨z,d,_⟩ := u n 1
  have p : 0<seed 63 r n + 2^(64+n)*1 :=
    Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
  exact Nat.not_lt_of_ge (d _ (Nat.le_refl _)) (h _ p z.absent)

end Collatz.Digit
