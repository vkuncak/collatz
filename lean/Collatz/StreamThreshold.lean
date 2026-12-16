import Collatz.StreamClock
import Collatz.Extremal

/-!
# Chapter overview

The cost of an exact abstraction depends on what we want to
observe. In a multiplication component there are $q=3^h$ possible
carries, but we may only want to know whether the carry has
reached a threshold $a$ after a word of input bits. Which carries
can safely share a state for every possible continuation?

[Bouajjani, Habermehl and Vojnar](related-work.html#ref-bhv2004)
suggest comparing states by their languages up to a bounded
length, then refining. For the carry threshold we can write down
**each refinement**. Starting at $a$, double modulo $q$. Draw a
cut just before each visited carry. These cuts partition the
carries into intervals. Each new cut splits exactly one interval
until the sequence repeats.

The first theorem calculates the cut at one length
(`Cuts.threshold`). Later we replace the threshold by an arbitrary
observation (`Cuts.Change`). The same doubling process will tell
us which distinctions must survive. We compare the carry values
as an observer would after any word. We do not require preserving
the binary digits emitted along the way.
-/

/-!
# Pulling a threshold back through a word

If $v$ is the number written by $n$ input bits, the new carry
(`Cuts.advance`) is $\lfloor(c+qv)/2^n\rfloor$. It is at least
$a$ just when $c\ge 2^n a-qv$. There is only one possible cut
inside the bank. With $q=9$ and $a=3$ the sequence is $3,6,3,6,\ldots$.
The three intervals are enough. With $a=1$ the cuts are
$1,2,4,8,7,5$ before the first repeat. Now seven intervals are needed.
-/

namespace Collatz.Cuts

def advance (q n v c : Nat) := (c+q*v)/2^n

theorem one_bit (q b c : Nat) : advance q 1 b c = Hardware.next q c b := rfl

theorem next_bit (q n b v c : Nat) :
    advance q (n+1) (v+2^n*b) c = Hardware.next q (advance q n v c) b := by
  unfold advance Hardware.next
  rw [Nat.mul_add,Nat.mul_left_comm q (2^n),← Nat.add_assoc,Nat.pow_succ,
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]

variable {q n a x y v : Nat}

theorem fits (l : x<q) (w : v<2^n) : advance q n v x<q := by
  have le := Nat.mul_le_mul_left q w
  rw [Nat.mul_succ] at le
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr (by omega)

theorem monotone (q n v : Nat) (le : x≤y) : advance q n v x≤advance q n v y :=
  Nat.div_le_div_right (Nat.add_le_add_right le _)

theorem splits (l : y<q) (w : advance q n v x<a) (e : a≤advance q n v y) :
    x<(2^n*a)%q ∧ (2^n*a)%q≤y := by
  have f := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mp w
  have g := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mp e
  rw [Nat.mul_comm a] at f g
  let t := 2^n*a-q*v
  have eq : 2^n*a=t+q*v := by unfold t; omega
  have ht : t<q := by unfold t; omega
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  unfold t; omega

theorem pull (h : a<q) (i : x<(2^n*a)%q) (j : (2^n*a)%q≤y) :
    let v := (2^n*a)/q
    v<2^n ∧ advance q n v x<a ∧ a≤advance q n v y := by
  intro v
  have p : 0<q := by omega
  have eq : (2^n*a)%q+q*v=2^n*a := Nat.mod_add_div _ _
  refine ⟨(Nat.div_lt_iff_lt_mul p).mpr (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)),
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr ?_,
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr ?_⟩ <;>
    rw [Nat.mul_comm a] <;> omega

theorem threshold (n : Nat) (l : y<q) (h : a<q) :
    (∃ v, v<2^n ∧ advance q n v x<a ∧ a≤advance q n v y) ↔
      x<(2^n*a)%q ∧ (2^n*a)%q≤y := by
  constructor
  · rintro ⟨v,_,w,e⟩
    exact splits l w e
  · rintro ⟨i,j⟩
    exact ⟨_,pull h i j⟩

end Collatz.Cuts
