import Collatz.ScreenDeadline
import Collatz.ReachRight
import Collatz.SharedPrefix

/-!
# Chapter overview

There is a shortcut for a **count** that would be expensive
for a list. Take the starts below $2^{64}$. After 64 steps
of the shortcut map (`T`) we can count those still waiting
for a drop by counting parity words. After 65 steps each
word occurs once in a period of length $2^{65}$. We have
only the first half of this period. Which half contains
the word?

We will calculate the place of a word (`DropScan.address`)
by modular addition. This lets us count first drops on
a partial period (`DropScan.drops_by_ranks`). To see why
that would help with convergence, follow an interval of
eight starts through the last lesson. The large example
uses a separate C++ program.
-/

/-!
# Where in the period does a word occur?

Write $h$ for the number of odd inputs (`ResidueProduct.ones`)
in a parity word $w$ of length $t$. The word specifies
the inputs to each step, starting with the original number.
Its affine formula is
$$
      2^t T^t(x)=3^h x+C(w).
$$
The additive term (`ResidueProduct.C`) is independent of $x$.
Since 3 has an inverse modulo every power of two, the only
possible position in $[0,2^t)$ is
$$
             -3^{-h}C(w)\pmod {2^t}.
$$
Call the least nonnegative residue the **address**. The
[parity theorem](Chapter03.html) in the form used here
(`DropScan.address_iff`) says this position also suffices.
It gives one address per word and one word per address.
-/

namespace Collatz.DropScan

open WordGrowth ResidueProduct Coordinated

variable {a b x y t h i k : Nat} {w v u : Word}

def address (w : Word) := binaryRoot (3^ones w) (C w) w.length

theorem address_lt (w : Word) : address w<2^w.length := binaryRoot_lt _ _ _

theorem address_iff (p : x<2^w.length) :
    address w=x ↔ matchesWord x w := by
  rw [address,binaryRoot_eq (odd_three_pow _) p,word_iff,shifted_numerator,
    Nat.dvd_add_iff_left (Nat.dvd_refl (2^w.length))]

theorem realizes_address (w : Word) : matchesWord (address w) w :=
  (address_iff (address_lt w)).mp rfl

theorem address_inj (l : w.length=v.length) (p : address w=address v) : w=v :=
  SharedPrefix.unique_word l (realizes_address w) (p.symm ▸ realizes_address v)

theorem prefix_count (e : matchesWord x w) (l : i≤w.length) :
    oddCount i x=ones (w.take i) := by
  have p : matchesWord x (w.take i) := by
    clear l
    induction i generalizing w x with
    | zero => simp [matchesWord]
    | succ i ih =>
      cases w with
      | nil => exact e
      | cons c w =>
        rw [matchesWord] at e
        exact ⟨e.1,ih e.2⟩
  simpa [Nat.min_eq_left l,count_rises] using word_count ((word_iff ..).mp p)

theorem prefix_address (w : Word) (l : i≤w.length) :
    oddCount i (address w)=ones (w.take i) := prefix_count (realizes_address w) l

theorem word_of_size (p : x<2^t) : ∃ w : Word, w.length=t ∧ address w=x := by
  obtain ⟨w,e,r⟩ := path_word x t
  subst t
  exact ⟨w,rfl,(address_iff p).mpr r.matches⟩

def factor (t h : Nat) := binaryRoot (3^h) 1 t

theorem factor_eq (w : Word) :
    address w=(factor w.length (ones w)*C w)%2^w.length := by
  let A := 3^ones w
  let B := 2^w.length
  let f := factor w.length (ones w)
  have k : B ∣ A*f+1 := binaryRoot_dvd (odd_three_pow _) _ _
  have l : B ∣ A*(f*C w)+C w := by
    rw [← Nat.mul_assoc,← Nat.succ_mul]
    exact Nat.dvd_mul_right_of_dvd k _
  apply (binaryRoot_eq (odd_three_pow _) (Nat.mod_lt _ (Nat.two_pow_pos _))).mpr
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd l

end Collatz.DropScan
