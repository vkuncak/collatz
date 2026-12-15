import Collatz.WrapShare
import CollatzAnalysis.Gelfond.Basic

/-!
# The exceptional binary words

Mark a state if it starts odd and at least 20 of its first
32 inputs are odd. Agreement through step 32 of the parity
word is sufficient here. Its first bit is fixed, and among
31 further parities at least 19 must be odd.

The sum `Machine.tally` counts odd residues giving at least
$j+1$ odd inputs among $n+1$. The two lifts of a residue
have opposite new parities. Therefore the recurrence
`Machine.tally_next` gives the two usual contributions to
a binomial tail. This lets us compute the cardinality of
`Machine.tags` without listing the $2^{32}$ possible inputs.
-/

namespace CollatzAnalysis.Machine

open Collatz Finset

def tally (n j : ℕ) :=
  ∑ x ∈ range (2^(n+1)), if x%2=1 ∧ j+1 ≤ oddCount (n+1) x then 1 else 0

theorem tally_next (n j : ℕ) : tally (n+1) j = tally n j + tally n (j-1) := by
  unfold tally
  rw [pow_succ _ (n+1),mul_two,sum_range_add,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e : (2^(n+1)+i)%2=i%2 := by rw [pow_succ];omega
  have lo : i%2 ≤ oddCount (n+1) i := by rw [oddCount];omega
  have ⟨a,b⟩ := Modification.binary_lifts (n+1) i
  rw [e,add_comm (2^(n+1)),a,b]
  split_ifs <;> omega

theorem tally_zero (j : ℕ) : tally 0 j = if j=0 then 1 else 0 := by
  unfold tally
  rw [show 2^(0+1)=(1:ℕ)+1 by decide,sum_range_succ,sum_range_one]
  simp [oddCount]

def pascal : ℕ → ℕ → ℕ
  | 0, j => if j=0 then 1 else 0
  | n+1, j => pascal n j + pascal n (j-1)

theorem tally_eq (n j : ℕ) : tally n j = pascal n j := by
  induction n generalizing j with
  | zero => rw [tally_zero,pascal]
  | succ n ih => rw [tally_next,ih,ih,pascal]

def marked (x : ℕ) := x%2=1 ∧ 20 ≤ oddCount 32 x

instance (x : ℕ) : Decidable (marked x) :=
  inferInstanceAs (Decidable (x%2=1 ∧ 20 ≤ oddCount 32 x))

def tags := (range (2^32)).filter marked

theorem card_tags : #tags = tally 31 19 := by
  suffices ∀ n j : ℕ,
      #{x ∈ range (2^(n+1)) | x%2=1 ∧ j+1 ≤ oddCount (n+1) x} = tally n j from this 31 19
  intro n j
  simp [tally]

set_option maxHeartbeats 500000 in
theorem count32 : #tags = 301766029 := by
  rw [card_tags,tally_eq]
  simp only [pascal,Nat.reduceSub,Nat.reduceAdd,Nat.reduceEqDiff,↓reduceIte]

theorem tag_mod {x : ℕ} (m : marked x) : x%2^32 ∈ tags := by
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
    by unfold marked at *; rw [Modification.binary_odd_mod];omega⟩

end CollatzAnalysis.Machine