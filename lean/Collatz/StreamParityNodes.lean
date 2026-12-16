import Collatz.StreamParityBox

/-!
# Exactly 501 internal nodes at 64 steps

Take $j=0$, so we only compare with the empty path.
At every depth $d$ there is one nonterminal node for
each integer $h$ with
$$
                0\le h\le d,\qquad 2^d\le3^h<2^k .
$$
Every such count is reachable by putting the rises first
(`Survival.realize`). Two distinct counts on this list
accept different numbers of continuations. Even the next
test cannot be skipped. A rise keeps the path alive. A
fall might fail immediately, and if it survives, it leaves
strictly fewer successful continuations than a rise does.

We measure the remaining question on parity suffixes of
length $r$ by ranging over $z<2^r$. Each possible sequence
of $r$ parities occurs exactly once in this range.
-/

namespace Collatz.Obdd

open Survival

def pending (k d h : Nat) := h≤d ∧ 2^d≤3^h ∧ 3^h<2^k

def layer (k d : Nat) := (List.range (d+1)).filter fun h => decide (2^d≤3^h ∧ 3^h<2^k)

def paritySize (k : Nat) := ((List.range k).map (fun d => (layer k d).length)).sum

variable {r d h g k : Nat}

theorem layer_iff : h∈layer k d ↔ pending k d h := by
  simp [layer,pending,Nat.lt_succ_iff]

theorem layer_exact :
    h∈layer k d ↔ ∃ x, x<2^d ∧ needs k d x ∧ oddCount d x=h := by
  rw [layer_iff]
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨x,p,q,u⟩ := realize a b
    exact ⟨x,p,⟨q,by rwa [u]⟩,u⟩
  rintro ⟨x,_,⟨a,b⟩,rfl⟩
  exact ⟨Pairs.count_bound ..,alive a,b⟩

theorem distinct (p : h∈layer (d+r) d) (q : g∈layer (d+r) d) :
    (∀ z, z<2^r → (Safe r d h z ↔ Safe r d g z)) ↔ h=g := by
  obtain ⟨_,a,b⟩ := layer_iff.mp p
  obtain ⟨_,u,_⟩ := layer_iff.mp q
  have no : ¬Good (d+r) h := Nat.not_le_of_gt b
  rw [← parity_iff a u,count_key a u]
  simp [no]

theorem ask (p : h∈layer (d+1+r) d) :
    number r (d+1) h < number r (d+1) (h+1) := by
  obtain ⟨_,a,b⟩ := layer_iff.mp p
  by_cases lo : Good (d+1) h
  · exact strict lo (Nat.lt_succ_self _) (Nat.not_le_of_gt b)
  have hi : Good (d+1) (h+1) := by
    rw [Good,Nat.pow_succ,Nat.pow_succ]
    omega
  have zero : number r (d+1) h=0 := Nat.eq_zero_of_not_pos fun u => lo (positive.mp u)
  rw [zero]
  exact positive.mpr hi

theorem parity64 : paritySize 64=501 := by decide +kernel

end Collatz.Obdd
