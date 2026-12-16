import CollatzAnalysis.StreamCountTail
import Collatz.StreamRecordCount

namespace CollatzAnalysis.Extra

open Collatz Collatz.ResidueProduct Collatz.Credit Neighbors Survival Table Finset Filter Topology Real
open Collatz.Multiplier hiding stride
open scoped Classical
noncomputable section

/-!
# Bijection between first removals and ordinary winners

For each time $s>0$ store pairs $(k,x)$. The slot $k$
determines the gaps $i,j$. Check only the table at date
$s-i$ as the allowance grows from $j-1$ to $j$. A newly
removed representative gives exactly one ordinary winner
at date $s$, and every such winner has a unique origin.
-/

def valid (s : ℕ) := (range s).filter fun k => (slot k).1≤s

def incoming (s : ℕ) :=
  (valid s).sigma fun k => changes (s-(slot k).1) ((slot k).2-1)

variable {s k x d r : ℕ}

theorem changed_cell : x∈changes d r ↔ Change d r x := by
  simp only [changes,mem_filter,mem_range,Change,NewTrit]

theorem mem_incoming : (⟨k,x⟩ : Σ _ : ℕ, ℕ)∈incoming s ↔ Notice s k x := by
  rw [incoming,mem_sigma,valid,mem_filter,mem_range,changed_cell]
  exact ⟨fun ⟨⟨_,p⟩,q⟩ => ⟨p,q⟩,fun a => ⟨⟨a.range,a.1⟩,a.2⟩⟩

theorem ordinary_cells : x∈cells s 0 ↔ x<2^s ∧ ¬Loss x s := by
  rw [mem_cells,zero_budget,stride,pow_zero,mul_one]

theorem bijection (l : 0<s) : (incoming s).card=(cells s 0).card := by
  have h (t : Σ _ : ℕ, ℕ) (u : t∈incoming s) : Notice s t.1 t.2 :=
    mem_incoming.mp u
  apply card_bij (fun t ht => (h t ht).occurs.choose)
  · intro t ht
    obtain ⟨p,q⟩ := (h t ht).occurs.choose_spec
    exact ordinary_cells.mpr ⟨q,p.1.2.1⟩
  · intro t ht u hu e
    have g := (h t ht).occurs.choose_spec.1
    rw [e] at g
    obtain ⟨a,b⟩ := origin (h t ht) (h u hu) g (h u hu).occurs.choose_spec.1
    exact Sigma.ext a (heq_of_eq b)
  intro v hv
  obtain ⟨b,p⟩ := ordinary_cells.mp hv
  obtain ⟨k,x,t,w⟩ := from_winner p b l
  have a := mem_incoming.mpr t
  exact ⟨⟨k,x⟩,a,((h _ a).occurs.choose_spec.1).unique w⟩

theorem removals (d r : ℕ) : (changes d r).card=3*(cells d r).card-(cells d (r+1)).card := by
  have t := charge_mass 1 d r
  simp only [measured,quota,coin,one_pow,one_add_one_eq_two,sum_const,nsmul_eq_mul] at t
  rw [pow_succ] at t
  field_simp at t
  have h : (↑(changes d r).card:ℝ)+(cells d (r+1)).card=3*(cells d r).card := by
    linarith
  have g : (changes d r).card+(cells d (r+1)).card=3*(cells d r).card := by exact_mod_cast h
  omega

theorem edge_count (l : 0<s) :
    (cells s 0).card=∑ k ∈ valid s,
      (3*(cells (s-(slot k).1) ((slot k).2-1)).card-
         (cells (s-(slot k).1) (slot k).2).card) := by
  rw [← bijection l,incoming,card_sigma]
  apply sum_congr rfl
  intro k _
  rw [removals,Nat.sub_add_cancel (slot_ok k).1.1]

end

end CollatzAnalysis.Extra
