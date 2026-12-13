import CollatzAnalysis.Trials
import Collatz.Spacing

/-!
# Choosing a family of suffixes

Use the two blocks 1 and 01^q. Of the u positions choose e for
the second block. This gives binomially many words of equal length,
without a condition relating the choices at different positions.
-/

namespace CollatzAnalysis

open Finset Collatz Collatz.Spacing Collatz.Coordinated Collatz.WordGrowth

/-- Prepend a fall and $q$ rises to the word. -/
def expanded (q : ℕ) (w : List Bool) := false :: (List.replicate q true ++ w)

/-- Choose $e$ of $u$ positions for a fall followed by $q$ rises. Every other
position gives a single rise. -/
def spaced (q : ℕ) : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _+1 => ∅
  | u+1, 0 => {List.replicate (u+1) true}
  | u+1, e+1 =>
      ((spaced q u e).image (expanded q)) ∪
      ((spaced q u (e+1)).image (List.cons true))

theorem spaced_card (q u e : ℕ) : (spaced q u e).card=u.choose e := by
  induction u generalizing e with
  | zero => cases e <;> simp [spaced]
  | succ u ih =>
    cases e with
    | zero => simp [spaced]
    | succ e =>
      have dis : Disjoint ((spaced q u e).image (expanded q))
          ((spaced q u (e+1)).image (List.cons true)) := by
        apply disjoint_left.mpr
        intro w a b
        obtain ⟨v,_,rfl⟩ := mem_image.mp a
        obtain ⟨z,_,h⟩ := mem_image.mp b
        simp [expanded] at h
      have down : Function.Injective (expanded q) := by
        intro v w h
        exact List.append_cancel_left (List.cons.inj h).2
      have up : Function.Injective (List.cons true) := fun _ _ h => (List.cons.inj h).2
      rw [spaced,card_union_of_disjoint dis,card_image_of_injective _ down,
        card_image_of_injective _ up,ih,ih,Nat.choose_succ_succ]

theorem rises_replicate (r : ℕ) : rises (List.replicate r true) = r := by
  induction r with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,rises,ih,Nat.add_comm]

theorem spaced_spec {q u e : ℕ} {w : List Bool} (mem : w ∈ spaced q u e) :
    Blocks q w ∧ w.length=u+q*e ∧ rises w+e=u+q*e := by
  induction u generalizing w e with
  | zero =>
    cases e with
    | zero =>
      have : w=[] := by simpa [spaced] using mem
      subst w
      exact ⟨.nil,by simp,by simp [rises]⟩
    | succ e => simp [spaced] at mem
  | succ u ih =>
    cases e with
    | zero =>
      have : w=List.replicate (u+1) true := by simpa [spaced] using mem
      subst w
      have b := add_rises (q:=q) .nil (u+1)
      rw [List.append_nil] at b
      exact ⟨b,by simp,by simp [rises_replicate]⟩
    | succ e =>
      rw [spaced] at mem
      rcases mem_union.mp mem with mem|mem
      · obtain ⟨v,h,rfl⟩ := mem_image.mp mem
        obtain ⟨b,l,r⟩ := ih h
        refine ⟨.down b,?_,?_⟩
        · simp only [expanded,List.length_cons,List.length_append,List.length_replicate,
            Nat.mul_succ]
          omega
        · simp only [expanded,rises,Bool.toNat_false,rises_append,rises_replicate,Nat.mul_succ]
          omega
      · obtain ⟨v,h,rfl⟩ := mem_image.mp mem
        obtain ⟨b,l,r⟩ := ih h
        refine ⟨.up b,?_,?_⟩
        · rw [List.length_cons,l]; omega
        · simp only [rises,Bool.toNat_true]; omega

theorem spaced_suffixes (q u e : ℕ) : Suffixes (u+q*e) e (spaced q u e) :=
  fun _ mem => (spaced_spec mem).2

end CollatzAnalysis
