import Collatz.Basic

/-!
# A finite obstruction to ranking by binary substring counts

## How local pattern counts can lose order

The two integers $2101375$ and $2130047$ have the same binary length and the
same first and last six bits. They also have identical counts of **every
overlapping substring through length seven**, both in the binary strings and
with boundary markers added. If we omit the initial bit between the markers,
the counts still agree through length six. These data form the profile
(`WindowRank.profile`).

The second integer is reached from the first in 19 shortcut steps. Every input
along that path is at least $1420031$ (`WindowRank.segment`). A label computed
only from the profile would start and finish equal (`WindowRank.profile_eq`).
No well-founded order, even on ordinals, can let it decrease strictly at every
step above a cutoff at most $1420031$ (`WindowRank.no_rank`).

This witness fixes both the information available to the label and the steps
at which it must decrease. A test that keeps more order information or
compares only selected visits poses a different question.
-/

namespace Collatz.WindowRank

/-- Ordinary binary digits, most significant first. -/
def digits (n : Nat) : List Nat :=
  (List.range (n.log2+1)).reverse.map fun i => n / 2^i % 2

/-- Use 2 and 3 as distinct left and right markers. -/
def marked (n : Nat) : List Nat := 2 :: digits n ++ [3]

/-- The left marker replaces the leading one in the rewrite convention. -/
def rewriteWord (n : Nat) : List Nat := 2 :: (digits n).tail ++ [3]

/-- All windows of the given length, including overlapping occurrences. -/
def windows (word : List Nat) (d : Nat) : List (List Nat) :=
  (List.range (word.length+1-d)).map fun i => (word.drop i).take d

/-- Number of occurrences of each nonempty pattern of length at most k. -/
def histogram (k : Nat) (word pattern : List Nat) : Nat :=
  if 0 < pattern.length ∧ pattern.length ≤ k then
    (windows word pattern.length).count pattern
  else 0

theorem histogram_eq {a b : List Nat} {k : Nat}
    (perm : ∀ i : Fin k, (windows a (i.val+1)).Perm (windows b (i.val+1))) :
    histogram k a = histogram k b := by
  funext pattern
  unfold histogram
  split
  · rename_i h
    have p := perm ⟨pattern.length-1,by omega⟩
    rw [show (⟨pattern.length-1,by omega⟩ : Fin k).val+1 = pattern.length by simp; omega] at p
    exact p.count_eq _
  · rfl

/-- The recorded parities are in chronological order. -/
theorem segment :
    walk 19 2101375 = 2130047 ∧
    (List.range 19).map (fun i => walk i 2101375 % 2) =
      [1,1,1,1,1,1,1,0,1,0,0,0,0,1,1,1,0,0,1] ∧
    walk 18 2101375 = 1420031 ∧
    ∀ i : Fin 19, 1420031 ≤ walk i.val 2101375 := by
  decide +kernel

private theorem plain_perm : ∀ i : Fin 7,
    (windows (digits 2101375) (i.val+1)).Perm (windows (digits 2130047) (i.val+1)) ∧
    (windows (marked 2101375) (i.val+1)).Perm (windows (marked 2130047) (i.val+1)) := by
  decide +kernel

private theorem rewrite_perm : ∀ i : Fin 6,
    (windows (rewriteWord 2101375) (i.val+1)).Perm (windows (rewriteWord 2130047) (i.val+1)) := by
  decide +kernel

theorem counts {k : Nat} (hk : k ≤ 7) :
    histogram k (digits 2101375) = histogram k (digits 2130047) ∧
    histogram k (marked 2101375) = histogram k (marked 2130047) :=
  ⟨histogram_eq (fun i => (plain_perm ⟨i.val,Nat.lt_of_lt_of_le i.isLt hk⟩).1),
    histogram_eq (fun i => (plain_perm ⟨i.val,Nat.lt_of_lt_of_le i.isLt hk⟩).2)⟩

theorem rewrite_counts {k : Nat} (hk : k ≤ 6) :
    histogram k (rewriteWord 2101375) = histogram k (rewriteWord 2130047) :=
  histogram_eq (fun i => rewrite_perm ⟨i.val,Nat.lt_of_lt_of_le i.isLt hk⟩)

/-- These are the exact limits of this particular pair. Replacing the
leading one by a marker makes it distinguishable one position sooner. -/
theorem distinguishing :
    histogram 8 (digits 2101375) [1,0,0,0,0,0,1,1] = 1 ∧
    histogram 8 (digits 2130047) [1,0,0,0,0,0,1,1] = 0 ∧
    histogram 8 (marked 2101375) [1,0,0,0,0,0,1,1] = 1 ∧
    histogram 8 (marked 2130047) [1,0,0,0,0,0,1,1] = 0 ∧
    histogram 7 (rewriteWord 2101375) [2,0,0,0,0,0,1] = 0 ∧
    histogram 7 (rewriteWord 2130047) [2,0,0,0,0,0,1] = 1 := by
  decide +kernel

/-- Length, first and last six digits, and all three histograms. -/
structure Profile where
  size : Nat
  first : List Nat
  last : List Nat
  plain : List Nat → Nat
  withMarkers : List Nat → Nat
  rewrite : List Nat → Nat

/-- A summary of a binary string by its length, boundary digits and short
substring counts under three conventions. -/
def profile (x : Nat) : Profile :=
  let w := digits x
  ⟨w.length,w.take 6,w.drop (w.length-6),
   histogram 7 w,histogram 7 (marked x),histogram 6 (rewriteWord x)⟩

theorem profile_eq : profile 2101375 = profile 2130047 := by
  obtain ⟨a,b⟩ := counts (k := 7) (by decide)
  have c := rewrite_counts (k := 6) (by decide)
  unfold profile
  dsimp only
  rw [a,b,c]
  rfl

universe u
variable {α : Type u} {r : α → α → Prop}

private theorem chain {x t : Nat} (ρ : Nat → α) (ht : 0 < t)
    (drop : ∀ i, i < t → r (ρ (T (walk i x))) (ρ (walk i x))) :
    Relation.TransGen r (ρ (walk t x)) (ρ x) := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    have first : r (ρ (T x)) (ρ x) := drop 0 (Nat.succ_pos _)
    by_cases z : t = 0
    · subst t
      exact .single first
    · exact .tail (ih (x := T x) (by omega) (fun i hi => drop (i+1) (by omega))) first

/-- If the rank agrees at the ends of a nonempty segment, no well-founded
relation on its values can witness a strict drop at every step. -/
theorem obstruction {x t : Nat} (ρ : Nat → α) (wf : WellFounded r)
    (ht : 0 < t) (same : ρ x = ρ (walk t x)) :
    ¬ ∀ i, i < t → r (ρ (T (walk i x))) (ρ (walk i x)) := by
  intro drop
  have path := chain ρ ht drop
  rw [← same] at path
  have irr : ∀ z, ¬ Relation.TransGen r z z :=
    fun z => wf.transGen.induction (C := fun y => ¬ Relation.TransGen r y y)
      z (fun y ih e => ih y e e)
  exact irr _ path

/-- Even a rank using all the displayed data jointly cannot decrease at
every shortcut step above a cutoff at most 1420031. -/
theorem no_rank (ρ : Profile → α) (wf : WellFounded r) {B : Nat} (hB : B ≤ 1420031) :
    ¬ ∀ x, B ≤ x → r (ρ (profile (T x))) (ρ (profile x)) := by
  intro drop
  apply obstruction (x := 2101375) (t := 19) (fun x => ρ (profile x)) wf (by decide)
  · rw [segment.1,profile_eq]
  · exact fun i hi => drop _ (Nat.le_trans hB (segment.2.2.2 ⟨i,hi⟩))

end Collatz.WindowRank
