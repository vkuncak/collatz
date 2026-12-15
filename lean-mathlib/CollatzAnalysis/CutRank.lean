import CollatzAnalysis.WorstGrowth
import Collatz.DistinctBlocks

/-!
# A catalogue of parity blocks

For a real slope and intercept we study the strict increases
of the rounded-up affine function on the natural numbers.
In the application the slope is log base three of two and
the intercept is minus the phase determined by the best rival.

There are at most k + 1 different blocks of length k. This
standard upper bound for mechanical words only needs an
ordering of the fractional parts, even when there are ties.
We use the rank itself to recover the whole block.
-/

namespace CollatzAnalysis.Survival

open Real Finset Collatz Collatz.ResidueProduct Collatz.Multiplier
open Collatz.FirstRows Filter Topology

noncomputable def staircase (a b : ℝ) (i : ℕ) : ℤ := ⌈i*a+b⌉

noncomputable def slackAt (a b : ℝ) (i : ℕ) : ℝ :=
  staircase a b i-((i:ℝ)*a+b)

theorem slack_range (a b : ℝ) (i : ℕ) :
    0≤slackAt a b i ∧ slackAt a b i<1 := by
  unfold slackAt staircase
  constructor
  · exact sub_nonneg.mpr (Int.le_ceil _)
  · linarith [Int.ceil_lt_add_one ((i:ℝ)*a+b)]

theorem stair_diff (a b : ℝ) (i r : ℕ) :
    staircase a b (i+r)-staircase a b i=⌈(r:ℝ)*a-slackAt a b i⌉ := by
  rw [slackAt,show (r:ℝ)*a-(staircase a b i-((i:ℝ)*a+b))=
    ((↑(i+r:ℕ):ℝ)*a+b)-staircase a b i by push_cast; ring,Int.ceil_sub_intCast]
  rfl

theorem stair_options (a b : ℝ) (i r : ℕ) :
    let d := staircase a b (i+r)-staircase a b i
    ⌊(r:ℝ)*a⌋≤d ∧ d≤⌊(r:ℝ)*a⌋+1 := by
  dsimp
  rw [stair_diff]
  have p := slack_range a b i
  constructor
  · by_contra! g
    have h := Int.ceil_le.mp
      (show ⌈(r:ℝ)*a-slackAt a b i⌉≤⌊(r:ℝ)*a⌋-1 by omega)
    push_cast at h
    linarith [Int.floor_le ((r:ℝ)*a)]
  · rw [Int.ceil_le]
    push_cast
    linarith [Int.lt_floor_add_one ((r:ℝ)*a)]

noncomputable def cutList (a b : ℝ) (i k : ℕ) : Finset ℕ :=
  (range k).filter fun r =>
    ⌊(↑(r+1:ℕ):ℝ)*a⌋ < staircase a b (i+(r+1))-staircase a b i

noncomputable def cutRank (a b : ℝ) (i k : ℕ) := (cutList a b i k).card

theorem rank_le (a b : ℝ) (i k : ℕ) : cutRank a b i k≤k := by
  unfold cutRank cutList
  exact (card_filter_le _ _).trans (card_range _).le

variable {a b : ℝ} {i j k r : ℕ}

theorem cuts_nested (h : slackAt a b i≤slackAt a b j) :
    cutList a b j k⊆cutList a b i k := by
  intro r t
  obtain ⟨l,v⟩ := mem_filter.mp t
  refine mem_filter.mpr ⟨l,lt_of_lt_of_le v ?_⟩
  rw [stair_diff,stair_diff]
  exact Int.ceil_mono (sub_le_sub_left h _)

theorem cuts_equal (h : cutRank a b i k=cutRank a b j k) :
    cutList a b i k=cutList a b j k := by
  rcases le_total (slackAt a b i) (slackAt a b j) with e|e
  · exact (eq_of_subset_of_card_le (cuts_nested e) h.le).symm
  · exact eq_of_subset_of_card_le (cuts_nested e) h.ge

theorem rank_diff (h : cutRank a b i k=cutRank a b j k) (l : r≤k) :
    staircase a b (i+r)-staircase a b i=
      staircase a b (j+r)-staircase a b j := by
  cases r with
  | zero => simp
  | succ r =>
    have w := stair_options a b i (r+1)
    have v := stair_options a b j (r+1)
    have m := Iff.of_eq (congrArg (r ∈ ·) (cuts_equal h))
    simp only [cutList,mem_filter,mem_range,show r<k from l,true_and] at m
    omega

def rising (H : ℕ → ℤ) (i : ℕ) := decide (H i < H (i+1))

theorem rank_recovers (h : cutRank a b i k=cutRank a b j k) (l : r<k) :
    rising (staircase a b) (i+r)=rising (staircase a b) (j+r) := by
  have u := rank_diff h l.le
  have v := rank_diff h (show r+1≤k from l)
  rw [← add_assoc,← add_assoc j] at v
  unfold rising
  exact decide_eq_decide.mpr (by omega)

end CollatzAnalysis.Survival
