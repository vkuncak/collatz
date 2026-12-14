import CollatzAnalysis.PathCounts

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# Counting paths with a bounded number of loops

For a zero loop budget we will have only finitely many paths
in total. For a positive budget k+1 we count paths of each
length n by a constant times (n+1)^k. At a loop the number
of ways to leave it increases by one summation over time.
-/

def grows : ℕ → (ℕ → ℕ) → Prop
  | 0, f => ∃ C, ∀ n, ∑ i ∈ range n, f i ≤ C
  | k+1, f => ∃ C, ∀ n, f n ≤ C*(n+1)^k

theorem grows_prefix {k : ℕ} {f : ℕ → ℕ} (p : grows k f) :
    ∃ C, ∀ n, ∑ i ∈ range n, f i ≤ C*(n+1)^k := by
  cases k with
  | zero => simpa [grows] using p
  | succ k =>
    obtain ⟨C,h⟩ := p
    refine ⟨C,fun n => ?_⟩
    calc
      _ ≤ ∑ _ ∈ range n, C*(n+1)^k := by
        refine sum_le_sum fun i hi => (h i).trans ?_
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.succ_le_succ (mem_range.mp hi).le) _)
      _ = C*(n+1)^k*n := by simp [mul_comm]
      _ ≤ C*(n+1)^(k+1) := by
        rw [pow_succ,← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem grows_zero (k : ℕ) : grows k (fun _ => 0) := by
  cases k <;> simp [grows]

theorem grows_add {k : ℕ} {f g : ℕ → ℕ} (p : grows k f) (q : grows k g) :
    grows k (fun n => f n+g n) := by
  cases k with
  | zero =>
    obtain ⟨A,a⟩ := p
    obtain ⟨B,b⟩ := q
    exact ⟨A+B,fun n => by rw [sum_add_distrib];exact Nat.add_le_add (a n) (b n)⟩
  | succ k =>
    obtain ⟨A,a⟩ := p
    obtain ⟨B,b⟩ := q
    exact ⟨A+B,fun n => by rw [add_mul];exact Nat.add_le_add (a n) (b n)⟩

theorem grows_sum {α : Type} {s : Finset α} {k : ℕ} {g : α → ℕ → ℕ}
    (p : ∀ a ∈ s, grows k (g a)) :
    grows k (fun n => ∑ a ∈ s, g a n) := by
  induction s using Finset.induction_on with
  | empty => simpa using grows_zero k
  | @insert a s ha ih =>
    have q := grows_add (p a (mem_insert_self a s)) (ih fun b hb => p b (mem_insert_of_mem hb))
    simpa only [sum_insert ha] using q

theorem grows_next {k : ℕ} {f g : ℕ → ℕ} (p : grows k g)
    (e : ∀ n, f (n+1) = g n) : grows k f := by
  cases k with
  | zero =>
    obtain ⟨C,h⟩ := p
    refine ⟨C+f 0,fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ',show (fun i => f (i+1))=g from funext e]
      exact Nat.add_le_add_right (h n) _
  | succ k =>
    obtain ⟨C,h⟩ := p
    refine ⟨C+f 0,fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [e]
      exact (h n).trans (Nat.mul_le_mul (Nat.le_add_right ..)
        (Nat.pow_le_pow_left (Nat.le_succ _) _))

theorem grows_repeat {k : ℕ} {f g : ℕ → ℕ} (p : grows k g)
    (e : ∀ n, f (n+1)=f n+g n) : grows (k+1) f := by
  obtain ⟨C,h⟩ := grows_prefix p
  refine ⟨f 0+C,fun n => ?_⟩
  have r : f n = f 0 + ∑ i ∈ range n, g i := by
    induction n with
    | zero => simp
    | succ n ih => rw [e,ih,sum_range_succ,add_assoc]
  rw [r,add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (h n)

theorem path_bound {d : ℕ} {s : PairState} {k : ℕ} (b : bounded d s)
    (a : aligned s) (n : s.q≠0) (p : room s k) : grows k (continuations s) := by
  induction s using WellFounded.induction (measure (pairRank d)).wf generalizing k with
  | h s ih =>
    have sub : ∀ t ∈ children s, s≠t → ∀ j, room t j → grows j (continuations t) := by
      intro t ht ne j u
      have m := mem_children.mp ht
      exact ih t (move_rank b m ne) (move_bound b m) (move_aligned m a)
        (fun z => n (move_zero m a z).2) u
    by_cases l : Loops s
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (room_pos l p).ne'
      have own := mem_children.mpr ((loop_iff s).mpr l)
      have z : ∀ t ∈ (children s).erase s, grows j (continuations t) := by
        intro t ht
        obtain ⟨ne,u⟩ := mem_erase.mp ht
        exact sub t u ne.symm j (room_spent b a n l (mem_children.mp u) ne.symm p)
      apply grows_repeat (grows_sum z)
      intro i
      rw [cont_succ]
      exact (add_sum_erase (children s) (fun t => continuations t i) own).symm
    · have z : ∀ t ∈ children s, grows k (continuations t) := by
        intro t ht
        have ne : s≠t := by
          intro g
          subst t
          exact l ((loop_iff s).mp (mem_children.mp ht))
        exact sub t ht ne k (room_move (mem_children.mp ht) p)
      exact grows_next (grows_sum z) (cont_succ s)

theorem matching_grows (b : ℕ) : grows (b/4+1) (fun h => (matching (b+1) h).card) := by
  let f (i n : ℕ) := if 3 ∣ Fibers.num (b+2) i 0 then
    continuations (nextPair 0 (b+2) i) n else 0
  have eq : (fun h => (matching (b+1) h).card) =
      (fun h => ∑ i ∈ range (b+2), f i h) :=
    funext (matching_size (b+1))
  rw [eq]
  apply grows_sum
  intro i hi
  by_cases ok : 3 ∣ Fibers.num (b+2) i 0
  · have le := mem_range.mp hi
    have m : Move ⟨b+2,b+2,0⟩ (nextPair 0 (b+2) i) :=
      move_iff.mpr ⟨le_rfl,le.le,ok,rfl⟩
    have w := first_move le m
    have r := room_first le m
    rw [Nat.add_sub_cancel] at r
    have u : bounded (b+2) ⟨b+2,b+2,0⟩ := ⟨le_rfl,le_rfl,Nat.zero_le _⟩
    simp only [f,ok,ite_true]
    exact path_bound (move_bound u m) w.2.1 w.2.2 r
  · simpa only [f,ok,ite_false] using grows_zero (b/4+1)

theorem overlap_upper (b : ℕ) :
    ∃ C, ∀ h, (overlap (b+1) h).card ≤ C*(h+1)^(b/4) := by
  obtain ⟨C,u⟩ := matching_grows b
  exact ⟨C,fun h => (overlap_le_pairs (b+1) h).trans (u h)⟩

end

end CollatzAnalysis.Collisions
