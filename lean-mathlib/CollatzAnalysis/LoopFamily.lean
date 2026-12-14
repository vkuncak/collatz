import CollatzAnalysis.LoopCounts

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# A lower bound with the same exponent

At a loop one can wait for a step or start the three-step
transition. The two choices are disjoint. Induction using
Pascal's identity counts all distributions of extra time.
-/

theorem cont_move {s t : PairState} (m : Move s t) (n : ℕ) :
    continuations t n ≤ continuations s (n+1) := by
  rw [cont_succ]
  exact single_le_sum (f:=fun t => continuations t n)
    (fun _ _ => Nat.zero_le _) (mem_children.mpr m)

theorem wait_step {s t : PairState} (l : Loops s) (m : Move s t) (ne : t≠s) (n : ℕ) :
    continuations s n + continuations t n ≤ continuations s (n+1) := by
  have own := mem_children.mpr ((loop_iff s).mpr l)
  rw [cont_succ,← add_sum_erase _ (fun t => continuations t n) own]
  exact Nat.add_le_add_left (single_le_sum (f:=fun u => continuations u n)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_children.mpr m⟩)) _

theorem wait_switch (k : ℕ) (f : Bool) (n : ℕ) :
    continuations (ledge (k+4) f) (n+2) + continuations (ledge k (!f)) n ≤
      continuations (ledge (k+4) f) (n+3) := by
  obtain ⟨u,v,ne,a,b,c⟩ := switch_loop k f
  exact le_trans (Nat.add_le_add_left ((cont_move c n).trans (cont_move b (n+1))) _)
    (wait_step (ledge_loops _ _) a ne (n+2))

theorem wait_always {s : PairState} (l : Loops s) (n : ℕ) : 1 ≤ continuations s n := by
  induction n with
  | zero => rw [cont_zero]
  | succ n ih => exact ih.trans (cont_move ((loop_iff s).mpr l) n)

theorem many_loops {k r : ℕ} (space : 4*r≤k) (f : Bool) (n : ℕ) :
    (n+r).choose r ≤ continuations (ledge k f) (n+3*r) := by
  induction r generalizing k f n with
  | zero => simpa using wait_always (ledge_loops k f) n
  | succ r ih =>
    obtain ⟨j,z⟩ := Nat.exists_eq_add_of_le (show 4≤k by omega)
    rw [add_comm] at z
    subst k
    have smaller := ih (k:=j) (by omega) (!f)
    induction n with
    | zero =>
      rw [show 0+3*(r+1)=0+3*r+3 by omega]
      exact le_trans (by simpa using smaller 0)
        ((Nat.le_add_left ..).trans (wait_switch j f (0+3*r)))
    | succ n hi =>
      rw [show n+1+(r+1)=(n+1+r)+1 by omega,Nat.choose_succ_succ,
        show n+1+r=n+(r+1) by omega]
      have a := smaller (n+1)
      have b := wait_switch j f (n+1+3*r)
      rw [show n+1+3*r+2=n+3*(r+1) by omega,show n+1+3*r+3=n+1+3*(r+1) by omega] at b
      rw [show n+1+r=n+(r+1) by omega] at a
      rw [add_comm]
      exact (Nat.add_le_add hi a).trans b

theorem first_choices (b n : ℕ) :
    continuations (entrance b) n ≤ (matching (b+1) n).card := by
  have p := (move_iff.mp (entrance_start b)).2.2
  rw [matching_size]
  let f (i : ℕ) := if 3 ∣ Fibers.num (b+2) i 0 then
    continuations (nextPair 0 (b+2) i) n else 0
  have e : continuations (entrance b) n = f b := by
    rw [show f b = continuations (nextPair 0 (b+2) b) n from ite_eq_left_iff.mpr
      (by intro h;exact (h p.1).elim)]
    exact congrArg (fun u => continuations u n) p.2
  rw [e]
  exact single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : b<b+2))

theorem matching_lower (b n : ℕ) (r : ℕ) (space : 4*r≤b) :
    (n+r).choose r ≤ (matching (b+1) (n+3*r+1)).card :=
  (many_loops space false n).trans ((cont_move (entrance_move b) (n+3*r)).trans
    (first_choices b _))

theorem overlap_lower (b n : ℕ) :
    (n+b/4).choose (b/4) ≤
      (2^(b+2)-1)^2 * (overlap (b+1) (n+3*(b/4)+1)).card :=
  (matching_lower b n (b/4) (by omega)).trans (pairs_le_overlap ..)

end

end CollatzAnalysis.Collisions
