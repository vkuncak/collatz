import CollatzAnalysis.FiberWeights
import CollatzAnalysis.CountInterpolation

namespace CollatzAnalysis.Collisions

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Collatz.Fibers Collatz.Neighbors Collatz.WordGrowth

/-!
# A difference lemma for stable counts

Suppose that after taking e forward differences, moving
one step ahead has the same effect as appending one copy
of a fixed letter. Once the count no longer changes under
appending that letter, one more difference vanishes. We
will apply the lemma one digit at a time.
-/

def prefixCount (w : ℕ → ℚ) (d e : ℕ) (u : List ℕ) (h : ℕ) :=
  ∑ v ∈ lists e h, score w d (u++v)

def prefixRun (u : List ℕ) (e k : ℕ) := u ++ List.replicate k e

theorem prefix_add (w : ℕ → ℚ) (d e : ℕ) (u : List ℕ) (k n : ℕ) :
    prefixCount w d (e+1) (prefixRun u (e+1) k) (n+1) =
      prefixCount w d e (prefixRun u (e+1) k) (n+1) +
      prefixCount w d (e+1) (prefixRun u (e+1) (k+1)) n := by
  unfold prefixCount
  rw [sum_step]
  congr 1
  apply sum_congr rfl
  intro v _
  have a : List.replicate (k+1) (e+1) = List.replicate k (e+1) ++ [e+1] := by
    simpa using (List.replicate_append_replicate (n:=k) (m:=1) (a:=e+1)).symm
  simp [prefixRun,a]

theorem prefix_zero (w : ℕ → ℚ) (d : ℕ) (u : List ℕ) (k n : ℕ) :
    prefixCount w d 0 (prefixRun u 0 k) (n+1) =
      prefixCount w d 0 (prefixRun u 0 (k+1)) n := by
  unfold prefixCount
  rw [sum_lists]
  have a : List.replicate (k+1) 0 = List.replicate k 0 ++ [0] := by
    simpa using (List.replicate_append_replicate (n:=k) (m:=1) (a:=(0:ℕ))).symm
  simp [prefixRun,a]

theorem prefix_stable {d e : ℕ} (w : ℕ → ℚ) (ed : e≤d)
    {u : List ℕ} (hu : ∀ a ∈ u, a≤d) :
    prefixCount w d e (prefixRun u e (cap d+1)) =
    prefixCount w d e (prefixRun u e (cap d)) := by
  funext n
  apply sum_congr rfl
  intro v _
  rw [prefixRun,prefixRun,List.append_assoc,List.append_assoc]
  exact score_stable w hu ed (Nat.le_refl _) _

theorem in_run {d e : ℕ} (ed : e≤d) {u : List ℕ} (hu : ∀ a ∈ u, a≤d)
    (k : ℕ) : ∀ a ∈ prefixRun u e k, a≤d := by
  intro a h
  rcases List.mem_append.mp h with v|v
  · exact hu a v
  · rw [(List.mem_replicate.mp v).2]
    exact ed

theorem prefix_diff {d e : ℕ} (w : ℕ → ℚ) (ed : e≤d)
    {u : List ℕ} (hu : ∀ a ∈ u, a≤d) {n : ℕ} (long : (e+1)*cap d ≤ n) :
    diff (e+1) (prefixCount w d e u) n = 0 := by
  have p (v : List ℕ) (i : ℕ) : prefixRun v i 0=v := by simp [prefixRun]
  rw [← p u e]
  induction e generalizing u n with
  | zero =>
    apply propagate 0 0 (cap d) (fun k => prefixCount w d 0 (prefixRun u 0 k))
      (prefix_stable w ed hu) _ (by simpa using long)
    exact fun k h _ => prefix_zero w d u k h
  | succ e ih =>
    apply propagate (e+1) ((e+1)*cap d) (cap d)
      (fun k => prefixCount w d (e+1) (prefixRun u (e+1) k))
      (prefix_stable w ed hu) _ (by rw [Nat.succ_mul] at long; exact long)
    intro k h hh
    have r := shift_add (prefix_add w d e u k) (e+1) h
    have z := ih (by omega) (in_run ed hu k) (n:=h+1) (by omega)
    rw [show prefixRun (prefixRun u (e+1) k) e 0 = prefixRun u (e+1) k by
        simp [prefixRun]] at z
    rw [z,zero_add] at r
    exact r

def threshold (d : ℕ) := (d+1)*cap d

theorem total_diff (w : ℕ → ℚ) (d : ℕ) {n : ℕ} (long : threshold d ≤ n) :
    diff (d+1) (total w d) n=0 := by
  have e : total w d=prefixCount w d d [] := by
    funext h
    exact by_witness w d h
  rw [e]
  exact prefix_diff w (Nat.le_refl _) (by simp) long

end

end CollatzAnalysis.Collisions
