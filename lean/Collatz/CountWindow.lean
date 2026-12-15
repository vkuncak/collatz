import Collatz.WordBarrier

/-!
# Two lookups instead of all pairs

Write $m=2^t$ and let $n\le m$ be the end of our
half-open input interval $[0,n)$. Add the first two
contributions modulo $m$ to get $p$, and the last
two to get $s$. We want exactly
$$
                  (p+s)\bmod m < n .
$$
For fixed $p$ the allowed $s$ form a circular interval
of length $n$, beginning at $-p\bmod m$.
For example, with $m=16$, $n=6$ and $p=3$, the
positions are $13,14,15,0,1,2$.

The **rank** at $z$ is the number of entries strictly
below $z$ (`DropScan.below`). In the example the answer
is the list size minus the rank at 13 plus the rank at 3.
The rank formula works also at a wrap, at zero and at
a full period (`DropScan.by_offset`). Repeated entries
are counted with their multiplicities. Lean defines ranks
by their meaning. A sorted list, a running count or a
table of bit counts gives the same information.
-/

namespace Collatz.DropScan

open ResidueProduct

variable {m n p s : Nat} {xs ys : List Nat}

def below (xs : List Nat) (n : Nat) := (xs.filter (fun s => decide (s<n))).length

def byOffset (m n p : Nat) (xs : List Nat) :=
  if p<n then below xs (n-p)+(xs.length-below xs (m-p))
  else below xs (m-p+n)-below xs (m-p)

def tested (m n p : Nat) (xs : List Nat) :=
  (xs.filter (fun s => decide ((p+s)%m<n))).length

theorem one_window (a : p<m) (b : s<m) (u : n≤m) :
    (p+s)%m<n ↔ (s<n-p ∨ (m-p≤s ∧ s<m-p+n)) := by
  by_cases r : p+s<m
  · rw [Nat.mod_eq_of_lt r]
    omega
  have v : p+s-m<m := by omega
  have e : (p+s)%m=p+s-m := by
    conv => lhs; rw [show p+s=p+s-m+m by omega]
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt v]
  omega

private theorem below_le (xs : List Nat) (n : Nat) : below xs n≤xs.length :=
  List.length_filter_le ..

theorem rank_identity (a : p<m) (u : n≤m) (z : ∀ s∈xs, s<m) :
    tested m n p xs + below xs (m-p) =
      if p<n then below xs (n-p)+xs.length else below xs (m-p+n) := by
  induction xs with
  | nil => simp [tested,below]
  | cons y xs ih =>
    specialize ih (fun v r => z v (List.mem_cons_of_mem _ r))
    have b := z y (by simp)
    have x := one_window a b u
    unfold below tested at ih ⊢
    simp only [List.filter_cons,List.length_cons,decide_eq_true_eq]
    by_cases w : p<n
    · rw [ite_eq_left w] at ih ⊢
      split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega
    rw [ite_eq_right w] at ih ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem by_offset (a : p<m) (u : n≤m) (z : ∀ s∈xs, s<m) :
    byOffset m n p xs=tested m n p xs := by
  have r := rank_identity a u z
  have := below_le xs (m-p)
  unfold byOffset
  split <;> split at r <;> omega

def byRanks (m n : Nat) (ys xs : List Nat) :=
  (ys.map (fun p => byOffset m n p xs)).sum

theorem pair_count (u : n≤m) (y : ∀ p∈ys, p<m) (z : ∀ s∈xs, s<m) :
    byRanks m n ys xs=(ys.map (fun p => tested m n p xs)).sum := by
  unfold byRanks
  apply congrArg List.sum
  exact List.map_congr_left (fun p r => by_offset (y p r) u z)

end Collatz.DropScan
