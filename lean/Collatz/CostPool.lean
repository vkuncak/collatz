import Collatz.CostCuts

/-!
# How big can a short list get?

Count all words of cost at most $n$, including the
empty word (`DropScan.pool`). Let $G(n)$ be the count
**plus one**. The first letter, if present, costs 1
or 2. This gives
$$
 G(0)=2,\qquad G(1)=3,\qquad
 G(n+2)=G(n+1)+G(n).
$$
With the usual $F_0=0,F_1=1$ these are $F_{n+3}$.
Lean proves the recursion for the actual size
(`DropScan.pool_size`). We only need the upper bound
$G(n)\le2^{\lfloor25n/36\rfloor+2}$.
To get it, check $G(n+36)\le 2^{25}G(n)$ at
$n=2,3$ and use the same recurrence on both sides
(`DropScan.step_size`). Checking the initial range
then proves the bound for every $n$.
-/

namespace Collatz.DropScan

open ResidueProduct

variable {u v w z y : Word} {q n : Nat}

def pool : Nat → List Word
  | 0 => [[]]
  | 1 => [[],[true]]
  | n+2 => []::((pool (n+1)).map (true::·) ++ (pool n).map (false::·))

theorem charge (c : Bool) (w : Word) : cost (c::w)=(if c then 1 else 2)+cost w := by
  rw [cost_cons,cost_letter]

theorem pool_iff : ∀ (n : Nat) (w : Word), w∈pool n ↔ cost w≤n := fun
  | 0,w => by
    have : w.length≤cost w := Nat.le_add_right _ _
    cases w
    · decide
    rw [List.length_cons] at this
    simp [pool]
    omega
  | 1,w => by
    cases w with
    | nil => decide
    | cons b w =>
      have : w.length≤cost w := Nat.le_add_right _ _
      cases b
      · simp [pool,charge];omega
      cases w
      · decide
      rw [List.length_cons] at this
      simp [pool,charge];split <;> omega
  | n+2,w => by
    cases w with
    | nil => simp [pool,cost]
    | cons b w =>
      cases b <;> simp [pool,charge,pool_iff n,pool_iff (n+1)] <;> omega

def adj : Nat → Nat × Nat
  | 0 => (2,3)
  | n+1 => let r := adj n; (r.2,r.1+r.2)

def gSize (n : Nat) := (adj n).1

theorem plus_two (n : Nat) : gSize (n+2)=gSize n+gSize (n+1) := rfl

theorem pool_size : ∀ n, (pool n).length+1=gSize n := fun
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [pool,List.length_cons,List.length_append,List.length_map,List.length_map,
      plus_two,← pool_size n,← pool_size (n+1)]
    omega

theorem step_size (n : Nat) : gSize (n+2+36) ≤ 2^25*gSize (n+2) := by
  suffices h : gSize (n+2+36) ≤ 2^25*gSize (n+2) ∧
      gSize (n+3+36) ≤ 2^25*gSize (n+3) from h.1
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [show n+1+3+36=n+2+36+2 by omega,plus_two (n+2+36),show n+1+3=n+2+2 by omega,plus_two (n+2),
      Nat.mul_add]
    exact Nat.add_le_add ih.1 ih.2

theorem size_bound (n : Nat) : gSize n≤2^(25*n/36+2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<38
    · exact (show ∀ j<38, gSize j≤2^(25*j/36+2) by decide +kernel) n h
    have l := step_size (n-38)
    rw [show n-38+2+36=n by omega,show n-38+2=n-36 by omega] at l
    have z := Nat.le_trans l (Nat.mul_le_mul_left _ (ih (n-36) (by omega)))
    rwa [← Nat.pow_add,show 25+(25*(n-36)/36+2)=25*n/36+2 by omega] at z

theorem piece_capacity {xs : List Word} (p : ∀ w∈xs, cost w≤q+1) (d : xs.Nodup) :
    xs.length<2^(25*(q+1)/36+2) := by
  have e : xs ⊆ pool (q+1) := fun z h => (pool_iff ..).mpr (p z h)
  have l := d.length_le_of_subset e
  have g := size_bound (q+1)
  rw [← pool_size] at g
  omega

end Collatz.DropScan
