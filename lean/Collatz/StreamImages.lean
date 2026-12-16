import Collatz.StreamRobdd

/-!
# Forget the starts when their paths meet

Suppose we know convergence below $L$ and want it up to
$2L-1$. Put everything below $L$ into a known set $K$.
We allow 0 as a harmless extra value. Also put a few steps
of the orbits from $K$ into $K$ (`Obdd.credit`). A visit to
any of these heights can discharge a new start.

Now put the band $[L,2L)$ into a set $U$, remove $K$ and
repeat
$$
                     U\gets T(U)\setminus K .
$$
Each surviving entry is a **height**, possibly shared by
many starts. Different paths that meet can be merged because
we only ask about reaching 1. A check for dropping below
the original start would have to remember which start.

The required conclusion about the band is equivalent to
convergence on the remaining set at **any** stage
(`Obdd.frontier_iff`). In particular, if the set becomes
empty we are done. The argument allows arbitrary extra
known heights as long as their convergence has been proved.
-/

namespace Collatz.Obdd

open Basin

def Verified (P : Predicate) := ∀ x, 0<x → P x → reaches x

def image (P : Predicate) (y : Nat) := ∃ x, P x ∧ T x=y

def remove (P K : Predicate) (x : Nat) := P x ∧ ¬K x

def credit (P : Predicate) : Nat → Predicate
  | 0 => P
  | c+1 => fun y => credit P c y ∨ image (credit P c) y

def frontier (P K : Predicate) : Nat → Predicate
  | 0 => remove P K
  | t+1 => remove (image (frontier P K t)) K

variable {P K : Predicate}

theorem image_iff : Verified (image P) ↔ Verified P := by
  constructor
  · exact fun h x p e => (reaches_invariant x).mp (h _ (T_pos p) ⟨x,e,rfl⟩)
  rintro h _ p ⟨x,e,rfl⟩
  apply (reaches_invariant x).mpr
  apply h x _ e
  rcases Nat.eq_zero_or_pos x with rfl|a
  · contradiction
  exact a

theorem remove_iff (safe : Verified K) : Verified (remove P K) ↔ Verified P := by
  constructor
  · intro h x p a
    by_cases k : K x
    · exact safe _ p k
    exact h _ p ⟨a,k⟩
  exact fun h x p e => h x p e.1

theorem credit_ok (h : Verified P) (c : Nat) : Verified (credit P c) := by
  induction c with
  | zero => exact h
  | succ c ih =>
    intro x p a
    rcases a with e|e
    · exact ih x p e
    · exact image_iff.mpr ih x p e

theorem frontier_iff (h : Verified K) (t : Nat) :
    Verified (frontier P K t) ↔ Verified P := by
  induction t with
  | zero => exact remove_iff h
  | succ t ih => rw [frontier,remove_iff h,image_iff,ih]

theorem band {L c t : Nat} (small : Verified (·<L))
    (empty : ∀ x, ¬frontier (fun u => L≤u ∧ u<2*L) (credit (·<L) c) t x) :
    Verified (·<2*L) := by
  have h : Verified (fun u => L≤u ∧ u<2*L) :=
    (frontier_iff (credit_ok small c) t).mp (fun x _ e => False.elim (empty x e))
  intro x p l
  rcases Nat.lt_or_ge x L with a|a
  · exact small x p a
  exact h x p ⟨a,l⟩

end Collatz.Obdd
