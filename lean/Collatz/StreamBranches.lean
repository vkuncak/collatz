import Collatz.StreamBasinWidth

/-!
# A branching family with a common deadline

Consider only ancestors of 1 prime to three. Every such
target $y$ has two different ancestors of the same kind
exactly four steps earlier.

* Prepend four halvings, starting at $16y$.
* Go backwards through one odd step and whatever halvings
  are needed to have a unit predecessor. This takes at
  most four steps. Pad the remaining time with halvings.

The two choices have different odd counts. Even if different
targets were considered, ancestors reached by distinct choices
of target cannot coincide because forward iteration is a
function. Iteration of this construction gives $2^k$ different
unit starts at exact time $4k$. The proof indexes them by the
integers from 0 through $2^k-1$.
-/

namespace Collatz.Basin

open InverseTime

theorem branches {y : Nat} (p : y%3≠0) (i : Nat) (b : i<2) :
    ∃ x, x%3≠0 ∧ walk 4 x=y ∧ oddCount 4 x=i := by
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact ⟨_,Cuts.unit_mul (Cuts.binary_unit 4) p,skip_halves 4 y⟩
  obtain ⟨s,l,x,_,u,e,r⟩ := unit_predecessor p
  obtain ⟨t,time⟩ := Nat.exists_eq_add_of_le l
  have eq : 4=t+s := by omega
  obtain ⟨a,b⟩ := skip_halves t x
  refine ⟨2^t*x,Cuts.unit_mul (Cuts.binary_unit t) u,?_,?_⟩
  · rw [eq,show walk (t+s) _=walk s (walk t (2^t*x)) from orbit_add ..,a,e]
  · rw [eq,oddCount_add,b,a,r]

def Family (r m : Nat) (a : Nat → Nat) :=
  (∀ i, i<m → a i%3≠0 ∧ Exact r (a i)) ∧
  (∀ i j, i<m → j<m → a i=a j → i=j)

theorem many (k : Nat) : ∃ a, Family (4*k) (2^k) a := by
  induction k with
  | zero =>
    exact ⟨fun _ => 1,fun _ _ => ⟨by simp,rfl⟩,by simp⟩
  | succ k ih =>
    obtain ⟨a,good,inj⟩ := ih
    have exists_x (i : Nat) : ∃ x, i<2^(k+1) →
        x%3≠0 ∧ walk 4 x=a (i/2) ∧ oddCount 4 x=i%2 := by
      by_cases l : i<2^(k+1)
      · rw [Nat.pow_succ] at l
        obtain ⟨x,f⟩ := branches (good (i/2) (by omega)).1 _ (Nat.mod_lt i (by decide : 0<2))
        exact ⟨x,fun _ => f⟩
      · exact ⟨0,fun e => False.elim (l e)⟩
    let f (i : Nat) := Classical.choose (exists_x i)
    have spec (i : Nat) := Classical.choose_spec (exists_x i)
    refine ⟨f,?_,?_⟩
    · intro i l
      have e : walk 4 (f i)=a (i/2) := (spec i l).2.1
      rw [Nat.pow_succ] at l
      refine ⟨(spec i (by rwa [Nat.pow_succ])).1,?_⟩
      rw [Exact,show 4*(k+1)=4+4*k by omega,walk,orbit_add,
        show orbit T 4 (f i)=_ from e]
      exact (good (i/2) (by omega)).2
    · intro i j l r eq
      have y := ((spec i l).2.1.symm.trans (congrArg (walk 4) eq)).trans (spec j r).2.1
      have z := ((spec i l).2.2.symm.trans (congrArg (oddCount 4) eq)).trans (spec j r).2.2
      rw [Nat.pow_succ] at l r
      have := inj _ _ (by omega) (by omega) y
      omega

end Collatz.Basin
