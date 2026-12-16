import CollatzAnalysis.StreamEntropy
import CollatzAnalysis.VisitorSize
import CollatzAnalysis.PowerSeparation
import Collatz.StreamSoloClock

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology Real
open scoped Classical
noncomputable section

open Multiplier Obdd DropScan

/-!
# Integer starts in every block

The same set of low addresses works in every full block
above the first one. The intervening $m$ bits need not be
random, even conditionally. In particular they can be all
zero, as they often are near the end of a finite input.
-/

def blockRows (n A : ℕ) (P : ℕ → Prop) :=
  (Ico (2^n*A) (2^n*(A+1))).filter P

def forced (n m : ℕ) := (pool (AllTails Live m) n).image address

variable {n m t A x : ℕ}

theorem in_block {P : ℕ → Prop} : x∈blockRows n A P ↔
    2^n*A≤x ∧ x<2^n*(A+1) ∧ P x := by
  rw [blockRows,mem_filter,mem_Ico,and_assoc]

theorem forced_card (n m : ℕ) :
    (forced n m).card=(pool (AllTails Live m) n).card := by
  apply card_image_iff.mpr
  intro u hu v hv e
  exact address_inj ((mem_pool.mp hu).1.trans (mem_pool.mp hv).1.symm) e

theorem all_blocks (g : 1024≤n) (l : m≤n)
    (p : x∈forced n m) : x<2^n ∧ ∀ A : ℕ, 0<A → Solo (n+m) (x+2^n*A) := by
  obtain ⟨w,h,rfl⟩ := mem_image.mp p
  obtain ⟨len,win⟩ := mem_pool.mp h
  refine ⟨by rw [← len]; exact address_lt w,?_⟩
  intro A b
  have big : 2^n≤address w+2^n*A :=
    (Nat.le_mul_of_pos_right _ b).trans (Nat.le_add_left _ _)
  have safe : ¬Loss (address w+2^n*A) (n+m) := by
    rw [← len]
    exact all_lifts win A
  exact both_clocks safe (slow_visitors safe (lt_of_lt_of_le (by positivity) big)
    ((visitor_room g (by omega) _).trans big))

theorem lower_block (g : 1024≤n) (l : m≤n) (u : t≤n+m) (p : 0<A) :
    (forced n m).card ≤ (blockRows n A (Solo t)).card := by
  apply card_le_card_of_injOn (fun x => x+2^n*A)
  · intro x hx
    obtain ⟨lt,ok⟩ := all_blocks g l hx
    change x+2^n*A∈blockRows n A (Solo t)
    rw [in_block,Nat.mul_succ]
    exact ⟨by omega,by omega,(ok A p).earlier u⟩
  exact fun _ _ _ _ h => Nat.add_right_cancel h

theorem heights (t i n A : ℕ) (l : i≤t) :
    ((blockRows n A (Solo t)).image (walk i)).card=(blockRows n A (Solo t)).card := by
  apply card_image_iff.mpr
  intro x hx y hy e
  exact (in_block.mp hx).2.2.separate (in_block.mp hy).2.2 l e

theorem supplied (n x : ℕ) :
    (OrderWalk.digits n x).length=n ∧ Coordinated.matchesWord x (OrderWalk.digits n x) := by
  obtain ⟨w,l,e⟩ := path_word x n
  rw [← l,OrderWalk.digits_of e.matches]
  exact ⟨rfl,e.matches⟩

def heavy (w : Word) := 2^w.length≤3^ones w

theorem upper_block (p : 0<A) (n : ℕ) :
    (blockRows n A (fun x => ¬Coverage.Drops n x)).card ≤ (pool heavy n).card := by
  apply card_le_card_of_injOn (OrderWalk.digits n)
  · intro x hx
    obtain ⟨lo,_,q⟩ := in_block.mp hx
    obtain ⟨l,h⟩ := supplied n x
    exact mem_pool.mpr ⟨l,match_lower l h ((Nat.le_mul_of_pos_right _ p).trans lo)
      power_gap q⟩
  intro x hx y hy e
  have d (z : ℕ) (u : z∈blockRows n A (fun a => ¬Coverage.Drops n a)) :
      z=address (OrderWalk.digits n z)+2^n*A := by
    obtain ⟨lo,hi,_⟩ := in_block.mp u
    have q : z/2^n=A := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
          (by rwa [Nat.mul_comm (A+1)]))
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [Nat.mul_comm A])
    obtain ⟨l,h⟩ := supplied n z
    rw [position_mod h,l,← q,Nat.mod_add_div]
  exact (d x hx).trans ((congrArg (fun w => address w+2^n*A) e).trans (d y hy).symm)

end
end CollatzAnalysis.Survival
