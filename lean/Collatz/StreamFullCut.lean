import Collatz.StreamDistinguish

/-!
# The full partition for late deadlines

Two low prefixes have the same forward arithmetic when
their number of rises and remaining constant agree
(`Basin.SameColumn`). At every sufficiently late deadline
the test for arrival at 1 distinguishes **exactly** these
columns, for either the exact or the cumulative question.
The upper digits of the distinguishing inputs fit within
the remaining time, one bit per step. The conclusion also
holds with no bound on the high digits.

The number of different rows need not increase at every
date before it settles. In the cumulative machine, after
four low bits the number at dates 12, 13, 14 is 12, 11, 12
(**[NoLean]**, computed by `fixed_cut.py`). The kernel does
check the two particular rows that come together and part
again (`Basin.meet_once`). At date 12 only 15 and at date
14 only $9+16\cdot12$ succeeds in the respective comparisons.
At date 13 the two rows accept exactly the high value zero.
-/

namespace Collatz.Basin

def SameColumn (d x y : Nat) := oddCount d x=oddCount d y ∧ walk d x=walk d y

variable {S : Question} {x y d t : Nat}

theorem SameColumn.symm (e : SameColumn d x y) : SameColumn d y x := ⟨e.1.symm,e.2.symm⟩

theorem SameColumn.same (e : SameColumn d x y) (q : Nat) :
    walk d (x+2^d*q)=walk d (y+2^d*q) := by
  rw [(walk_lift ..).1,(walk_lift ..).1,e.1,e.2]

theorem high_test (a : Between (d+t) S) (l : 5*reserve d≤t) (u : x<2^d) :
    ∃ q, q<2^t ∧ S (x+2^d*q) ∧
      ∀ y, y<2^d → oddCount d x≤oddCount d y → S (y+2^d*q) → SameColumn d y x := by
  have r := WordGrowth.split_count d x
  obtain ⟨q,fit,e,h⟩ := distinguish (column u) (by omega) l
  refine ⟨q,fit,a.1 _ ?_,fun y p m yes => ?_⟩
  · rw [Exact,show walk (d+t) _=walk t (walk d _) from orbit_add ..,(walk_lift ..).1]
    exact e
  · have v := WordGrowth.split_count d y
    have b := (consume d (show 0<t by unfold reserve at l;omega) _).mp (a.2 _ yes)
    rw [(walk_lift ..).1] at b
    exact h _ _ (column p) m (by omega) b

theorem forced (a : Between (d+t) S) (l : 5*reserve d≤t) (u : x<2^d) (v : y<2^d)
    (p : Same S d t x y) : SameColumn d x y := by
  rcases Nat.le_total (oddCount d x) (oddCount d y) with h|h
  · obtain ⟨q,k,yes,c⟩ := high_test a l u
    exact (c y v h ((p q k).mp yes)).symm
  · obtain ⟨q,k,yes,c⟩ := high_test a l v
    exact c x u h ((p q k).mpr yes)

theorem full_cut (l : 5*reserve d≤t) (u : x<2^d) (v : y<2^d) :
    (Same (Exact (d+t)) d t x y ↔ SameColumn d x y) ∧
    (Same (Within (d+t)) d t x y ↔ SameColumn d x y) := by
  have p : 0<t := by unfold reserve at l;omega
  refine ⟨⟨forced (exact_between _) l u v,fun e q _ => ?_⟩,
    ⟨forced (within_between _) l u v,fun e q _ => ?_⟩⟩
  · simp only [Exact,walk,orbit_add]
    rw [show orbit T d _=orbit T d _ from e.same q]
  · rw [consume d p,consume d p,e.same q]

theorem meet_once :
    (¬Within 12 9 ∧ Within 12 15) ∧
    (∀ q, (Within 13 (9+16*q) ↔ q=0) ∧ (Within 13 (15+16*q) ↔ q=0)) ∧
    Within 14 (9+16*12) ∧ ¬Within 14 (15+16*12) := by
  refine ⟨by decide,fun q => ?_,by decide⟩
  change (Within (4+9) (9+2^4*q) ↔ q=0) ∧ (Within (4+9) (15+2^4*q) ↔ q=0)
  rw [consume 4 (by decide : 0<9),consume 4 (by decide : 0<9),
    (walk_lift ..).1,(walk_lift ..).1]
  change (Within 9 (17+27*q) ↔ q=0) ∧ (Within 9 (80+81*q) ↔ q=0)
  by_cases l : q<19
  · have test : ∀ i, i<19 →
        (Within 9 (17+27*i) ↔ i=0) ∧ (Within 9 (80+81*i) ↔ i=0) := by decide +kernel
    exact test q l
  · constructor <;> constructor
    · intro p
      have := largest p
      omega
    · omega
    · intro p
      have := largest p
      omega
    · omega

end Collatz.Basin
