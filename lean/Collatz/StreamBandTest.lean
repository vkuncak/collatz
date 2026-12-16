import Collatz.StreamPeriod

/-!
# The coarsest exact decision at each depth

Keep one yes state if the threshold has already been met. Keep
one no state if even rises on all remaining steps could not meet
it. For all other prefixes, store exactly the number of rises
so far and the low $r$ bits of the carry. Theorem
`Bands.exact` proves that we cannot merge any more of these tests.
Here $r$ is the number of unread bits, fixed at this depth.
-/

namespace Collatz.Bands

variable {r h i x y B : Nat}

private theorem necessary (a : live r h B) (le : x≤y)
    (same : test r h x B=test r h y B) : x%2^r=y%2^r := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  have p := translate same
  unfold live at a
  obtain ⟨v,rfl⟩ := minimal (by omega) (by omega) p
  rw [Nat.add_mul_mod_self_left]

theorem live_eq (a : live r h B) (b : live r i B) :
    test r h x B=test r i y B ↔ h=i ∧ x%2^r=y%2^r := by
  constructor
  · intro same
    have e := recover a b same
    subst i
    refine ⟨rfl,?_⟩
    rcases Nat.le_total x y with le|le
    · exact necessary a le same
    · exact (necessary a le same.symm).symm
  · rintro ⟨rfl,e⟩
    exact same_carry e _ _

inductive Key where
  | yes
  | no
  | wait (rises low : Nat)
deriving DecidableEq, Repr

def key (r h c B : Nat) :=
  if B≤h then Key.yes
  else if h+r<B then Key.no
  else Key.wait h (c%2^r)

theorem yes (p : B≤h) : test r h x B=(fun _ => True) := by
  funext u
  exact propext (iff_true_intro (Nat.le_trans p (Nat.le_add_right _ _)))

theorem no (p : h+r<B) : test r h x B=(fun _ => False) := by
  funext u
  have := Pairs.count_bound r (3^h*u+x)
  apply propext
  unfold test
  simp; omega

theorem exact :
    test r h x B=test r i y B ↔ key r h x B=key r i y B := by
  by_cases l : live r h B
  · have e : key r h x B=Key.wait h (x%2^r) := by
      simp [key,Nat.not_le_of_gt l.1,Nat.not_lt_of_ge l.2]
    by_cases m : live r i B
    · rw [live_eq l m,e]
      simp [key,Nat.not_le_of_gt m.1,Nat.not_lt_of_ge m.2]
    · have ne : test r h x B≠test r i y B := by
        intro s
        have a := (live_iff (c:=x)).mp l
        rw [s] at a
        exact m (live_iff.mpr a)
      rw [e]
      simp only [ne,false_iff,key]
      split
      · simp
      · split
        · simp
        · unfold live at m; omega
  · by_cases m : live r i B
    · have ne : test r h x B≠test r i y B := by
        intro s
        have a := (live_iff (c:=y)).mp m
        rw [← s] at a
        exact l (live_iff.mpr a)
      simp only [ne,false_iff,key,Nat.not_le_of_gt m.1,Nat.not_lt_of_ge m.2,ite_false]
      split
      · simp
      · split
        · simp
        · unfold live at l; omega
    · unfold live at l m
      rcases (show B≤h ∨ h+r<B by omega) with u|u <;>
        rcases (show B≤i ∨ i+r<B by omega) with v|v
      · simp [yes u,yes v,key,u,v]
      · simp [yes u,no v,key,u,v,show ¬ B≤i by omega,funext_iff]
      · simp [no u,yes v,key,u,v,show ¬ B≤h by omega,funext_iff]
      · simp [no u,no v,key,u,v,show ¬ B≤h by omega,show ¬ B≤i by omega]

end Collatz.Bands
