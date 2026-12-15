import Collatz.TwelveTrace
import Collatz.FiveSharp
import Collatz.LapColumns

/-!
# Getting into the interval

It remains to justify our assumptions about the
machine. The cases $b=0,1,2$ cannot arise. A lap
missing bit $b$ projects to a lap of the smaller
machine and preserves the occurrence of overflow
by [Chapter 62](Chapter62.html). All three small
machines stop (`Twelve.tiny`).

If $y<2^b$, then $T(y)<2^{b+1}$. A next value
with bit $b$ clear therefore still lies below
$2^b$. On a lap every state will be seen again,
so one such input rules out all overflows. This
proves the lower bound (`Twelve.height`) and
finishes the classification of the seven-step
pattern on the larger lap (`Twelve.rigid`).
-/

namespace Collatz.Twelve

open Digit Wrap Overflow

def Pair (b : Nat) : Prop :=
  ∃ x p, 0<p ∧ orbit (machine (b+12)) p x=x ∧ 0<Overflow.count (b+12) p x ∧
    Five.missing b (b+12) p x

variable {b B x p : Nat}

theorem tiny {a : Nat} (s : a<3) : Ends a := by
  have q : ∀ k<3, ∀ r<2^(k+1), ∃ i≤6, orbit (step (k+1)) i r≤1 := by decide +kernel
  intro r l
  obtain ⟨i,_,t⟩ := q a s r l
  exact ⟨i,t⟩

theorem height (h : orbit (machine B) p x=x) (l : 0<p) (u : b<B)
    (m : Five.missing b B p x) (q : 0<Overflow.count B p x) (i : Nat) :
    2^b≤orbit (machine B) i x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt u)
  apply Nat.le_of_not_lt
  intro s
  have all := Five.all_missing h l m
  obtain ⟨k,g⟩ := (show Periodic (machine (b+j)) x from ⟨p,l,h⟩).back i
  have v : Gap.Clear b j k (orbit (machine (b+j)) i x) := by
    intro n _
    rw [← orbit_add]
    exact all _
  have low : x<2^b := g ▸ Gap.low_after v s
  obtain ⟨t,_,r⟩ := (hit_iff _ _ _).mp q
  have d := Gap.low_after (show Gap.Clear b j t x from fun n _ => all n) low
  have g' : 2^b*2≤2^(b+j) := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold machine T at *
  split at r <;> omega

theorem rigid (h : orbit (machine (b+12)) p x=x) (l : 0<p)
    (q : 0<Overflow.count (b+12) p x) (m : Five.missing b (b+12) p x) :
    ∃ i, let y := orbit (machine (b+12)) i x
         orbit (machine (b+12)) 7 y=y ∧ parities (b+12+1) 7 y=Width.seven := by
  by_cases s : b<3
  · obtain ⟨i,g,e⟩ := Five.required h l (by omega : b<b+12) q (tiny s)
    exact False.elim (by rw [m i g] at e;contradiction)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt s)
  rw [Nat.add_comm 3] at *
  have v : inside a x := by
    intro i
    refine ⟨height h l (by omega) m q i,?_,Five.all_missing h l m i⟩
    have r := (rotated h i).1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
    rw [← r,orbit_succ]
    exact Wrap.lower
  obtain ⟨i,g⟩ := zero_phase v
  exact ⟨i,seven (v.after i) g l (rotated h i).1⟩

end Collatz.Twelve
