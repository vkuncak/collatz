import Collatz.LapProjection
import Collatz.FiveBefore

/-!
# What a wrapping 64-bit lap must show

We can go around a lap as many times as needed
to look back from a wrapping input. Bits 0 through
15 must appear in the preceding window of 201
inputs including that one (`Five.window`). Bits
52 through 62 must appear by the 46-input test
in [Chapter 60](Chapter60.html).

Among the remaining positions 16 through 51,
any two missing ones are at least twelve apart
(`Five.apart`). Indeed, project to the larger
missing position. The projected lap overflows
and still misses the lower position. Now apply
the eleven-position theorem there.

Only three omissions fit in that interval.
Consequently at least **60 of the 63 usable
positions** appear on a 64-bit lap with a wrap
(`Five.sixty`). The top bit is always zero.

[Chapter 63](Chapter63.html) narrows the interval
to 16 through 50 and increases the separation to
thirteen by classifying the equality case.

**Open question.** Does any such lap exist?
-/

namespace Collatz.Five

open Digit Wrap Overflow

variable {a b c B x p t : Nat}

theorem far (l : 0<p) (h : orbit (machine B) p x=x) (loss : 0<count B p x)
    (m : missing b B p x) (u : b<B) : b+12≤B := by
  apply Nat.le_of_not_gt
  intro near
  obtain ⟨i,d,g⟩ := Gap.wrapped u (by omega) l h loss
  rw [m i d] at g
  contradiction

theorem apart (l : 0<p) (h : orbit (machine B) p x=x) (loss : 0<count B p x)
    (m : missing a B p x) (n : missing b B p x) (v : a<b) (u : b<B) :
    a+12≤b := by
  obtain ⟨r,f⟩ := projects_wrap h l u n loss
  apply far l r f _ v
  intro i g
  rw [projected h l u n,Gap.bit_mod (by omega)]
  exact m i g

theorem window (u : b<16) (s : x<2^63) (l : 200≤t)
    (cross : 2^63≤T (orbit (step 64) t x)) :
    ∃ i≤t, t≤i+200 ∧ bit b (orbit (step 64) i x)=1 := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm] at e
  rw [e,orbit_add] at cross
  have v : orbit (step 64) k x<2^63 := by
    cases k with
    | zero => exact s
    | succ k => rw [orbit_succ];exact Wrap.lower
  obtain ⟨i,g,h⟩ := before u v cross
  exact ⟨k+i,by omega,by omega,by rwa [orbit_add]⟩

theorem middle (l : 0<p) (h : orbit (step 64) p x=x) (loss : 0<count 63 p x)
    (m : missing b 63 p x) (u : b<63) : 16≤b ∧ b≤51 := by
  have f := far l h loss m u
  refine ⟨Nat.le_of_not_gt fun t => ?_,by omega⟩
  obtain ⟨i,d,g⟩ := (hit_iff 63 p x).mp loss
  have a : Periodic (step 64) x := ⟨p,l,h⟩
  obtain ⟨k,v⟩ := (a.forward i).back 200
  rw [orbit_comm,← orbit_add _ i k] at v
  have s : orbit (step 64) (i+k) x<2^63 := by
    have e : orbit (step 64) p (orbit (step 64) (i+k) x)=orbit (step 64) (i+k) x :=
      (rotated h (i+k)).1
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
    rw [← e,orbit_succ]
    exact Wrap.lower
  obtain ⟨j,_,r⟩ := before t s (by rw [v];exact g)
  rw [← orbit_add] at r
  have z := all_missing h l m (i+k+j)
  exact Nat.noConfusion (z.symm.trans r)

def omitted (B p x : Nat) := (List.range B).filter fun b =>
  (List.range p).all fun i => bit b (orbit (machine B) i x)==0

theorem omit_iff : b∈omitted B p x ↔ b<B ∧ missing b B p x := by
  simp [omitted,missing]

theorem sixty (l : 0<p) (h : orbit (step 64) p x=x) (loss : 0<count 63 p x) :
    (omitted 63 p x).length≤3 := by
  have z : (omitted 63 p x).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have u : ∀ b∈omitted 63 p x, b<63 ∧ missing b 63 p x := fun _ a => omit_iff.mp a
  generalize e : omitted 63 p x=L at *
  match L with
  | []|[_]|[_,_]|[_,_,_] => simp
  | a::b::c::d::rest =>
    have A := u a (by simp)
    have B := u b (by simp)
    have C := u c (by simp)
    have D := u d (by simp)
    simp only [List.pairwise_cons,List.forall_mem_cons] at z
    have := apart l h loss A.2 B.2 z.1.1 B.1
    have := apart l h loss B.2 C.2 z.2.1.1 C.1
    have := apart l h loss C.2 D.2 z.2.2.1.1 D.1
    have := middle l h loss A.2 A.1
    have := middle l h loss D.2 D.1
    omega

end Collatz.Five
