import Collatz.GapSixBound
import Collatz.OverflowSign

/-!
# Application to the unsigned 64-bit loop

Start below $2^{63}$, as is automatic after one
machine step. Suppose an input at time $t\ge45$
makes the **next** numerator overflow. The input
must be at least $2^{62}$. Consider the window
ending **at this input**, before the wrap.

**Theorem.** Each bit from 52 to 62 is set somewhere
among the last 46 values. Except for bit 57 the last
34 suffice (`Gap.window64`). Indeed $63-57=6$ and
$4\cdot3^7\cdot2^{57}<3^{45}$. Missing a bit
would force the input below its place value.

Every lap with an overflow therefore shows all
eleven positions, even if the lap is short
(`Gap.lap64`). We may read around it repeatedly.
The local result also applies to paths that later
exit. Existence of a wrapped 64-bit cycle remains
**open here**.
-/

namespace Collatz.Gap

open Digit Wrap Overflow

variable {b B j x n t p : Nat}

theorem max_delay (limit : j≤11) (neq : j≠6) : delay b j≤33 := by
  rw [delay,ite_eq_right neq]
  unfold bound
  split <;> decide

theorem closes (gap : 0<j) (limit : j≤11)
    (l : (if j=6 then b+6 else 33)≤n) (z : ZeroRun b n x) (w : ZeroRun (b+j) n x) :
    walk n x%2^(b+j+1)<2^b := by
  refine exact_low checked gap limit (Nat.le_trans ?_ l) z w
  split
  · rename_i h
    rw [delay,ite_eq_left h]
    exact Nat.le_refl _
  · exact max_delay limit (by assumption)

theorem recent (gap : 0<j) (limit : j≤11)
    (size : x<2^(b+j)) (l : delay b j ≤ n)
    (hi : 2^b ≤ orbit (machine (b+j)) n x) :
    ∃ i≤n, bit b (orbit (machine (b+j)) i x)=1 := by
  apply Classical.byContradiction
  intro none
  apply Nat.not_lt_of_ge hi (settle checked gap limit size l ?_)
  intro i u
  have p : bit b (orbit (machine (b+j)) i x)≠1 := fun h => none ⟨i,u,h⟩
  change bit b (orbit (machine (b+j)) i x)=0
  unfold bit at *
  omega

theorem nearby {B : Nat} (lo : b<B) (lim : B≤b+11)
    (size : x<2^B) (l : delay b (B-b)≤n)
    (hi : 2^b ≤ orbit (machine B) n x) :
    ∃ i≤n, bit b (orbit (machine B) i x)=1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lo)
  rw [Nat.add_sub_cancel_left] at l
  exact recent (by omega) (by omega) size l hi

theorem before64 (lo : 52≤b) (hi : b≤62) (size : x<2^63)
    (l : (if b=57 then 45 else 33)≤n)
    (cross : 2^63 ≤ T (orbit (step 64) n x)) :
    ∃ i≤n, bit b (orbit (step 64) i x)=1 := by
  have high : 2^b ≤ orbit (step 64) n x := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) hi
    unfold T at cross
    split at cross <;> omega
  by_cases h : 63-b=6
  · have e : b=57 := by omega
    subst b
    apply Classical.byContradiction
    intro none
    refine Nat.not_lt_of_ge high (six57 size l ?_)
    intro i u
    have p : bit 57 (orbit (step 64) i x)≠1 := fun k => none ⟨i,u,k⟩
    change bit 57 (orbit (step 64) i x)=0
    unfold bit at *
    omega
  exact nearby (B:=63) (by omega) (by omega) size
    (Nat.le_trans (max_delay (by omega) h) (by split at l <;> omega)) high

theorem window64 (lo : 52≤b) (hi : b≤62) (size : x<2^63)
    (l : (if b=57 then 45 else 33)≤t)
    (cross : 2^63 ≤ T (orbit (step 64) t x)) :
    ∃ i≤t, t≤i+(if b=57 then 45 else 33) ∧ bit b (orbit (step 64) i x)=1 := by
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm] at e
  rw [e,orbit_add] at cross
  have v : orbit (step 64) u x<2^63 := by
    cases u with
    | zero => exact size
    | succ u => rw [orbit_succ];exact lower
  obtain ⟨i,h,g⟩ := before64 lo hi v (Nat.le_refl _) cross
  exact ⟨u+i,by omega,by omega,by rwa [orbit_add]⟩

theorem periodic_hit (lo : b<B) (lim : B≤b+11) (pos : 0<p)
    (lap : orbit (machine B) p x=x)
    (large : ∃ i<p, 2^b≤orbit (machine B) i x) :
    ∃ i<p, bit b (orbit (machine B) i x)=1 := by
  obtain ⟨i,u,h⟩ := large
  let d := delay b (B-b)
  have r : Periodic (machine B) x := ⟨p,pos,lap⟩
  let y := orbit (machine B) i x
  obtain ⟨k,v⟩ := (r.forward i).back d
  have s : orbit (machine B) k y < 2^B := by
    have e := (rotated lap i).1
    have a := (rotated e k).1
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    unfold y
    rw [← a,orbit_succ]
    exact lower
  have h' : 2^b≤orbit (machine B) d (orbit (machine B) k y) := by rw [orbit_comm];exact v.symm ▸ h
  obtain ⟨z,_,hit⟩ := nearby lo lim s (Nat.le_refl d) h'
  have pick (a : Nat) (e : bit b (orbit (machine B) a x)=1) :
      ∃ j<p, bit b (orbit (machine B) j x)=1 := by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      by_cases f : a<p
      · exact ⟨a,f,e⟩
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt f)
      rw [orbit_add,lap] at e
      exact ih m (by omega) e
  unfold y at hit
  rw [← orbit_add,← orbit_add] at hit
  exact pick _ hit

theorem wrapped (lo : b<B) (lim : B≤b+11) (pos : 0<p)
    (lap : orbit (machine B) p x=x) (loss : 0<Overflow.count B p x) :
    ∃ i<p, bit b (orbit (machine B) i x)=1 := by
  apply periodic_hit lo lim pos lap
  obtain ⟨i,v,g⟩ := (hit_iff B p x).mp loss
  refine ⟨i,v,?_⟩
  have e := Nat.pow_le_pow_right (by decide : 0<2) lo
  rw [Nat.pow_succ] at e
  unfold T at g
  split at g <;> omega

theorem lap64 (lo : 52≤b) (hi : b≤62) (pos : 0<p)
    (lap : orbit (step 64) p x=x) (loss : 0<Overflow.count 63 p x) :
    ∃ i<p, bit b (orbit (step 64) i x)=1 :=
  wrapped (B:=63) (by omega) (by omega) pos lap loss

end Collatz.Gap
