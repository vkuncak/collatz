import CollatzAnalysis.WrapLog
import Collatz.WrapSign
import Collatz.RecordPeriod

/-!
# The parity multiplier detects a wrap

A least-period lap is simple. If it crosses the machine
boundary, at least one odd input does not contribute
a rise. The total factor $3^h/2^t$ exceeds $11/10$.
A clear positive lap has factor below one.
The statement `Machine.separated` uses a least return
time to obtain the sign at any period, including a
concatenation of laps. The factor is the slope of
the **exact** parity word before allowing for lost
multiples of the modulus.
-/

namespace CollatzAnalysis.Machine

open Collatz Finset

theorem dichotomy {t x : ℕ} (c : Lap t x) :
    (Wrap.clear t x ∧ 3^Wrap.odds 64 t x < 2^t) ∨
    (¬ Wrap.clear t x ∧ 11*2^t < 10*3^Wrap.odds 64 t x) := by
  have hi : x < 2^63 := (c.band 0).2
  by_cases e : Wrap.clear t x
  · left
    have lo : 2^32 < x := (c.band 0).1
    exact ⟨e, Wrap.contracting (by omega) hi c.pos c.closed e⟩
  exact .inr ⟨e, Wrap.expanding hi (factor c) e⟩

theorem least_simple {f : ℕ → ℕ} {x p : ℕ} (h : Record.LeastPeriod f x p) :
    Set.InjOn (fun i => orbit f i x) (range p : Finset ℕ) := by
  have ordered (i j : ℕ) (lt : i < j) (le : j < p) (e : orbit f i x = orbit f j x) : False := by
    have r : orbit f (j-i) (orbit f i x) = orbit f i x := by
      rw [← orbit_add,Nat.add_sub_of_le (by omega),← e]
    have := (h.forward i).2.2 (j-i) (by omega) r
    omega
  intro i hi j hj e
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  exact le_antisymm (le_of_not_gt fun l => ordered j i l a e.symm)
    (le_of_not_gt fun l => ordered i j l b e)

theorem separated : Wrap.Separated := by
  intro x t pos lap
  by_cases ok : Wrap.clear t x
  · exact .inl ok
  have g : ∃ p, 0 < p ∧ orbit W p x = x := ⟨t,pos,lap⟩
  let p := Nat.find g
  have h : Record.LeastPeriod W x p :=
    ⟨(Nat.find_spec g).1,(Nat.find_spec g).2,fun _ l e => Nat.find_min' g ⟨l,e⟩⟩
  have c : Lap p x := ⟨h.1,h.2.1,Wrap.no_exit pos lap ok,least_simple h⟩
  rcases dichotomy c with ⟨a,_⟩|⟨_,a⟩
  · exact .inl (Wrap.repeats_clear h.1 h.2.1 a t)
  · exact .inr (Wrap.sign_transfer pos h.2.1 lap (by omega))

end CollatzAnalysis.Machine