import Collatz.WidthTable
import Collatz.GapNearby

/-!
# How widely spaced must the widths be?

Take a machine lap at width $B+1$. For $b<B$ the
same word occurs at width $b+1$ **if and only if**
bit $b$ is zero everywhere on the larger lap
(`Width.compare`). The unique residues of each
rotation at the smaller precision are precisely the
low parts of the larger ones.

If $3^h>2^p$ the larger lap has to wrap, since
otherwise its exact multiplier already exceeds
one. By [Chapter 60](Chapter60.html) it must
then show every bit within eleven positions
below $B$. Thus **any two widths supporting the
same expanding word differ by at least twelve**
(`Width.spacing`). This last step uses the compiled
finite check from that chapter. The example
at widths 26 and 38 attains the bound.

[Chapter 63](Chapter63.html) gives a finite test for
unbounded gains when several positions stay clear.

**Open question.** In the bounded case, how can we
find the largest relative gain efficiently?
-/

namespace Collatz.Width

open Digit Wrap ResidueProduct

variable {B b x p : Nat} {u v z : Word}

theorem residue (le : b≤B) (h : orbit (step (B+1)) p x=x) :
    root (parities (B+1) p x) (b+1) (x%2^(b+1)) := by
  obtain ⟨n,e⟩ := affine (show 0<B+1 by omega) p x
  rw [h] at e
  unfold root agrees mult scale
  rw [letters,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.mul_mod_mod,← e]
  exact cancel_add.mpr (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : b+1≤B+1))
    (Nat.dvd_mul_right _ _))

theorem fits_iff (le : b≤B) (pos : 0<p) (h : orbit (step (B+1)) p x=x) :
    admits b (parities (B+1) p x) ↔ bit b x=0 := by
  have r := residue le h
  have l : 0<(parities (B+1) p x).length := by rwa [letters]
  constructor
  · rintro ⟨y,s,t⟩
    have a : y<2^(b+1) := by rw [Nat.pow_succ];omega
    have e := unique l (Nat.mod_lt _ (Nat.two_pow_pos _)) r a t
    rw [← Gap.bit_mod (a:=b+1) (by omega),e,bit,Nat.div_eq_of_lt s]
  intro a
  refine ⟨_,?_,r⟩
  rw [erase a]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rotated_word (h : orbit (step (B+1)) (v++z).length x=x)
    (t : parities (B+1) (v++z).length x=v++z) :
    parities (B+1) (v++z).length (orbit (step (B+1)) v.length x)=z++v := by
  rw [List.length_append] at h t ⊢
  rw [parities_add] at t
  obtain ⟨a,d⟩ := List.append_inj t (letters _ _ _)
  rw [Nat.add_comm v.length,parities_add,d,← orbit_add,h,a]

theorem compare (le : b≤B) (pos : 0<p) (h : orbit (step (B+1)) p x=x) :
    Lap b (parities (B+1) p x) ↔ ∀ i<p, bit b (orbit (step (B+1)) i x)=0 := by
  have e (v z : Word) (a : parities (B+1) p x=v++z) :
      admits b (z++v) ↔ bit b (orbit (step (B+1)) v.length x)=0 := by
    have r : orbit (step (B+1)) p (orbit (step (B+1)) v.length x)=
        orbit (step (B+1)) v.length x := by rw [orbit_comm,h]
    have t : p=(v++z).length := by rw [← a,letters]
    have y := rotated_word (v:=v) (z:=z) (by rwa [← t] : orbit (step (B+1)) (v++z).length x=x)
      (by rwa [← t])
    rw [← t] at y
    rw [← y,fits_iff le pos r]
  rw [lap_iff (by rwa [letters])]
  constructor
  · intro c i l
    let u := parities (B+1) p x
    have f := (List.take_append_drop i u).symm
    have s := (e _ _ f).mp (c _ _ f)
    simpa [List.length_take,u,letters,Nat.min_eq_left (Nat.le_of_lt l)] using s
  intro k v z a
  apply (e v z a).mpr
  have q := congrArg List.length a
  rw [letters,List.length_append] at q
  by_cases s : v.length<p
  · exact k _ s
  rw [show v.length=p by omega,h]
  exact k 0 pos

theorem spacing {b B : Nat} (l : b<B) (growth : scale u<mult u)
    (a : Lap b u) (t : Lap B u) : b+12≤B := by
  obtain ⟨x,r,e⟩ := t
  have p : 0<u.length := by
    cases u with
    | nil => exact False.elim (Nat.lt_irrefl 1 growth)
    | cons => simp
  have h : 0<Overflow.count B u.length x := by
    apply Nat.pos_of_ne_zero
    intro m
    have low := (Overflow.no_loss p r m).1
    rw [odds,e] at low
    exact Nat.lt_asymm low growth
  have z := (compare (Nat.le_of_lt l) p r).mp (by rwa [e])
  by_cases f : b+12≤B
  · exact f
  obtain ⟨i,d,g⟩ := Gap.wrapped l (by omega) p r h
  rw [z _ d] at g
  contradiction

end Collatz.Width
