import Collatz.LastRise
import Collatz.ErrorWitness

/-!
# When does the word bound apply to an integer?

Write $B_n$ for the tag of the word in the previous
lesson (`Multiplier.errorWord`). Suppose that a start
$v$ reaches $y$ by time $n$, following a word $w$.
Whatever the profile winner does, the best multiplier
is at least this path's multiplier. Hence
$$
   D_n(y)\le v+\lfloor A(w)\rfloor.
$$
It is enough to find a ballot visit from the **least**
start to prove $E_n(y)\le B_n$.

For large targets, $y\ge3^n$, we already have one.
Every visit by time $n$ from the least start attains
the best multiplier, by [Chapter 25](Chapter25.html).
In particular, the word wins at its own length. This
implies the ballot condition. No first-drop assumption
is needed in this range.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors

variable {n s v x y : Nat} {w : Word}

theorem visit_tag (r : Line w v y) (l : w.length≤n) :
    profileStart n y ≤ v+tag w := by
  have e : walk w.length v=y := r.orbit_eq
  have q : 2^w.length*y/3^ones w=v+tag w := by
    rw [show 2^w.length*y=_ from r,tag,Nat.add_comm (3^_*_),
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.add_comm]
  have b := profile_ge v w.length
  rw [path_count r,e] at b
  have d : profileStart w.length y≤v+tag w := by
    rw [← q,profileStart]
    exact Nat.div_le_div_left b (Nat.pow_pos (by decide))
  exact Nat.le_of_lt_succ (predicted_start.mp (predicted_later
    (predicted_start.mpr (Nat.lt_succ_of_le d)) l))

theorem ballot_bound (r : Line w (leastInput n y) y) (l : w.length≤n)
    (b : Ballot w) : excess n y≤tag (errorWord n) :=
  Nat.le_trans (by have := visit_tag r l;unfold excess;omega : excess n y≤tag w) (max_tag b l)

theorem large_error_bound (d : 3^n≤y) : excess n y≤tag (errorWord n) := by
  let x := leastInput n y
  obtain ⟨s,l,h⟩ := (least_spec n y).1
  have a : LeastBy s y x :=
    ⟨⟨s,Nat.le_refl _,h⟩,fun _ _ f e => input_le (Nat.le_trans f l) e⟩
  have b : 3^s≤y := Nat.le_trans (Nat.pow_le_pow_right (by decide) l) d
  have p : ¬Loss x s := least_wins_high (by rw [show walk s x=y from h];exact b)
    (by rw [show walk s x=y from h];exact a)
  obtain ⟨w,q,e⟩ := path_word x s
  rw [show orbit T s x=y from h] at e
  apply ballot_bound e (by omega)
  exact Live.ballot ((live_iff e).mpr (by rwa [q]))

/-!
# The first contracting prefix

To include the first period of targets we can use
part of the [first-drop question](related-work.html).
Suppose that whenever the multiplier falls below one
by time $i\le n$, the path has already returned to or
below its start at some positive time by $i$. This is
`Multiplier.ReturnByContraction`. It allows equality,
which matters at 1. It only concerns paths that have
a contracting prefix by the deadline.

Take the earliest visit to $y$ from the least start $v$.
All the values after leaving $v$, through the visit,
must be strictly larger than $v$. Otherwise start
there instead, saving time and possibly decreasing
the starting value. With our hypothesis the chosen
path therefore has no contracting prefix.
-/

def ReturnByContraction (n : Nat) : Prop :=
  ∀ x i, i≤n → 3^oddCount i x<2^i → ∃ j, 0<j ∧ j≤i ∧ walk j x≤x

theorem first_minimum (n y : Nat) :
    ∃ s, s≤n ∧ walk s (leastInput n y)=y ∧ OwnRow (leastInput n y) s := by
  obtain ⟨i,l,e⟩ := (least_spec n y).1
  obtain ⟨s,x,t,q,h⟩ := first_of (Nat.lt_succ_self (leastInput n y)) T i
  have p : walk s x=y := h.trans e
  have d := Nat.le_trans t l
  have g := input_le d p
  have a := Nat.le_antisymm (Nat.le_of_lt_succ q.1) g
  subst x
  exact ⟨s,d,p,q⟩

theorem OwnRow.above_input (a : OwnRow x s) (p : 0<n) (l : n≤s) :
    x<walk n x := by
  apply Nat.lt_of_not_ge
  intro b
  have r : walk (s-n) (walk n x)=walk s x := by
    rw [← show walk (n+(s-n)) x=walk (s-n) (walk n x) from orbit_add ..,
      Nat.add_sub_of_le l]
  have := (a.2 (s-n) (by omega) _ (by omega : walk n x<x+1) r).1
  omega

theorem own_ballot (a : OwnRow x w.length) (r : Line w x y)
    (l : w.length≤n) (h : ReturnByContraction n) : Ballot w := by
  rintro u v rfl
  obtain ⟨z,b,_⟩ := r.split
  apply Nat.le_of_not_gt
  intro e
  rw [← path_count b] at e
  have m : u.length≤(u++v).length := by simp
  obtain ⟨j,p,d,k⟩ := h x _ (Nat.le_trans m l) e
  exact Nat.not_le_of_gt (a.above_input p (Nat.le_trans d m)) k

theorem error_bound_of_return (h : ReturnByContraction n) (y : Nat) :
    excess n y≤tag (errorWord n) := by
  obtain ⟨s,l,e,p⟩ := first_minimum n y
  obtain ⟨w,q,r⟩ := path_word (leastInput n y) s
  rw [show orbit T s (leastInput n y)=y from e] at r
  subst s
  exact ballot_bound r l (own_ballot p r l h)

/-!
# Equality and actual targets

A winning `Multiplier.errorWord` also gives the reverse
inequality, on an infinite progression. So **if** it
wins we know the exact largest error at targets at
least $3^n$. To include all smaller targets it suffices
to check `Multiplier.ReturnByContraction` up to this
deadline. Neither assumption is used for the upper
bound on large targets.
-/

theorem attained_bound (w : Live (errorWord n)) (B : Nat) :
    ∃ y, B<y ∧ excess n y=tag (errorWord n) ∧
      AtProfile n y (leastInput n y) n := by
  have a := late_error w B
  rwa [(errorWord_spec n).1] at a

theorem exact_large (w : Live (errorWord n)) (B : Nat) :
    (∀ y, 3^n≤y → excess n y≤tag (errorWord n)) ∧
    ∃ y, 3^n≤y ∧ B<y ∧ excess n y=tag (errorWord n) := by
  obtain ⟨y,h,e,_⟩ := attained_bound w (max B (3^n))
  exact ⟨fun _ => large_error_bound, y, by omega, by omega, e⟩

theorem exact_all (w : Live (errorWord n)) (h : ReturnByContraction n) (B : Nat) :
    (∀ y, excess n y≤tag (errorWord n)) ∧ ∃ y, B<y ∧ excess n y=tag (errorWord n) := by
  obtain ⟨y,t,e,_⟩ := attained_bound w B
  exact ⟨error_bound_of_return h,y,t,e⟩

theorem high51 (B : Nat) :
    (∀ y, 3^51≤y → excess 51 y≤8) ∧ ∃ y, 3^51≤y ∧ B<y ∧ excess 51 y=8 := by
  have h : errorWord 51=lowWord 51 := by decide +kernel
  have a := exact_large (n:=51) (by rw [h];exact live51) B
  rwa [h,word51.2.2.2] at a

end Collatz.Multiplier
