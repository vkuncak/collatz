import Collatz.FirstTime

/-!
# All the arrival times from odd starts

Fix a target $y$ prime to three and a rise count $h\ge2$.
Let $m$ be the least time for an odd start
(`InverseTime.First`). The entire set of possible times is
determined by $m$ and two divisibility tests.

**Theorem.** Every time from $m$ onwards works, with just
the following exceptions. If
$$
 3^h\mid y+1\quad\text{or}\quad 3^h\mid 2y+1,
$$
then $m+1$ and $m+3$ fail. These are the only gaps.
The first test forces $m=h$, and the second $m=h+1$.

Why these two classes? The first test allows an uninterrupted
climb of $h$ rises. For the second, an uninterrupted climb
lands at $2y$ and a final fall reaches $y$. These are the
two values appearing at the top of the list of missing
residues in [Chapter 17](results.html#r-six-values).
-/

namespace Collatz.InverseTime

open ResidueProduct WordGrowth Neighbors Fibers

def specialTarget (h y : Nat) := 3^h ∣ y+1 ∨ 3^h ∣ 2*y+1

theorem top_residue (h y : Nat) : 3^h ∣ y+1 ↔ y%3^h=3^h-1 := by
  have b : 0<3^h := Nat.pow_pos (by decide)
  have a := Nat.mod_lt y b
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod]
  constructor
  · intro p
    by_cases l : y%3^h+1 < 3^h
    · rw [Nat.mod_eq_of_lt l] at p
      omega
    omega
  · intro p
    rw [p,Nat.sub_add_cancel b,Nat.mod_self]

theorem half_residue (h y : Nat) : 3^h ∣ 2*y+1 ↔ y%3^h=(3^h-1)/2 := by
  have b : 0<3^h := Nat.pow_pos (by decide)
  have o := odd_three_pow h
  have a := Nat.mod_lt y b
  rw [top_residue,← Nat.mul_mod_mod]
  by_cases q : 2*(y%3^h)<3^h
  · rw [Nat.mod_eq_of_lt q]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt q),Nat.mod_eq_of_lt (by omega)]
    omega

theorem gates_apart {h y : Nat} (p : 0<h) (a : 3^h ∣ y+1) (b : 3^h ∣ 2*y+1) :
    False := by
  have u : 3^1≤3^h := Nat.pow_le_pow_right (by decide) p
  rw [top_residue] at a
  rw [half_residue] at b
  omega

theorem climb_source {h y : Nat} (z : 0<h) (a : 3^h ∣ y+1) :
    OddStart h y h := by
  obtain ⟨v,e⟩ := a
  have p : 0<v := Nat.pos_of_mul_pos_left (show 0<3^h*v by omega)
  let x := 2^h*v-1
  have f : x+1=2^h*v := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos h) p)
  have l : x%2=1 := by
    obtain ⟨b,rfl⟩ : ∃ b, h=b+1 := ⟨h-1,by omega⟩
    rw [Nat.pow_succ',Nat.mul_assoc] at f
    omega
  have n := (no_falls h x).mpr (show 2^h ∣ x+1 from ⟨v,f⟩)
  have q := odd_run_shift f
  have := split_count h x
  exact ⟨x,l,by omega,by omega⟩

theorem at_minimum_size {h y : Nat} (z : 0<h) :
    OddStart h y h ↔ 3^h ∣ y+1 := by
  refine ⟨?_,climb_source z⟩
  rintro ⟨x,_,rfl,n⟩
  obtain ⟨w,l,p⟩ := path_word x h
  have e := path_count p
  rw [l,n] at e
  obtain ⟨a,_,b⟩ := p.full (by omega)
  rw [l] at b
  exact ⟨a,b⟩

theorem half_source {h y : Nat} (z : 0<h) (a : 3^h ∣ 2*y+1) :
    OddStart h y (h+1) := by
  obtain ⟨x,o,q,r⟩ := climb_source z a
  refine ⟨x,o,?_,?_⟩
  · change orbit T (h+1) x=_
    rw [orbit_succ,show orbit T h x=2*y from q,T]
    split <;> omega
  · rw [oddCount_add,q,r,oddCount,oddCount]
    omega

theorem first_top {h y : Nat} (z : 0<h) (a : 3^h ∣ y+1) : First h y h :=
  ⟨climb_source z a,fun _ b => b.any.bound⟩

theorem first_half {h y : Nat} (z : 0<h) (a : 3^h ∣ 2*y+1) : First h y (h+1) := by
  refine ⟨half_source z a,?_⟩
  intro t p
  have l := p.any.bound
  by_cases f : t=h
  · subst t
    exact False.elim (gates_apart z ((at_minimum_size z).mp p) a)
  omega

theorem First.unique {h y m n : Nat} (p : First h y m) (q : First h y n) : m=n :=
  Nat.le_antisymm (p.2 _ q.1) (q.2 _ p.1)

/-!
## Translate the four exceptional layers

If the destination is in the first class, an odd start
is impossible at exactly one and three falls among the
times after the minimum. For the second class the exceptions
occur at two and four falls. Since the minimum here already
uses one fall, the delays are again one and three.
With $h\ge2$ there are no other exceptional layers.
-/

theorem gap_cases {h y m : Nat} (b : 2≤h) (p : First h y m) (d : Nat) :
    (exceptional d h ∧ y%3^h=missingResidue d h) ↔
      specialTarget h y ∧ (h+d=m+1 ∨ h+d=m+3) := by
  have z : 0<h := by omega
  rw [exceptional,missingResidue,specialTarget]
  by_cases a : 3^h ∣ y+1
  · have u := p.unique (first_top z a)
    have e := (top_residue ..).mp a
    have f : y%3^h≠(3^h-1)/2 := fun q => gates_apart z a ((half_residue ..).mpr q)
    split <;> omega
  by_cases r : 3^h ∣ 2*y+1
  · have u := p.unique (first_half z r)
    have e := (half_residue ..).mp r
    have f := mt (top_residue h y).mpr a
    split <;> omega
  · have e := mt (top_residue h y).mpr a
    have f := mt (half_residue h y).mpr r
    split <;> omega

theorem odd_times {h y m : Nat} (b : 2≤h) (p : First h y m) (t : Nat) :
    OddStart h y t ↔ m≤t ∧ ¬(specialTarget h y ∧ (t=m+1 ∨ t=m+3)) := by
  have z : 0<h := by omega
  by_cases l : h≤t
  · obtain ⟨d,rfl⟩ : ∃ d, t=h+d := ⟨t-h,by omega⟩
    rw [at_length z,p.deadline z,gap_cases b p]
  · have r := p.1.any.bound
    exact iff_of_false (fun q => l q.any.bound) (fun q => l (Nat.le_trans r q.1))

theorem odd_spectrum {h y : Nat} (b : 2≤h) (u : y%3≠0) :
    ∃ m, h≤m ∧ m≤4*h ∧ ∀ t, OddStart h y t ↔
      m≤t ∧ ¬(specialTarget h y ∧ (t=m+1 ∨ t=m+3)) := by
  obtain ⟨m,p,l,r⟩ := first_exists u (by omega : 0<h)
  exact ⟨m,l,r,odd_times b p⟩

/-!
## Why require two rises?

With one rise from an odd start, every subsequent step is a
fall. The equation becomes $3x+1=2^t y$. The possible positive
times are all the evens for $y\equiv1\bmod3$ and all the odds
for $y\equiv2\bmod3$. Here gaps continue forever.
-/

theorem one_rise {y t : Nat} (p : y%3≠0) (l : 0<t) :
    OddStart 1 y t ↔ y%3=1+t%2 := by
  by_cases f : t=1
  · subst t
    rw [at_minimum_size (by decide),top_residue]
  obtain ⟨d,rfl⟩ : ∃ d, t=1+d := ⟨t-1,by omega⟩
  obtain ⟨s,k,q⟩ := one_predecessor p
  have a := q.any.later (show s≤1+d by omega)
  rw [at_length (by decide),and_iff_right a,exceptional,missingResidue]
  rw [Nat.pow_one]
  split <;> omega

theorem example_seventeen (t : Nat) :
    OddStart 2 17 t ↔ 2≤t ∧ t≠3 ∧ t≠5 := by
  have e := first_top (h:=2) (y:=17) (by decide) (by decide)
  have s : specialTarget 2 17 := Or.inl (by decide)
  rw [odd_times (by decide) e,and_iff_right s]
  omega

/-!
## Exercise 18.2

**Statement.** For $h=3$ compare the arrival times for
$y=53$ and $y=13$. Why does the same list of delays give
different gaps on the clock?

<details class="proof" markdown="1">
<summary>Solution</summary>

Here $3^3=27$. The first test holds at 53, so the minimum
is 3 and the gaps are 4 and 6. The second test holds at
13, so the minimum is 4 and the gaps are 5 and 7.
Both targets allow every time at least four steps beyond
their respective minima.

</details>
-/

end Collatz.InverseTime
