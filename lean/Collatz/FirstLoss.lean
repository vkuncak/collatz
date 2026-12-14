import Collatz.ForcedEnd

/-!
# Three missing positive heights in the first block

Take all $1\le x<2^t$ at time $t\ge5$. Restricting to
odd starts loses precisely three different heights.

* $3^{t-1}-1$,
* $(3^{t-2}-1)/2$,
* $3^{t-3}-1$ if $t$ is odd, or $(3^{t-4}-1)/2$ if $t$ is even.

For instance at seven steps these are $728,121,80$.
Why does the third value depend on parity?

First compare only paths with the same number of rises.
The earlier digit test (`Fibers.hidden_list`) still works.
It gives one candidate at each of $d=1,2,3,4$ falls,
and a possible low value with one rise. Now ask whether
an odd start with a different number of rises gives the
same value.

For positive $h$ the only predecessor of $(3^h-1)/2$
is $3^h-1$. Indeed the former is $1\bmod3$ and so can
come only from a fall. This lets us treat $d=1,2$ together
and $d=3,4$ together.
-/

namespace Collatz.Fibers

open ResidueProduct WordGrowth

theorem initial_candidate {x t : Nat} (p : 0<x) (q : x<2^t) (z : 0<t)
    (f : ¬hasOdd 0 t (walk t x)) :
    ∃ d h, h+d=t ∧ 0<h ∧ exceptional d h ∧ walk t x=missingResidue d h := by
  have a : inBlock 0 t x := by simpa [inBlock] using q
  obtain ⟨u,l,m,e,_⟩ := block_digits z a
  have no : ¬OddCopy (falls t x) u := by
    rintro ⟨v,b,o,k⟩
    obtain ⟨y,c,_,w,r⟩ := digits_block 0 z b (by have := k.1; omega)
    rw [← (equal_finish 0 l b k.1).mpr k] at w
    exact f ⟨y,c,r.mpr o,w.trans e.symm⟩
  have h : 0<u.length := by
    have i := (finish_range 0 l).2
    rw [← e] at i
    have g := walk_pos p t
    apply Nat.lt_of_not_ge
    intro r
    rw [show u.length=0 by omega,Nat.pow_zero] at i
    omega
  obtain ⟨b,s⟩ := hidden_list l h no
  refine ⟨_,_,m,h,b,?_⟩
  rw [e,(equal_finish 0 l (repeat_legal (special_le b.1) _) s.1).mpr s,
    special_finish 0 t m b,missingValue,Nat.mul_zero,Nat.add_zero,show t-falls t x=u.length by omega]

theorem initial_hit {t d h : Nat} (a : h+d=t) (z : 0<h) (p : exceptional d h) :
    ∃ x, 0<x ∧ x<2^t ∧ walk t x=missingResidue d h := by
  have l := repeat_legal (special_le p.1) h
  obtain ⟨x,b,f,g,_⟩ := digits_block 0 (show 0<t by omega) l (by
    rw [List.length_replicate];exact a)
  rw [special_finish 0 t a p,missingValue,Nat.mul_zero,Nat.add_zero,show t-d=h by omega] at g
  refine ⟨x,?_,by simpa [inBlock] using b,g⟩
  have u := split_count t x
  have r : ∀ n, oddCount n 0=0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [oddCount,T] using ih
  apply Nat.lt_of_not_ge
  intro no
  rw [f,show x=0 by omega,r] at u
  omega

theorem half_step {u h : Nat} (p : 0<h) :
    T u=(3^h-1)/2 ↔ u+1=3^h := by
  have z := odd_three_pow h
  have m : 3^h%3=0 := by
    obtain ⟨a,rfl⟩ : ∃ a, h=a+1 := ⟨h-1,by omega⟩
    rw [Nat.pow_succ,Nat.mul_mod_left]
  have a : 0<3^h := Nat.pow_pos (by decide)
  rw [T]
  split
  · clear m
    omega
  constructor
  · intro e
    have q : 3^h=3*u+2 := by omega
    rw [q] at m
    omega
  · omega

theorem one_missing {x h : Nat} (q : x<2^(h+1)) (o : x%2=1) :
    walk (h+1) x ≠ missingResidue 1 h := by
  have u := cannot_one (x:=x) (h:=h) (by rw [Nat.pow_succ]; omega) o
  have : 0<3^h := Nat.pow_pos (by decide)
  rw [missingResidue,ite_eq_left (by decide)]
  omega

theorem two_missing {x h : Nat} (z : 0<h) (q : x<2^(h+2)) (o : x%2=1) :
    walk (h+2) x ≠ missingResidue 2 h := by
  change orbit T (h+1+1) x≠_
  rw [missingResidue,ite_eq_right (by decide),orbit_succ,Ne,half_step z]
  exact cannot_one q o

/-!
## Where parity enters

Put $y=3^h-1$ and allow $h+3$ steps from an odd start
below $2^{h+4}$. There can be at most three falls.
Working back through $h-1$ forced rises gives
$$
 T^4(x)=3\cdot2^{h-1}-1.
$$
For even $h$ this would be $5\bmod9$, which
`Fibers.fourth_residue` excludes.

For odd $h$ put $n=(2^{h-1}-1)/3$, an integer.
The start $3+16n$ works. The first four steps are
$1100$ and give $2+9n=3\cdot2^{h-1}-1$. Each of
the remaining $h-1$ inputs is odd. The start is small
enough even without the extra bit.
-/

theorem three_path {h : Nat} (o : h%2=1) :
    ∃ x, x<2^(h+3) ∧ x%2=1 ∧ walk (h+3) x+1=3^h := by
  obtain ⟨m,rfl⟩ : ∃ m, h=m+1 := ⟨h-1,by omega⟩
  let n := (2^m-1)/3
  have h2 := two_at_three m
  have pos := Nat.two_pow_pos m
  have v : 2^m=1+3*n := by unfold n;omega
  have a : Line [true,true,false,false] 3 2 := by unfold Line; decide
  have e : walk 4 (3+16*n)=2+9*n := (a.periods n).orbit_eq
  refine ⟨3+16*n,?_,by omega,?_⟩
  · rw [show m+1+3=m+4 by omega,Nat.pow_add]
    omega
  · change orbit T (m+1+3) _ + 1=_
    rw [show m+1+3=4+m by omega,orbit_add,Nat.pow_succ]
    change walk m (walk 4 (3+16*n))+1=_
    rw [e]
    exact odd_run_shift (by omega)

theorem three_missing {h : Nat} (z : 0<h) :
    ¬hasOdd 0 (h+3) (missingResidue 3 h) ↔ h%2=0 := by
  have a : 0<3^h := Nat.pow_pos (by decide)
  rw [missingResidue,ite_eq_left (by decide)]
  constructor
  · intro no
    by_cases o : h%2=1
    · obtain ⟨x,b,p,r⟩ := three_path o
      exact False.elim (no ⟨x,by simpa [inBlock] using b,p,by omega⟩)
    · omega
  · rintro p ⟨x,b,o,r⟩
    obtain ⟨m,rfl⟩ : ∃ m, h=m+1 := ⟨h-1,by omega⟩
    have q : x<2^(m+4) := by simpa [inBlock] using b
    have k := cannot_three (x:=x) (h:=m) (by rw [Nat.pow_succ];omega) o (by omega)
    apply k
    change walk (m+1+3) x+1=_
    rw [r,Nat.sub_add_cancel a]

theorem four_missing {h : Nat} (z : 0<h) :
    ¬hasOdd 0 (h+4) (missingResidue 4 h) ↔ h%2=0 := by
  rw [missingResidue,ite_eq_right (by decide)]
  constructor
  · intro no
    by_cases o : h%2=1
    · obtain ⟨x,b,p,r⟩ := three_path o
      apply False.elim
      apply no
      refine ⟨x,?_,p,?_⟩
      · simp only [inBlock,Nat.mul_zero,Nat.zero_le,Nat.zero_add,Nat.mul_one,true_and]
        rw [show h+4=h+3+1 by omega,Nat.pow_succ]
        omega
      · change orbit T (h+3+1) x=_
        rw [orbit_succ,half_step z]
        exact r
    · omega
  · rintro p ⟨x,b,o,r⟩
    change orbit T (h+3+1) x=_ at r
    rw [orbit_succ,half_step z] at r
    obtain ⟨m,rfl⟩ : ∃ m, h=m+1 := ⟨h-1,by omega⟩
    exact cannot_three (h:=m) (by simpa [inBlock] using b) o (by omega) r

/-!
## Removing the last possible overlap

The low candidate with just one rise is 1 or 2. From
step four on, the start 3 alternates between 2 and 1
in exactly the required order. It supplies the missing
odd witness there.

For $t\ge5$ one of $t-3,t-4$ is even and the other is
odd. That leaves exactly one of the third and fourth
candidates uncovered. Write `Fibers.thirdLayer` for its
fall count. We restrict to positive starts, so that
zero plays no role.
-/

def thirdLayer (t : Nat) := if t%2=1 then 3 else 4

theorem low_witness {d : Nat} (g : 3≤d) :
    hasOdd 0 (1+d) (missingResidue d 1) := by
  have r : ∀ k, walk (4+k) 3=if k%2=0 then 2 else 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change orbit T (4+k+1) 3=_
      rw [orbit_succ]
      change T (walk (4+k) 3)=_
      rw [ih]
      split <;> split <;> first | rfl | omega
  have b : 2^2≤2^(1+d) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨3,by simp [inBlock];omega,rfl,?_⟩
  rw [show 1+d=4+(d-3) by omega,r,missingResidue]
  split <;> split <;> first | rfl | omega

theorem initial_choice {t d h : Nat} (g : 5≤t) (l : h+d=t) (z : 0<h)
    (p : exceptional d h) :
    ¬hasOdd 0 t (missingResidue d h) ↔ d=1 ∨ d=2 ∨ d=thirdLayer t := by
  subst t
  unfold exceptional at p
  unfold thirdLayer
  rcases (show d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ 5≤d by omega) with rfl|rfl|rfl|rfl|big
  · refine ⟨fun _ => Or.inl rfl,?_⟩
    rintro _ ⟨x,b,o,e⟩
    exact one_missing (h:=h) (by simpa [inBlock] using b) o e
  · refine ⟨fun _ => Or.inr (Or.inl rfl),?_⟩
    rintro _ ⟨x,b,o,e⟩
    exact two_missing z (by simpa [inBlock] using b) o e
  · rw [three_missing z]
    split <;> omega
  · rw [four_missing z]
    split <;> omega
  · have a : h=1 := by omega
    subst h
    have a := low_witness (d:=d) (by omega)
    refine ⟨fun h => False.elim (h a),fun q => ?_⟩
    split at q <;> omega

theorem initial_missing_iff {t y : Nat} (g : 5≤t) :
    ((∃ x, 0<x ∧ x<2^t ∧ walk t x=y) ∧ ¬hasOdd 0 t y) ↔
      ∃ d, (d=1 ∨ d=2 ∨ d=thirdLayer t) ∧ missingResidue d (t-d)=y := by
  constructor
  · rintro ⟨⟨x,a,b,rfl⟩,p⟩
    obtain ⟨d,h,l,z,e,k⟩ := initial_candidate a b (by omega) p
    rw [k] at p ⊢
    exact ⟨d,(initial_choice g l z e).mp p,by rw [show t-d=h by omega]⟩
  · rintro ⟨d,q,rfl⟩
    have s : 0<d ∧ d≤4 := by unfold thirdLayer at q; split at q <;> omega
    have a : t-d+d=t := by omega
    have h : 0<t-d := by omega
    have p : exceptional d (t-d) := ⟨s.1,Or.inl s.2⟩
    exact ⟨initial_hit a h p,(initial_choice g a h p).mpr q⟩

/-!
## Exercise 17.3

**Statement.** The list of three missing heights at
$t=7$ omits $(3^3-1)/2=13$. Find an odd start that
reaches 13 in exactly seven steps.

<details class="proof" markdown="1">
<summary>Solution</summary>

Here $h=3$, so $n=(2^2-1)/3=1$. Start at $3+16=19$.
The path is
$$
19\to29\to44\to22\to11
\to17\to26\to13.
$$
It has four rises and three falls. This is the extra
witness that we would miss by looking only at paths
with three rises and four falls.

</details>
-/

theorem missing_decreases {a b t : Nat} (l : a<b) (m : b≤t) :
    missingResidue b (t-b) < missingResidue a (t-a) := by
  have z : 0<3^(t-b) := Nat.pow_pos (by decide)
  have q : 3^(t-b+1)≤3^(t-a) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at q
  refine Nat.lt_of_lt_of_le (missing_range b (t-b)) ?_
  unfold missingResidue
  split <;> omega

end Collatz.Fibers
