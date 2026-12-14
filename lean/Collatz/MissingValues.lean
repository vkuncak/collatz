import Collatz.BlockSources

/-!
# Which six values disappear?

Take block $j\ge1$ and $t\ge1$. At step $t$ remove all
rows that started at even numbers. Some heights still
have an odd witness. The missing heights have a short
formula (`Fibers.missingValue`).

For each $d$ between $1$ and $t$, put $h=t-d$.
If $d\le4$ or $h\le1$, we lose **one** value,
$$
 3^h j +
 \begin{cases}
    3^h-1 & d\text{ odd},\\
    (3^h-1)/2 & d\text{ even}.
 \end{cases}
$$
Otherwise we lose none. In particular the all-fall path
loses $j$. At one rise there is one more loss if $t\ge2$.
The four remaining possibilities are near the top of
the column. For $t<6$ some of these cases overlap.

For example, at $t=7$ in block one the missing heights
in order of increasing $d$ are
$$
 1457,\ 364,\ 161,\ 40,\ 4,\ 1.
$$
The budget $d=5$ gives no loss, by `Fibers.odd_representative`.
-/

namespace Collatz.Fibers

open ResidueProduct WordGrowth

def missingResidue (d h : Nat) : Nat :=
  if d%2=1 then 3^h-1 else (3^h-1)/2

def missingValue (j t d : Nat) := missingResidue d (t-d) + 3^(t-d)*j

theorem missing_range (d h : Nat) : missingResidue d h < 3^h := by
  have : 0<3^h := Nat.pow_pos (by decide)
  unfold missingResidue
  split <;> omega

theorem constant_numerator (b h : Nat) :
    value (List.replicate h b) + 2^(h+b) = 3^h * 2^b := by
  induction h with
  | zero => simp [value]
  | succ h ih =>
    rw [List.replicate_succ,value,List.length_replicate,
      show h+1+b=h+b+1 by omega,Nat.pow_succ,Nat.pow_succ,
      Nat.mul_right_comm (3^h) 3 (2^b)]
    omega

theorem special_le {d : Nat} (p : 0<d) : special d ≤ d := by
  unfold special
  split <;> omega

theorem missing_small {d : Nat} (z : 0<d) (e : d≤4) (h : Nat) :
    2^(h+d)*missingResidue d h + 2^(h+special d) = 2^(h+special d)*3^h := by
  have pos : 0<3^h := Nat.pow_pos (by decide)
  have odd := odd_three_pow h
  have s : d=special d ∧ d%2=1 ∨ d=special d+1 ∧ d%2≠1 := by
    unfold special
    split <;> omega
  rw [missingResidue]
  rcases s with ⟨a,b⟩|⟨a,b⟩
  · rw [ite_eq_left b,show h+d=h+special d by omega,← Nat.mul_succ]
    congr 1
    omega
  · rw [ite_eq_right b,show h+d=h+special d+1 by omega,Nat.pow_succ,Nat.mul_assoc,
      ← Nat.mul_succ]
    congr 1
    omega

theorem equal_mod_of_sum {m a b c u v : Nat} (p : a+c=m*u) (q : b+c=m*v) :
    a%m=b%m := by
  have h : a+m*v=b+m*u := by omega
  have k := congrArg (· % m) h
  simpa only [Nat.add_mul_mod_self_left] using k

theorem missing_mod {d h : Nat} (e : exceptional d h) :
    2^(h+d)*missingResidue d h%3^h = value (List.replicate h (special d))%3^h := by
  by_cases p : d≤4
  · have u := missing_small e.1 p h
    rw [Nat.mul_comm _ (3^h)] at u
    exact equal_mod_of_sum u (constant_numerator ..)
  have f : h=0 ∨ h=1 := by unfold exceptional at e; omega
  rcases f with rfl|rfl
  · simp [Nat.mod_one]
  rw [show special d=3 by unfold special; split <;> omega]
  have t := two_at_three (1+d)
  change 2^(1+d)*missingResidue d 1%3=8%3
  rw [Nat.mul_mod,t,missingResidue]
  split
  · rw [show (1+d)%2=0 by omega]
  · rw [show (1+d)%2=1 by omega]

/-!
## Reading the formula

For a constant list of $h$ copies of $b$, the integer term
$C$ in the affine numerator satisfies
$$
 C+2^{h+b}=3^h 2^b.
$$
If $d=b$ this gives residue $-1$ modulo $3^h$. If $d=b+1$
there is one more division by two, giving $(3^h-1)/2$.
For a single rise and many falls we only need the parity of
$d$ to compute the residue modulo three.

The criterion below describes the missing values themselves.
It also says which rows are affected. We use
`Fibers.hasOdd` for the existence of a witness starting at
an odd number in the specified block.
-/

theorem special_finish {d h : Nat} (j t : Nat) (a : h+d=t) (p : exceptional d h) :
    finish j d (List.replicate h (special d))=missingValue j t d := by
  let u := List.replicate h (special d)
  let w := assemble d u
  have l : legal d u := repeat_legal (special_le p.1) _
  have g : u.length=h := List.length_replicate
  have r : ones w=h := (assembled l).1.trans g
  have m : w.length=h+d := by
    have b := totals w
    have f : w.count false=d := (assembled l).2.1
    omega
  have k : Root w (missingResidue d h) := by
    rw [Root,m,r,show C w=value u from digits_value l]
    exact missing_mod p
  have e := (root_iff ..).mp k
  rw [r,Nat.mod_eq_of_lt (missing_range d h)] at e
  change residue w + 3^ones w*j=missingValue j t d
  rw [← e,r,missingValue,show t-d=h by omega]

theorem missing_is_lost {j t d : Nat} (pos : 0<j) (le : d≤t)
    (p : exceptional d (t-d)) :
    (∃ x, inBlock j t x ∧ falls t x=d ∧ walk t x=missingValue j t d) ∧
      ¬hasOdd j t (missingValue j t d) := by
  have z : 0<t := Nat.lt_of_lt_of_le p.1 le
  have l := repeat_legal (special_le p.1) (t-d)
  have m : (List.replicate (t-d) (special d)).length+d=t := by
    rw [List.length_replicate]
    omega
  obtain ⟨x,b,f,w,_⟩ := digits_block j z l m
  rw [← special_finish j t (Nat.sub_add_cancel le) p,odd_iff_copy pos z l m]
  exact ⟨⟨x,b,f,w⟩,special_hidden p⟩

theorem missing_row {j t x : Nat} (pos : 0<j) (z : 0<t) (b : inBlock j t x) :
    ¬hasOdd j t (walk t x) ↔ exceptional (falls t x) (t-falls t x) ∧
      walk t x=missingValue j t (falls t x) := by
  obtain ⟨u,l,m,e,_⟩ := block_digits z b
  have le : falls t x≤t := by omega
  constructor
  · rw [e,odd_iff_copy pos z l m,show t-falls t x=u.length by omega]
    intro lost
    have pair : exceptional (falls t x) u.length ∧
        SameDigits u (List.replicate u.length (special (falls t x))) := by
      by_cases h : 0<u.length
      · exact hidden_list l h lost
      have f := List.eq_nil_of_length_eq_zero (show u.length=0 by omega)
      subst u
      exact ⟨by simp;unfold exceptional; simp; omega,SameDigits.refl []⟩
    refine ⟨pair.1,?_⟩
    rw [← special_finish j t m pair.1]
    exact (equal_finish j l (repeat_legal (special_le pair.1.1) _) pair.2.1).mpr pair.2
  · rintro ⟨p,f⟩
    rw [f]
    exact (missing_is_lost pos le p).2

theorem missing_iff {j t y : Nat} (pos : 0<j) (z : 0<t) :
    ((∃ x, inBlock j t x ∧ walk t x=y) ∧ ¬hasOdd j t y) ↔
      ∃ d, d≤t ∧ exceptional d (t-d) ∧ missingValue j t d=y := by
  constructor
  · rintro ⟨⟨x,b,rfl⟩,p⟩
    obtain ⟨a,e⟩ := (missing_row pos z b).mp p
    exact ⟨falls t x,by unfold falls; omega,a,e.symm⟩
  · rintro ⟨d,le,p,rfl⟩
    obtain ⟨⟨x,b,_,e⟩,f⟩ := missing_is_lost pos le p
    exact ⟨⟨x,b,e⟩,f⟩

end Collatz.Fibers
