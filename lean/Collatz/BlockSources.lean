import Collatz.HiddenDigits
import Collatz.OnePeriod

/-!
# From the digit list back to a starting number

For each $t$ divide the nonnegative integers into blocks
of $2^t$ starts (`Fibers.inBlock`). Block $j$ starts at
$j2^t$. Our $(t+1)$-bit starts form block one.

[A word gives one start per block](results.html#r-fall-digits).
With $h$ rises, its height in block $j$ is $3^h j+r$,
where $r$ is the residue in block zero and $0\le r<3^h$
(`ResidueProduct.endpoint`). For $j\ge1$ the intervals
$$
 [3^h j,3^h(j+1))
$$
are disjoint as $h$ varies. So the height alone recovers
the number of rises and thus the number of falls.
The argument needs $j\ge1$. In the initial block these
intervals are nested.
-/

namespace Collatz.Fibers

open ResidueProduct Neighbors WordGrowth

def inBlock (j t x : Nat) := 2^t*j ≤ x ∧ x<2^t*(j+1)

def finish (j d : Nat) (u : List Nat) := endpoint (assemble d u) j

theorem block_source {x t j : Nat} (a : inBlock j t x) :
    ∃ w : Word, w.length=t ∧ Line w x (endpoint w j) := by
  obtain ⟨w,l,p⟩ := path_word x t
  have e : firstSource w+2^w.length*j=x := by
    have pos := Nat.two_pow_pos t
    have z : x/2^t=j := by
      exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr
        (by rw [Nat.mul_comm]; exact a.2))) ((Nat.le_div_iff_mul_le pos).mpr
        (by rw [Nat.mul_comm]; exact a.1))
    rw [p.source,l,← z,Nat.mod_add_div]
  have u := (source_path w).periods j
  rw [e] at u
  exact ⟨w,l,u⟩

theorem read_zero (w : Word) (b : Bool) :
    0 ∈ readBack (w++[b]) ↔ b=true := by
  induction w with
  | nil => cases b <;> simp [readBack]
  | cons a w ih =>
    cases a
    · exact ih
    rw [List.cons_append,readBack,List.mem_cons,ih,List.count_append]
    cases b <;> simp

theorem first_odd {x y : Nat} {w : Word} (p : Line w x y) (z : 0<w.length) :
    x%2=1 ↔ 0 ∈ levels w := by
  cases w with
  | nil => contradiction
  | cons b w =>
    have m := p.matches
    rw [Coordinated.matchesWord] at m
    rw [levels,List.reverse_cons,read_zero,m.1]
    cases b <;> decide

theorem block_digits {j t x : Nat} (z : 0<t) (a : inBlock j t x) :
    ∃ u, legal (falls t x) u ∧ u.length+falls t x=t ∧
      walk t x=finish j (falls t x) u ∧ (x%2=1 ↔ 0 ∈ u) := by
  obtain ⟨w,rfl,p⟩ := block_source a
  have e : falls w.length x = w.count false := by
    rw [falls,path_count p]
    have := totals w
    omega
  rw [e]
  obtain ⟨l,q⟩ := normal w
  refine ⟨levels w,l,by rw [levels_length,totals],?_,first_odd p z⟩
  rw [finish,q]
  exact p.orbit_eq

theorem digits_block {d t : Nat} {u : List Nat} (j : Nat) (z : 0<t)
    (l : legal d u) (m : u.length+d=t) :
    ∃ x, inBlock j t x ∧ falls t x=d ∧ walk t x=finish j d u ∧ (x%2=1 ↔ 0 ∈ u) := by
  let w := assemble d u
  have p := (source_path w).periods j
  obtain ⟨h,f,e⟩ := assembled l
  have s : w.length=t := by
    have r := totals w
    unfold w at *
    omega
  refine ⟨firstSource w+2^w.length*j,?_,?_,?_,?_⟩
  · have := source_lt w
    rw [s] at this
    rw [s,inBlock,Nat.mul_succ]
    omega
  · rw [← s,falls,path_count p,s]
    change t-ones (assemble d u)=d
    omega
  · rw [← s]
    exact p.orbit_eq
  · rw [first_odd p (by omega)]
    exact by rw [show levels w=u from e]

theorem finish_range {d : Nat} {u : List Nat} (j : Nat) (l : legal d u) :
    3^u.length*j ≤ finish j d u ∧ finish j d u < 3^u.length*(j+1) := by
  simpa only [finish,(assembled l).1] using endpoint_bounds (assemble d u) j

theorem intervals_apart {j h k : Nat} (pos : 0<j) (e : h<k) :
    3^h*(j+1) ≤ 3^k*j := by
  have b := Nat.mul_le_mul_left (3^h) (show j+1≤3*j by omega)
  rw [← Nat.mul_assoc,← Nat.pow_succ] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e))

theorem same_interval {j h k y : Nat} (pos : 0<j)
    (a : 3^h*j≤y ∧ y<3^h*(j+1)) (b : 3^k*j≤y ∧ y<3^k*(j+1)) : h=k := by
  rcases Nat.lt_trichotomy h k with l|l|l
  · have := intervals_apart pos l
    omega
  · exact l
  · have := intervals_apart pos l
    omega

theorem block_falls {j t x y : Nat} (pos : 0<j) (a : inBlock j t x) (b : inBlock j t y)
    (e : walk t x=walk t y) : falls t x=falls t y := by
  obtain ⟨w,rfl,p⟩ := block_source a
  obtain ⟨v,l,q⟩ := block_source b
  have f : endpoint w j=endpoint v j := by
    rw [← p.orbit_eq,← q.orbit_eq,l]
    exact e
  have u := endpoint_bounds w j
  rw [f] at u
  have s := same_interval pos u (endpoint_bounds v j)
  rw [falls,falls,path_count p,s]
  have r := path_count q
  rw [l] at r
  rw [r]

theorem equal_finish {u v : List Nat} {d : Nat} (j : Nat)
    (a : legal d u) (b : legal d v) (l : u.length=v.length) :
    finish j d u=finish j d v ↔ SameDigits u v := by
  rw [finish,finish,endpoint,endpoint,(assembled a).1,(assembled b).1,← l,
    Nat.add_right_cancel_iff,SameDigits,and_iff_right l,test_output a b l,
    output_value a,output_value b,← l,Nat.add_right_cancel_iff]

/-!
## A test for a particular row

An odd representative of $x$ is an odd start in the same
block whose height at time $t$ equals that of $x$
(`Fibers.hasOdd`). Now we have both directions. The test
with digits is necessary because two equal heights require
the same number of falls. It is sufficient because the copy
in the digit test gives a real start in the required block.
-/

def hasOdd (j t y : Nat) := ∃ x, inBlock j t x ∧ x%2=1 ∧ walk t x=y

theorem odd_iff_copy {j d t : Nat} {u : List Nat} (pos : 0<j) (z : 0<t)
    (a : legal d u) (l : u.length+d=t) :
    hasOdd j t (finish j d u) ↔ OddCopy d u := by
  constructor
  · rintro ⟨x,p,o,f⟩
    obtain ⟨y,q,h,g,_⟩ := digits_block j z a l
    have b := (block_falls pos p q (f.trans g.symm)).trans h
    obtain ⟨v,m,n,e,r⟩ := block_digits z p
    rw [b] at m n e
    exact ⟨v,m,r.mp o,(equal_finish j a m (by omega)).mp (f.symm.trans e)⟩
  · rintro ⟨v,m,r,s⟩
    have b := s.1
    obtain ⟨y,q,_,g,o⟩ := digits_block j z m (by omega)
    exact ⟨y,q,o.mpr r,g.trans ((equal_finish j a m b).mpr s).symm⟩

/-!
For the sufficient condition below we need only the
construction of a new start. It works even in block zero.
An even start with five falls and two rises can always be
replaced by an odd one. They have the same fall count and,
from this moment on, the same entire future.
-/

theorem odd_representative {j t x : Nat} (p : inBlock j t x)
    (many : 5≤falls t x) (up : 2≤oddCount t x) :
    ∃ y, inBlock j t y ∧ y%2=1 ∧ falls t y=falls t x ∧ walk t y=walk t x := by
  have s := split_count t x
  have z : 0<t := by omega
  obtain ⟨u,l,m,e,_⟩ := block_digits z p
  have b : OddCopy (falls t x) u := by
    apply Classical.byContradiction
    intro h
    have q := (hidden_list l (by omega) h).1
    unfold exceptional at q
    omega
  obtain ⟨v,a,o,same⟩ := b
  have f := same.1
  obtain ⟨y,q,c,g,r⟩ := digits_block j z a (by omega)
  rw [← (equal_finish j l a f).mpr same] at g
  exact ⟨y,q,r.mpr o,c,g.trans e.symm⟩

end Collatz.Fibers
