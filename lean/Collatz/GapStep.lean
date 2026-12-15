import Collatz.CutLabels

/-!
# Two integers to follow a rival

At a cut we know that the other path has one more rise
left. After the first aligned step it can never again have
more rises remaining. To go from one extra rise to none
in one step the first pair must be a fall against a rise.

From now on write $k$ for **our** surplus in remaining rises.
Let $X,Z$ denote the current values. Instead of the difference
from the preceding lesson, we keep
$$
 b=Z-3^kX.
$$
The change of sign will let us work with positive numbers.
When $k=0$, $b$ is just the distance to a larger rival input.

Suppose the next bits are $i,j$, original then rival.
The parity of $b$ tells us if they differ. Counting rises
and subtracting the two shortcut equations gives
$$
 k'=k+j-i,
$$
$$
  2b'=3^j b+j-3^{k'}i .
$$
Thus **the original bit determines both updates**. No
knowledge of $X$ or $Z$ is required.
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct Neighbors Coordinated

variable {x y z k l : Nat} {i j : Bool} {p q u v : Word} {b : Int}

def room (k x z : Nat) : Int := z - (3:Int)^k*x

def reply (b : Int) (i : Bool) : Bool := if b%2=0 then i else !i

def carry (b : Int) (l : Nat) (i j : Bool) : Int :=
  ((if j then 3*b+1 else b) - if i then (3:Int)^l else 0)/2

theorem single_line (a : Line (i::u) x y) :
    x%2=i.toNat ∧ Line u (T x) y := by
  have h : Line ([i]++u) x y := a
  obtain ⟨m,e,f⟩ := h.split
  have g : T x=m := e.orbit_eq
  exact ⟨a.matches.1,g.symm ▸ f⟩

theorem room_bit (d : x%2=i.toNat) (e : z%2=j.toNat) : reply (room k x z) i=j := by
  have h : ((3:Int)^k*x)%2=x%2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Int.pow_succ',Int.mul_assoc];omega
  unfold reply room
  cases i <;> cases j <;> simp at d e ⊢ <;> omega

theorem room_step (d : x%2=i.toNat) (e : z%2=j.toNat)
    (h : k+j.toNat=l+i.toNat) :
    room l (T x) (T z)=carry (room k x z) l i j := by
  have step {t : Nat} {q : Bool} (u : t%2=q.toNat) :
      2*(T t:Int)=(3:Int)^q.toNat*t+q.toNat := by
    cases q <;> simp [T] at u ⊢ <;> split <;> omega
  have f : (3:Int)^l*3^i.toNat=3^j.toNat*3^k := by
    rw [Int.mul_comm (3^j.toNat),← Int.pow_add,← Int.pow_add,h]
  have t : 2*room l (T x) (T z) =
      (3:Int)^j.toNat*room k x z+j.toNat-3^l*i.toNat := by
    unfold room
    rw [Int.mul_sub,step e,Int.mul_left_comm 2,step d,Int.mul_add,
      ← Int.mul_assoc (3^l),f,Int.mul_assoc (3^j.toNat),Int.mul_sub]
    omega
  unfold carry
  cases i <;> cases j <;> simp at t ⊢ <;> omega

/-!
# An exact stopping rule

The first losing word ends with a rise and its rival
ends with a fall. Immediately before this last step the
remaining counts are one and zero and $Z=3X+1$.
That is precisely $k=b=1$. A nonpositive $b$ can never
become positive. A negative $k$ is excluded by shortest
length.

The function `Multiplier.clearRun` checks whether this
last step is impossible at **every** prefix of a list of
bits, including the empty prefix. At each place it tries
the ending first. Only then does it read the next ordinary
bit. A false answer by itself need not give a rival, since
the initial difference could be fictitious.
-/

theorem carry_back (a : 0<carry b l i j) : 0<b := by
  have t : 0≤(3:Int)^l := Int.pow_nonneg (by decide)
  unfold carry at a
  cases i <;> cases j <;> simp at a <;> omega

def clearRun : Word → Nat → Int → Bool
  | [], k, b => decide (k≠1 ∨ b≠1)
  | i::u, k, b =>
    if b≤0 then true else if k=1 ∧ b=1 then false else
    let j := reply b i
    if k+j.toNat<i.toNat then true else
    let l := k+j.toNat-i.toNat
    clearRun u l (carry b l i j)

def AllTails (u v : Word) : Prop :=
  ∀ p q r s : Word, u=p++r → v=q++s → p.length=q.length → ones s≤ones r

theorem AllTails.start (a : AllTails u v) : ones v≤ones u :=
  a [] [] u v rfl rfl rfl

theorem AllTails.tail (a : AllTails (i::u) (j::v)) : AllTails u v := by
  rintro p q r s rfl rfl l
  exact a (i::p) (j::q) r s rfl rfl (by simpa)

theorem end_room (a : Line [true] x y) (d : Line [false] z y) : room 1 x z=1 := by
  have h : 2*y=3*x+1 := by simpa [Line,ones,C] using a
  have g : 2*y=z := by simpa [Line,ones,C] using d
  unfold room
  simp
  omega

theorem run_hits (p q r : Word) (e : p.length=q.length)
    (a : AllTails (p++[true]) (q++[false]))
    (s : Line (p++[true]) x y) (t : Line (q++[false]) z y)
    (h : ones (p++[true])=ones (q++[false])+k) :
    0<room k x z ∧ clearRun (p++r) k (room k x z)=false := by
  induction p generalizing q x z k with
  | nil =>
    obtain rfl : q=[] := List.eq_nil_of_length_eq_zero e.symm
    obtain rfl : k=1 := by simpa [ones] using h.symm
    rw [end_room s t]
    cases r <;> simp [clearRun]
  | cons i p ih =>
    cases q with
    | nil => simp at e
    | cons j q =>
      rw [List.cons_append] at a s h
      rw [List.cons_append] at a t h
      obtain ⟨d,g⟩ := single_line s
      obtain ⟨f,m⟩ := single_line t
      obtain ⟨l,b⟩ := Nat.exists_eq_add_of_le a.tail.start
      have u : k+j.toNat=l+i.toNat := by
        cases i <;> cases j <;> simp [before_rise,before_fall] at h ⊢ <;> omega
      obtain ⟨c,v⟩ := ih q (by simpa using e) a.tail g m b
      rw [room_step d f u] at c v
      have cp := carry_back c
      refine ⟨cp,?_⟩
      rw [List.cons_append,clearRun,ite_eq_right (Int.not_le_of_gt cp)]
      split
      · rfl
      simp only [room_bit d f,ite_eq_right (by omega : ¬ k+j.toNat<i.toNat),
        show k+j.toNat-i.toNat=l by omega]
      exact v

end Collatz.Multiplier
