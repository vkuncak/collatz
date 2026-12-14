import Collatz.MeetingDigits

/-!
# Following two histories at once

A shared height in the [last-step rule](results.html#r-meet-rec)
comes from two words with different final letters. Read
their reversed digit lists side by side. We used to hold one
of the lists fixed and count its rivals. Now vary **both**
lists. How many different times can we repeat a state?

Save the current digits $a,b$ and the integer carry $q$
in a state (`Fibers.PairState`). Each digit may decrease
or stay put. A move to $(c,e,r)$ must satisfy
$$
 3r=2^c-2^e+2q .
$$
Each accepted pair of digits determines the next state
uniquely (`Fibers.Move`). The state can be repeated for
as many letters as we like precisely when $q=2^a-2^b$
(`Fibers.Loops`).
-/

namespace Collatz.Fibers

structure PairState where
  a : Nat
  b : Nat
  q : Int
  deriving DecidableEq

def Move (s t : PairState) : Prop :=
  t.a≤s.a ∧ t.b≤s.b ∧ 3*t.q=num t.a t.b s.q

def Loops (s : PairState) : Prop := s.q = offset s.a s.b

def floorDigit (s : PairState) := min s.a s.b

def bounded (d : Nat) (s : PairState) :=
  s.a≤d ∧ s.b≤d ∧ s.q.natAbs≤2^d

def nextPair (q : Int) (a b : Nat) : PairState := ⟨a,b,num a b q/3⟩

theorem loop_iff (s : PairState) : Move s s ↔ Loops s := by
  unfold Move Loops num
  omega

theorem move_iff {s t : PairState} :
    Move s t ↔ t.a≤s.a ∧ t.b≤s.b ∧ 3 ∣ num t.a t.b s.q ∧
      t=nextPair s.q t.a t.b := by
  cases t with
  | mk a b q =>
    simp [Move,nextPair]
    omega

theorem move_bound {d : Nat} {s t : PairState} (p : bounded d s) (m : Move s t) :
    bounded d t := by
  obtain ⟨h,k,e⟩ := m
  have x := Nat.le_trans h p.1
  have y := Nat.le_trans k p.2.1
  have z := next_size x y p.2.2
  rw [← e] at z
  exact ⟨x,y,by omega⟩

/-!
## Moves away from a state

Neither digit can increase. While both stay fixed and
the state cannot repeat, the nonzero distance from the
loop value gains a factor of two at each step. Thus we
can reuse the [rank](results.html#r-carry-rank) from the
one-list argument. The rank below (`Fibers.pairRank`)
also allows the first digit to decrease.
-/

def pairRank (d : Nat) (s : PairState) :=
  s.a*cap d + rank d s.a s.b s.q

theorem move_rank {d : Nat} {s t : PairState} (p : bounded d s) (m : Move s t)
    (n : s ≠ t) : pairRank d t < pairRank d s := by
  obtain ⟨a,b,e⟩ := m
  unfold pairRank
  by_cases eq : t.a=s.a
  · rw [eq] at e ⊢
    have ok : 3 ∣ num s.a t.b s.q := ⟨t.q,e.symm⟩
    have change : t.b≠s.b ∨ s.q≠offset s.a s.b := by
      apply Decidable.byContradiction
      intro h
      have f : t.b=s.b := by omega
      rw [f,num] at e
      have g : s.q=t.q := by omega
      apply n
      cases s
      cases t
      simp_all
    have r := rank_drops p.1 p.2.1 p.2.2 b ok change
    rw [show num s.a t.b s.q/3=t.q by omega] at r
    omega
  · have z := below_cap (Nat.le_trans b p.2.1) t.a t.q
    have r := Nat.mul_le_mul_right (cap d) (show t.a+1≤s.a by omega)
    rw [Nat.add_mul,Nat.one_mul] at r
    omega

/-!
## Can the carry return to zero?

After a difference it cannot. For the proof, keep track
of the factor $2^{\min(a,b)}$ dividing the carry
(`Fibers.aligned`). At a move to digits $c,e$ with
$c<e$, divide the numerator $2^c-2^e+2q$ by $2^c$.
The quotient is odd. For $e<c$ the same argument works
with the opposite digit. With $c=e$ a new carry of zero
would require an old carry of zero.

In particular every loop after the first difference has
**unequal** digits. This is needed when we compare two
successive loops.
-/

def aligned (s : PairState) : Prop := (2:Int)^floorDigit s ∣ s.q

theorem times_three {n : Nat} {z : Int} (p : (2:Int)^n ∣ 3*z) :
    (2:Int)^n ∣ z := by
  obtain ⟨k,e⟩ := p
  have d : 3 ∣ 2^n*k := ⟨z,e.symm⟩
  obtain ⟨u,rfl⟩ := three_cancel n k d
  refine ⟨u,?_⟩
  rw [Int.mul_left_comm] at e
  omega

theorem pow_div {a b : Nat} (le : a≤b) : (2:Int)^a ∣ (2:Int)^b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨2^k,Int.pow_add ..⟩

theorem raised_div {a b : Nat} {q : Int} (p : a≤b) (h : (2:Int)^b ∣ q) :
    (2:Int)^a ∣ q :=
  Int.dvd_trans (pow_div p) h

theorem move_aligned {s t : PairState} (m : Move s t) (p : aligned s) :
    aligned t := by
  obtain ⟨a,b,e⟩ := m
  apply times_three
  rw [e,num,offset]
  exact Int.dvd_add (Int.dvd_sub (pow_div (Nat.min_le_left ..))
    (pow_div (Nat.min_le_right ..)))
    (Int.dvd_mul_of_dvd_right (raised_div (show floorDigit t ≤ floorDigit s by
      unfold floorDigit; omega) p))

theorem odd_gap {a b : Nat} (lt : a<b) : ¬ (2:Int)^(a+1) ∣ offset a b := by
  intro h
  have y : (2:Int)^(a+1) ∣ (2:Int)^b := pow_div lt
  have z := Int.dvd_add h y
  rw [offset,Int.sub_add_cancel] at z
  obtain ⟨u,e⟩ := z
  rw [Int.pow_succ,Int.mul_assoc] at e
  have f : (1:Int)=2*u := Int.eq_of_mul_eq_mul_left
    (show (2:Int)^a≠0 from Int.ne_of_gt (Int.pow_pos (by decide))) (by rw [Int.mul_one]; exact e)
  omega

theorem move_zero {s t : PairState} (m : Move s t) (p : aligned s) (z : t.q=0) :
    t.a=t.b ∧ s.q=0 := by
  obtain ⟨a,b,e⟩ := m
  have l : floorDigit t ≤ floorDigit s := by unfold floorDigit; omega
  have h : (2:Int)^(floorDigit t+1) ∣ 2*s.q := by
    rw [Int.pow_succ']
    exact Int.mul_dvd_mul (Int.dvd_refl _) (raised_div l p)
  unfold num at e
  have d : (2:Int)^(floorDigit t+1) ∣ offset t.a t.b := by
    rw [show offset t.a t.b= -(2*s.q) by omega]
    exact Int.dvd_neg.mpr h
  have k : t.a=t.b := by
    rcases Nat.lt_trichotomy t.a t.b with lt|eq|gt
    · rw [floorDigit,Nat.min_eq_left (Nat.le_of_lt lt)] at d
      exact (odd_gap lt d).elim
    · exact eq
    · rw [floorDigit,Nat.min_eq_right (Nat.le_of_lt gt)] at d
      apply False.elim
      apply odd_gap gt
      rw [show offset t.b t.a= -offset t.a t.b by unfold offset; omega]
      exact Int.dvd_neg.mpr d
  rw [k,offset] at e
  exact ⟨k,by omega⟩

inductive Travels (s : PairState) : PairState → Prop where
  | stay : Travels s s
  | step {u v} (p : Travels s u) (m : Move u v) : Travels s v

theorem travels_then {s u v : PairState} (p : Travels s u) (r : Travels u v) :
    Travels s v := by
  induction r with
  | stay => exact p
  | step _ m ih => exact ih.step m

theorem travels_bound {d : Nat} {s t : PairState} (p : bounded d s) (m : Travels s t) :
    bounded d t := by
  induction m with
  | stay => exact p
  | step _ r ih => exact move_bound ih r

theorem travels_rank {d : Nat} {s t : PairState} (p : bounded d s) (m : Travels s t) :
    pairRank d t ≤ pairRank d s := by
  induction m with
  | stay => exact Nat.le_refl _
  | @step u v q r ih =>
    by_cases e : u=v
    · subst v
      exact ih
    · exact Nat.le_trans (Nat.le_of_lt (move_rank (travels_bound p q) r e)) ih

theorem travels_different {s t : PairState} (p : aligned s) (n : s.q≠0)
    (m : Travels s t) : aligned t ∧ t.q≠0 := by
  induction m with
  | stay => exact ⟨p,n⟩
  | step _ r ih =>
    exact ⟨move_aligned r ih.1,fun e => ih.2 (move_zero r ih.1 e).2⟩

theorem unequal_loop {s : PairState} (n : s.q≠0) (l : Loops s) : s.a≠s.b := by
  intro h
  unfold Loops offset at l
  rw [h] at l
  omega

theorem first_move {d b : Nat} {q : Int} (lt : b<d)
    (r : Move ⟨d,d,0⟩ ⟨d,b,q⟩) :
    b+2≤d ∧ aligned ⟨d,b,q⟩ ∧ q≠0 := by
  have h : aligned ⟨d,d,0⟩ := Int.dvd_zero _
  have n : q≠0 := fun e => (Nat.ne_of_gt lt) (move_zero r h e).1
  refine ⟨?_,move_aligned r h,n⟩
  by_cases e : d=b+1
  · have z : 3*q=num d b 0 := r.2.2
    rw [e,num,offset,Int.pow_succ] at z
    have u := three_cancel b 1 (by exact ⟨q,by omega⟩)
    omega
  · omega

end Collatz.Fibers
