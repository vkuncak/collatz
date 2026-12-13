import Collatz.OddFront
import Collatz.RiseDeficit
import Collatz.Lift

/-!
# Testing a candidate without knowing the start

Suppose the reference path has two rises before every fall (`Spread.Spaced`).
The reference starts at $x$, the rival at $y$, and both end at the same point
after $t$ steps. Keep just two integers (`Spread.State`). The first, $r$,
counts the rises lost by the rival. The second, $a$, measures the slack in the
last inequality,
$$
y+2^r=3^r(x+1)+a .
$$
We know $a\ge0$. Also $a+1<4\cdot3^r+2^r$ by the correction bound. At $r=0$
the only possible value is zero (`Spread.State.Valid`).

After reading a block, either `1` or `110`, we can update both numbers without
knowing $x$ (`Spread.State.take`). This lets us exclude candidates for words
of **all** lengths by a finite computation. The deficit $r$ can go up as well
as down. We will need a proof that the particular set used in the exclusion is
closed (`Spread.State.closed`).
-/

namespace Collatz.Spread

open WordGrowth ShiftBridge

/-- The rival's deficit $r$ in the number of rises, and its offset $a$ in $y+2^r=3^r(x+1)+a$. -/
structure State where
  r : Nat
  a : Nat
deriving DecidableEq, Repr

namespace State

/-- The offset lies within the arithmetic bound for this deficit. It must vanish
when the deficit vanishes. -/
def Valid (s : State) : Prop :=
  s.a+1<4*3^s.r+2^s.r ∧ (s.r=0 → s.a=0)

instance (s : State) : Decidable s.Valid := by unfold Valid; infer_instance

/-- The paths actually meet at time $t$ and the two integers in this state
describe their counts and starts correctly. -/
def Fits (s : State) (t x y : Nat) : Prop :=
  walk t y=walk t x ∧ oddCount t x=oddCount t y+s.r ∧
  y+2^s.r=3^s.r*(x+1)+s.a

theorem valid {s : State} {t x y : Nat} (p : Spaced t x) (m : s.Fits t x y) :
    s.Valid := by
  obtain ⟨ep,cnt,form⟩ := m
  constructor
  · have cap := (budget p.safe).four p.head
    have ref := identity t x
    have alt := identity t y
    rw [ep] at alt
    rw [cnt,Nat.pow_add,Nat.mul_assoc] at ref
    rw [cnt,Nat.pow_add,Nat.mul_left_comm] at cap
    have bound : y+1 < 3^s.r*(x+1)+4*3^s.r := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^oddCount t y)
      rw [Nat.mul_add _ _ (4*3^s.r)]
      omega
    omega
  intro r
  rw [r] at cnt form
  have := (optimal p.safe).2 p.head y ep cnt
  simp only [Nat.pow_zero,Nat.one_mul] at form
  omega

theorem encode {t x y r : Nat} (p : Spaced t x)
    (ep : walk t y=walk t x) (cnt : oddCount t x=oddCount t y+r) :
    ∃ a, Fits ⟨r,a⟩ t x y :=
  let ⟨a,f⟩ := Nat.exists_eq_add_of_le (p.safe.price ep cnt)
  ⟨a,ep,cnt,f⟩

/-!
## Reading a block

For either block length $j$, all reference starts have the form
$j+2^j k$. Take the sample start $j$ and compute its rival by
the formula above. Varying $k$ changes that rival by $2^j3^r k$.
Consequently the first $j$ parity bits on each side stay fixed.

Write $h,g$ for the sample rise counts. The new deficit is
$r'=r+g-h$. The new states on the two paths differ from their
sample values by $3^h k$ and $3^{r+g}k$. These terms cancel in
the formula for the new discrepancy. This is why a single sample
is enough at every transition.
-/

/-- The candidate rival reconstructed from the reference start and the current state. -/
def start (s : State) (x : Nat) := 3^s.r*(x+1)+s.a-2^s.r

theorem start_eq (s : State) (x : Nat) :
    s.start x+2^s.r=3^s.r*(x+1)+s.a := by
  have a := Nat.pow_le_pow_left (by decide : 2≤3) s.r
  have b := Nat.le_mul_of_pos_right (3^s.r) (by omega : 0<x+1)
  exact Nat.sub_add_cancel (by omega)

/-- Read a reference block of length 1 or 3 and update the two integers. An
impossible update can return `none`. -/
def take (s : State) (j : Nat) : Option State :=
  let z := s.start j
  let b := s.r + oddCount j z
  let h := oddCount j j
  let r := b-h
  let v := walk j z + 2^r
  let w := 3^r*(walk j j+1)
  let q : State := ⟨r,v-w⟩
  if h≤b ∧ w≤v ∧ q.Valid then some q else none

theorem block_lift {t x : Nat} (p : Spaced t x) (pos : 0<t) :
    let j := block t x
    ∃ k, x=j+2^j*k := by
  have x1 := p.head.1 pos
  dsimp only [block]
  split
  · next h =>
      have x2 := p.head.2 (by omega)
      have e : T (T x)%2=0 := h.2
      have u : 2*T x=3*x+1 := by unfold T; split <;> omega
      have v : 2*T (T x)=3*T x+1 := by
        rw [show T (T x)=(3*T x+1)/2 by rw [T,ite_eq_right (by omega)]]
        omega
      exact ⟨x/8,by omega⟩
  · exact ⟨x/2,by omega⟩

theorem take_of {s q : State} {j x y k : Nat}
    (shape : x=j+2^j*k) (base : y+2^s.r=3^s.r*(x+1)+s.a)
    (counts : q.r+oddCount j x=s.r+oddCount j y)
    (next : walk j y+2^q.r=3^q.r*(walk j x+1)+q.a) (ok : q.Valid) :
    s.take j=some q := by
  have form : y=s.start j+2^j*(3^s.r*k) := by
    rw [shape,Nat.add_right_comm j (2^j*k),Nat.mul_add,
      Nat.mul_left_comm (3^s.r) (2^j)] at base
    have := s.start_eq j
    omega
  rw [shape,form,(walk_lift _ _ _).2,(walk_lift _ _ _).2] at counts
  rw [shape,form,(walk_lift _ _ _).1,(walk_lift _ _ _).1,
    Nat.add_right_comm (walk j j),Nat.mul_add (3^q.r),← Nat.mul_assoc (3^q.r),
    ← Nat.pow_add,counts,Nat.pow_add,Nat.mul_assoc (3^s.r),
    Nat.mul_left_comm (3^s.r) (3^oddCount j (s.start j))] at next
  have val : walk j (s.start j)+2^q.r=3^q.r*(walk j j+1)+q.a := by omega
  simp only [take,show s.r+oddCount j (s.start j)-oddCount j j=q.r by omega,val,
    Nat.add_sub_cancel_left]
  rw [ite_eq_left ⟨by omega,by omega,ok⟩]

theorem progress {s : State} {t x y : Nat} (p : Spaced t x) (pos : 0<t)
    (m : s.Fits t x y) :
    let j := block t x
    ∃ q, s.take j=some q ∧ q.Fits (t-j) (walk j x) (walk j y) := by
  let j := block t x
  obtain ⟨_,len,_,tail,_⟩ := p.next pos
  have e : walk (t-j) (walk j y)=walk (t-j) (walk j x) := by
    unfold walk j
    rw [← orbit_add,← orbit_add,Nat.add_sub_of_le len]
    exact m.1
  obtain ⟨r,c,_⟩ := (optimal tail.safe).1 (walk j y) e
  obtain ⟨a,f⟩ := encode tail e c
  obtain ⟨k,hk⟩ := block_lift p pos
  have a1 := oddCount_add j (t-j) x
  have a2 := oddCount_add j (t-j) y
  rw [Nat.add_sub_of_le len] at a1 a2
  have c' := m.2.1
  dsimp only [j] at a1 a2 c
  refine ⟨⟨r,a⟩,take_of hk m.2.2 ?_ f.2.2 (valid tail f),f⟩
  dsimp only
  omega

theorem transfer {s q : State} {j x y k : Nat}
    (shape : x=j+2^j*k) (base : y+2^s.r=3^s.r*(x+1)+s.a)
    (tr : s.take j=some q) : q.r+oddCount j x=s.r+oddCount j y ∧
      walk j y+2^q.r=3^q.r*(walk j x+1)+q.a := by
  have form : y=s.start j+2^j*(3^s.r*k) := by
    rw [shape,Nat.add_right_comm j (2^j*k),Nat.mul_add,
      Nat.mul_left_comm (3^s.r) (2^j)] at base
    have := s.start_eq j
    omega
  simp only [take] at tr
  split at tr
  · next h =>
      have num : q.r+oddCount j j=s.r+oddCount j (s.start j) := by
        rw [← Option.some.inj tr]
        exact Nat.sub_add_cancel h.1
      have val : walk j (s.start j)+2^q.r=3^q.r*(walk j j+1)+q.a := by
        rw [← Option.some.inj tr]
        exact (Nat.add_sub_of_le h.2.1).symm
      rw [shape,form,(walk_lift _ _ _).2,(walk_lift _ _ _).2,
        (walk_lift _ _ _).1,(walk_lift _ _ _).1,Nat.add_right_comm (walk j j),
        Nat.mul_add (3^q.r),← Nat.mul_assoc (3^q.r),← Nat.pow_add,num,
        Nat.pow_add,Nat.mul_assoc (3^s.r),Nat.mul_left_comm (3^s.r) (3^oddCount j (s.start j))]
      exact ⟨rfl,by omega⟩
  contradiction

theorem fits_iff {s : State} {t x y : Nat} (p : Spaced t x) (pos : 0<t)
    (base : y+2^s.r=3^s.r*(x+1)+s.a) :
    let j := block t x
    s.Fits t x y ↔ ∃ q, s.take j=some q ∧ q.Fits (t-j) (walk j x) (walk j y) := by
  refine ⟨progress p pos,?_⟩
  rintro ⟨q,tr,ep,cnt,_⟩
  obtain ⟨k,hk⟩ := block_lift p pos
  have c := (transfer hk base tr).1
  have h := (p.next pos).2.1
  refine ⟨?_,?_,base⟩
  · unfold walk at ep
    rwa [← orbit_add,← orbit_add,Nat.add_sub_of_le h] at ep
  · have a := oddCount_add (block t x) (t-block t x) x
    have b := oddCount_add (block t x) (t-block t x) y
    rw [Nat.add_sub_of_le h] at a b
    omega

/-!
## Certifying that a set of states cannot meet

A finite list is a certificate if every listed state still has
a positive deficit and every possible transition either fails or
returns to the list. There is no cutoff on the length of the word.
Every block shortens it, so reaching the end while still in the
list is impossible. Cycles among the listed states are harmless.
-/

/-- The attempted update either fails or stays in the proposed list of impossible states. -/
def stays (bad : List State) : Option State → Bool
  | none => true
  | some q => decide (q ∈ bad)

/-- All listed deficits are positive and neither allowed block can lead out of the
list via a successful update. -/
def closed (bad : List State) : Bool :=
  bad.all (fun s => decide (0<s.r) && stays bad (s.take 1) && stays bad (s.take 3))

theorem reject {bad : List State} (check : closed bad=true) {s : State}
    (mem : s∈bad) {t x y : Nat} (p : Spaced t x) : ¬s.Fits t x y := by
  induction t using Nat.strongRecOn generalizing x y s with
  | ind t ih =>
    intro m
    have a := List.all_eq_true.mp check s mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    have pos : 0<t := by
      apply Nat.pos_of_ne_zero
      intro z
      have c := m.2.1
      rw [z,oddCount,oddCount] at c
      omega
    obtain ⟨one,_,_,tail,_⟩ := p.next pos
    obtain ⟨q,tr,f⟩ := progress p pos m
    have b : stays bad (s.take (block t x))=true := by
      unfold block
      split
      · exact a.2
      exact a.1.2
    rw [tr,stays,decide_eq_true_eq] at b
    exact ih _ (by omega) b tail f

end State
end Collatz.Spread
