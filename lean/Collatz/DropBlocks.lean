import PrefixScan
import Collatz.Prefix
import Collatz.Lift
import Collatz.PeakTail

/-!
# The meaning of a successful jump

For a current value $y$ and a starting value $x$, the predicate
`DropScan.Until` asks for some $j$ within budget at which
$T^j(y)<x$. It also requires a specified condition on all
positions **before** $j$. The condition can depend on both
the date and the height.

In the complete check (`DropScan.Safe`) the condition
(`DropScan.Mark`) allows heights below the proposed peak.
Equality needs a listed pair and a date no earlier than the
proposed first date. After a jump we have to shift the
dates in this condition. That is the role of `DropScan.prepend`.
-/

namespace Collatz.DropScan

variable {p : Target} {x y i k w H b f : Nat}

def Allowed (p : Target) (i z : Nat) : Prop :=
  z < p.high ∨ (z = p.high ∧ p.first ≤ i)

def Mark (p : Target) (x i z : Nat) : Prop :=
  z < p.high ∨ (z = p.high ∧ p.first ≤ i) ∧ (x,i) ∈ p.visits

def Until (x y f : Nat) (P : Nat → Nat → Prop) : Prop :=
  ∃ j ≤ f, walk j y < x ∧ ∀ i, i < j → P i (walk i y)

def Safe (p : Target) (x : Nat) : Prop :=
  Until x x p.limit (Mark p x)

theorem done {P : Nat → Nat → Prop} (h : y < x) : Until x y f P :=
  ⟨0,Nat.zero_le _,h,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩

theorem prepend {P : Nat → Nat → Prop} (left : ∀ i, i < w → P i (walk i y))
    (right : Until x (walk w y) f (fun i => P (w+i))) :
    Until x y (w+f) P := by
  obtain ⟨j,l,u,h⟩ := right
  refine ⟨w+j,Nat.add_le_add_left l w,?_,?_⟩
  · rw [walk,orbit_add]
    exact u
  intro i g
  by_cases e : i < w
  · exact left i e
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [walk,orbit_add]
  exact h a (by omega)

theorem step_eq (y : Nat) : step y = T y := Prefix.fast_eq y

/-!
## Checking the table entry and the gap between entries

The [binary lift](Chapter04.html) (`walk_lift`) proves the
lookup formula. The remainder is always a valid array index.
To bound a position $i\le w$, multiply the inequality
$2^i(T^i(y)+1)\le 3^i(y+1)$ by $2^{w-i}$, and use
$2^{w-i}\le3^{w-i}$. Our test gives
$3^w(y+1)\le2^w H$. Hence $T^i(y)+1\le H$.
The extra one is what rules out a hidden tie.
-/

theorem cell_eq (w y : Nat) : cell w y = (walk w y,3^oddCount w y) := by
  induction w generalizing y with
  | zero => rfl
  | succ w ih =>
    rw [cell,step_eq,ih,oddCount,Nat.pow_add]
    have h : 3^(y%2) = 1+2*(y%2) := by
      rcases (show y%2=0 ∨ y%2=1 by omega) with e|e <;> rw [e] <;> rfl
    rw [h]
    rfl

theorem jump_eq (w H y : Nat) : jump (make w H) y = walk w y := by
  unfold jump make
  dsimp only
  rw [Array.getElem?_eq_getElem (by
    rw [Array.size_ofFn];exact Nat.mod_lt _ (Nat.two_pow_pos w)),Array.getElem_ofFn]
  simp only [Option.getD_some,cell_eq]
  rw [← (walk_lift w (y % 2^w) (y / 2^w)).1,Nat.mod_add_div]

theorem block_guard (h : 3^w*(y+1) ≤ 2^w*H) (l : i ≤ w) :
    walk i y < H := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have a := Nat.le_trans (Nat.mul_le_mul_left (2^j) (PeakTail.envelope y i))
      (Nat.mul_le_mul_right (3^i*(y+1)) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j))
  rw [Nat.add_comm i j,Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc] at h
  have e := Nat.le_trans a h
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left e (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

theorem hops_sound (ok : hops (make w H) x b y = true) :
    Until x y (b*w) (fun _ z => z < H) := by
  induction b generalizing y with
  | zero =>
    rw [hops,Nat.blt_eq] at ok
    exact done ok
  | succ b ih =>
    rw [hops,Bool.or_eq_true,Nat.blt_eq,Bool.and_eq_true,Nat.blt_eq,jump_eq] at ok
    rcases ok with h | ⟨e,h⟩
    · exact done h
    rw [Nat.succ_mul,Nat.add_comm]
    apply prepend _ (ih h)
    intro i l
    apply block_guard (w:=w) _ (Nat.le_of_lt l)
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mp e

theorem detailed_sound (ok : detailed p x f i y = true) :
    Until x y f (fun a => Mark p x (i+a)) := by
  induction f generalizing i y with
  | zero =>
    rw [detailed,Nat.blt_eq] at ok
    exact done ok
  | succ f ih =>
    rw [detailed,Bool.or_eq_true,Nat.blt_eq,Bool.and_eq_true,Bool.or_eq_true,
      Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,beq_iff_eq,List.contains_iff_mem,step_eq] at ok
    rcases ok with h | ⟨e,h⟩
    · exact done h
    rw [Nat.add_comm]
    apply prepend (w:=1)
    · intro a l
      have : a = 0 := by omega
      subst a
      exact e
    simpa only [Nat.add_assoc,walk,orbit] using ih h

end Collatz.DropScan
