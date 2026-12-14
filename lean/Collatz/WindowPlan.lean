import Collatz.ReturnTrace

/-!
# Stopping before a specified climb

For a large cycle we can afford a generous allowance for the
first few climbs. On the scale of a shorter verified interval
a loss of even a few visits is expensive. Instead of always
running to the end of a table, stop **before** a particular
recorded cut. The number of visits left determines when to
stop. The same calculation works with any table.

A plan (`Windows.Plan`) has a budget at each row, a number of
rows to check, and a maximum number of visits per window.
For example, a cap of six means that if the target is seven
visits away we can safely use one more window. At six visits
we stop. The window could otherwise end past the target,
even if both have the same visit count.
-/

namespace Collatz.Windows

structure Plan where
  budget : Nat → Nat
  rows : Nat
  cap : Nat

end Collatz.Windows

namespace Collatz.Windows.Plan

open VisitPieces Ledger

/-- A budget of zero disallows a visit count above the cap
because the actual potential stays positive on large paths. -/
def limit (p : Plan) (i j : Nat) : Nat :=
  if j≤p.cap then p.budget (i+j) else 0

def Ready (p : Plan) : Prop :=
  0<p.cap ∧ p.cap≤8 ∧ ∀ i, i<p.rows → p.budget i+1170≤p.budget (i+1)

def need (p : Plan) (i r : Nat) : Prop :=
  i<p.rows ∧ 1000*r≤p.budget i ∧ p.budget (i+1)<p.budget i+585*r+1170

def test (p : Plan) (i r : Nat) : Bool :=
  check (fun j => p.limit i j) 127
    (root r (width (p.budget i) r) (p.budget i+585*(r:Int)))

def Tested (p : Plan) : Prop := ∀ i r, p.need i r → p.test i r

/-- All shorter climbs fit by the one-visit inequality. -/
def verify (p : Plan) : Bool :=
  (List.range p.rows).all fun i =>
    (List.range (p.budget i/1000+1)).all fun r =>
      decide (p.budget i+585*r+1170≤p.budget (i+1)) || p.test i r

theorem verify_sound {p : Plan} (h : p.verify) : p.Tested := by
  rintro i r ⟨early,size,hard⟩
  have row := List.all_eq_true.mp h i (List.mem_range.mpr early)
  have t := List.all_eq_true.mp row r (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at t
  exact t.resolve_left (by omega)

set_option exponentiation.threshold 1100 in
theorem positive_budget {x : Nat} (big : 2048≤x) : ¬Bound x (0:Nat) := by
  intro b
  have h := scaled_nat.mp b
  rw [weight,Nat.pow_zero,Nat.one_mul] at h
  have f := Nat.le_mul_of_pos_left ((x+1)^1000)
    (Nat.pow_pos (by decide : 0<2) (n:=585*height (x%27)))
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_left (by omega : 27<x+1)
    (by decide : 1000≠0)) (Nat.le_trans f h)

theorem advance {p : Plan} (ready : p.Ready) (tests : p.Tested)
    {i x : Nat} (early : i<p.rows) (l : Large x) (again : Recurrent x)
    (start : Bound x (p.budget i)) :
    ∃ t, 0<arrivals t x ∧ arrivals t x≤p.cap ∧
      Bound (walk t x) (p.budget (i+arrivals t x)) := by
  have allowed : p.limit i 1=p.budget (i+1) := ite_eq_left ready.1
  have checks : RowChecks (p.budget i) (p.limit i) := by
    intro r size hard
    rw [allowed] at hard
    exact tests i r ⟨early,size,hard⟩
  have inc := ready.2.2 i early
  obtain ⟨t,pos,_,cost⟩ := one_row checks (by omega) l (again 0) start
  have b := (start.after l t).weaken cost
  by_cases h : arrivals t x ≤ p.cap
  · rw [limit,ite_eq_left h] at b
    exact ⟨t,pos,h,b⟩
  · rw [limit,ite_eq_right h] at b
    exact False.elim (positive_budget (l t).1 b)

/-!
## The number of visits remaining

If we have already reached the end of the table, any remaining
distance is safe for the elementary growth rule. Otherwise use
it only for distances at most the cap. The row number $u$ and
the remaining distance $v$ always satisfy $u+v=i+j$ for the
initial row $i$ and original distance $j$. This is the reason
for keeping the actual arrival count in a window proof.
-/

theorem finish {p : Plan} (ready : p.Ready) (tests : p.Tested)
    {i x j : Nat} {e : Entry} (ok : e.valid) (room : i<p.rows+p.cap)
    (l : Large x) (again : Recurrent x) (start : Bound x (p.budget i))
    (path : Reach x j e.value) :
    ∃ u v, u+v=i+j ∧ u<p.rows+p.cap ∧ (u<p.rows → v≤p.cap) ∧
      (1000*e.loops+2000)*200^v≤(p.budget u+2000)*317^v := by
  induction j using Nat.strongRecOn generalizing i x with
  | ind j ih =>
    by_cases stop : i<p.rows → j≤p.cap
    · exact ⟨i,j,rfl,room,stop,Entry.later ok l start path⟩
    have early : i<p.rows := by omega
    obtain ⟨t,pos,le,b⟩ := advance ready tests early l again start
    obtain ⟨n,d,tail⟩ := path.after (show arrivals t x<j by omega)
    obtain ⟨u,v,eq,h,s,price⟩ := ih n (by omega) (by omega)
      (l.after t) (again.after t) b tail
    exact ⟨u,v,by omega,h,s,price⟩

/-!
## Entering a plan and reading its table

A threshold $q2^s$ gives $x+1\le q2^s$ at the cut. The largest
residue height costs 1755 units. The fixed inequality for $q$
in `enter` accounts for that height and the division by 27.
For a plan with a price $a$ and an early allowance $C$,
`Priced` is the integer form of
$$
 B_i+2000 \le a(317/200)^i + C [i<\mathrm{rows}].
$$
Only the early allowance can be multiplied by up to $k^\mathrm{cap}$
when stopping just before the specified climb.
-/

set_option exponentiation.threshold 1800 in
theorem enter {x q s f B : Nat} (small : x<q*2^s)
    (fixed : 2^1755*q^1000 ≤ 27^1000*2^f) (room : f+1000*s≤B) :
    Bound x B := by
  have a := Nat.pow_le_pow_left (show x+1≤q*2^s by omega) 1000
  have h := Nat.pow_le_pow_right (by decide : 0<2)
    (show 585*height (x%27)≤1755 from Nat.mul_le_mul_left 585 (ht_le _))
  apply scaled_nat.mpr
  refine Nat.le_trans (Nat.mul_le_mul h a) ?_
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc,Nat.mul_comm (2^B)]
  refine Nat.le_trans (Nat.mul_le_mul_right _ fixed) ?_
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.mul_comm s]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)

def Priced (p : Plan) (a C : Nat) : Prop :=
  ∀ i, i<p.rows+p.cap →
    (p.budget i+2000)*200^i ≤ a*317^i + (if i<p.rows then C*200^i else 0)

theorem priced_of_table {p : Plan} {a C : Nat}
    (table : ∀ i : Fin (p.rows+p.cap), (p.budget i+2000)*200^i.val ≤
      a*317^i.val + (if i.val<p.rows then C*200^i.val else 0)) :
    p.Priced a C := fun i hi => table ⟨i,hi⟩

end Collatz.Windows.Plan
