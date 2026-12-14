import Collatz.WindowBound
import Collatz.Adjacent

/-!
# One row of a window calculation

To change the numerical bound we will choose different starting
budgets. The proof below is shared by all these calculations.
It takes a budget $B$ and an arbitrary table $L$ telling us
how much is allowed after one, two, up to eight new visits.
We require $B+1170\le L(1)$ so that an arrival by itself fits.

We aim to prove that **some** stopping point meets its budget.
Knowing that a later visit exists is necessary. The path can
take as many steps as it needs to get to its first climb or
its first arrival. Only the exceptional long climbs require
binary trees (`RowChecks`).
-/

namespace Collatz.Windows

open VisitPieces

/-!
## Reaching the first event

Before a new visit or the first rise at residue 26, the
integer charge cannot be positive. A rise there or a visit is
therefore the first event requiring any budget. We find it by
walking towards a known future visit. No bound on the distance
to the visit is needed.
-/

def Event (x : Nat) := arriving x=1 ∨ (x%27=26 ∧ x%2=1)

theorem nonpositive {x : Nat} (unit : x%3≠0) (quiet : ¬ Event x) :
    cost (x%27) (x%2)≤0 := by
  have eq : arriving x=(if residue (x%27) (x%2)=20 then 1 else 0) := by
    rw [residue_eq]; rfl
  have c : ∀ v : Fin 27, ∀ b : Fin 2, v.val%3≠0 →
      (if residue v b=20 then 1 else 0)≠1 → ¬(v.val=26 ∧ b.val=1) →
      cost v b≤0 := by decide +kernel
  unfold Event at quiet
  rw [eq] at quiet
  exact c ⟨x%27,by omega⟩ ⟨x%2,by omega⟩ (by change x%27%3≠0; omega)
    (fun a => quiet (.inl a)) (fun a => quiet (.inr a))

theorem first_event {x t : Nat} (l : Large x) (pos : 0<t)
    (hit : InS (walk t x)) :
    ∃ n, arrivals n x=0 ∧ score n x≤0 ∧ Event (walk n x) := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    by_cases e : Event x
    · exact ⟨0,rfl,Int.le_refl _,e⟩
    have no : arriving x=0 := by
      have a : arriving x≠1 := fun h => e (.inl h)
      unfold arriving at a ⊢
      split at a <;> simp_all
    have ht : 0<t := by
      cases t with
      | zero =>
        change T x%27=20 at hit
        rw [arriving,ite_eq_left hit] at no
        omega
      | succ _ => omega
    obtain ⟨n,a,b,d⟩ := ih (x:=T x) (l.after 1) ht hit
    have g := nonpositive (x:=x) (l 0).2 e
    exact ⟨n+1,by rw [arrivals,no,a],by rw [score]; omega,d⟩

theorem factor {x : Nat} (v : x%27=26) :
    ∃ r u, x+1=27*2^r*u ∧ u%2=1 := by
  obtain ⟨r,u,f,odd⟩ := split_twos_odd (x:=(x+1)/27) (by omega)
  exact ⟨r,u,by rw [Nat.mul_assoc,← f]; omega,odd⟩

/-- The entire climb has no new arrivals and costs 585 per rise. -/
theorem climb {x r u : Nat} (e : x+1=27*2^r*u) :
    walk r x+1=27*3^r*u ∧ arrivals r x=0 ∧ score r x=585*(r:Int) := by
  induction r generalizing x u with
  | zero =>
    rw [Nat.pow_zero] at e
    exact ⟨e,rfl,by simp [score]⟩
  | succ r ih =>
    have v : x%27=26 := by rw [Nat.mul_assoc] at e; omega
    rw [Nat.pow_succ',Nat.mul_assoc 27,Nat.mul_assoc 2] at e
    have b : x%2=1 := by omega
    have tv : T x%27=26 := by rw [← residue_eq,v,b]; decide
    have nx : T x+1=27*2^r*(3*u) := by
      rw [T,ite_eq_right (by omega : x%2≠0),Nat.mul_left_comm _ 3,Nat.mul_assoc 27]
      omega
    obtain ⟨a,h,g⟩ := ih nx
    have d : cost 26 1=585 := by decide
    refine ⟨?_,?_,?_⟩
    · rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
      rw [Nat.mul_assoc] at a
      exact a
    · rw [arrivals,arriving,ite_eq_right (by omega : T x%27≠20),h]
    · rw [score,v,b,d,g]
      omega

/-!
## Regular cases and exceptional trees

A step leaving 26 goes to 13. From 13 either parity gives a
visit, and the two steps together cost at most 1170. We can
take this visit if a climb of $r$ rises followed by these steps
fits the next budget. Otherwise we have precisely one of the
required trees.
-/

/-- A budget $B$ at the start and a table $L$ of allowed
budgets after $j$ visits. The table can vary between rows. -/
def Within (B : Nat) (L : Nat → Nat) (x : Nat) : Prop :=
  ∃ t, 0<arrivals t x ∧ arrivals t x≤8 ∧ (B:Int)+score t x ≤ L (arrivals t x)

def RowChecks (B : Nat) (L : Nat → Nat) : Prop :=
  ∀ r, 1000*r≤B → L 1<B+585*r+1170 →
    check (fun j => L j) 127 (root r (width B r) (B+585*(r:Int)))

theorem after_fall {z : Nat} (a : z%27=26) (b : z%2=0) :
    arrivals 2 z=1 ∧ score 2 z≤1170 := by
  have c : T z%27=13 := by rw [← residue_eq,a,b]; decide
  rcases Nat.mod_two_eq_zero_or_one (T z) with d|d <;>
    simp only [arrivals,arriving,score,← residue_eq,a,b,d] <;> decide

theorem loop_row {x r u B : Nat} {L : Nat → Nat} (trees : RowChecks B L)
    (start : Bound x B) (e : x+1=27*2^r*u) (odd : u%2=1) :
    Within B L x := by
  obtain ⟨length,small⟩ := root_width e odd start
  obtain ⟨endpt,visits,gain⟩ := climb e
  let g : Int := B+585*(r:Int)
  have finish : ∃ t, 0<arrivals t (walk r x) ∧ arrivals t (walk r x)≤8 ∧
      g+score t (walk r x)≤L (arrivals t (walk r x)) := by
    by_cases easy : B+585*r+1170≤L 1
    · obtain ⟨a,b,_⟩ := forced endpt odd small g
      obtain ⟨v,h⟩ := after_fall a b
      refine ⟨2,by omega,by omega,?_⟩
      rw [v]
      unfold g
      omega
    have y := trees r length (by omega)
    obtain ⟨t,_,_,lo,hi,c⟩ := from_loop (limit:=fun j => L j)
      (g:=g) endpt odd small y
    exact ⟨t,lo,hi,c⟩
  obtain ⟨t,lo,hi,c⟩ := finish
  refine ⟨r+t,?_⟩
  rw [arrivals_add,visits,Nat.zero_add,score_add,gain,← Int.add_assoc]
  exact ⟨lo,hi,c⟩

theorem arriving_row {x B : Nat} {L : Nat → Nat} (room : B+1170≤L 1) (hit : arriving x=1)
    (unit : x%3≠0) : Within B L x := by
  have h : T x%27=20 := by unfold arriving at hit; split at hit <;> simp_all
  have a := table (x%27) (x%2) (by omega) (by omega) (by omega)
  rw [residue_eq,h] at a
  have g : cost (x%27) (x%2)≤1170 := a
  exact ⟨1,by rw [arrivals,hit,arrivals]; decide,by rw [arrivals,hit,arrivals]; decide,
    by rw [arrivals,hit,arrivals,Nat.add_zero,score,score]; omega⟩

/-- One successful window from an arbitrary position with a
known future visit. No return at the starting position is required. -/
theorem one_row {x B : Nat} {L : Nat → Nat} (trees : RowChecks B L)
    (room : B+1170≤L 1)
    (l : Large x) (future : ∃ t, 0<t ∧ InS (walk t x)) (start : Bound x B) :
    Within B L x := by
  obtain ⟨t,pos,hit⟩ := future
  obtain ⟨n,none,charge,e⟩ := first_event l pos hit
  have v : Within B L (walk n x) := by
    rcases e with a|⟨a,_⟩
    · exact arriving_row room a (l n).2
    obtain ⟨r,u,f,odd⟩ := factor a
    have b : Bound (walk n x) B := (start.after l n).weaken (by omega)
    exact loop_row trees b f odd
  obtain ⟨m,lo,hi,c⟩ := v
  refine ⟨n+m,?_⟩
  rw [arrivals_add,none,Nat.zero_add,score_add]
  exact ⟨lo,hi,by omega⟩

/-- Every later starting position has a future visit. -/
def Recurrent (x : Nat) := ∀ n, ∃ t, 0<t ∧ InS (walk t (walk n x))

theorem Recurrent.after {x : Nat} (r : Recurrent x) (t : Nat) :
    Recurrent (walk t x) := by
  intro n
  have e : walk n (walk t x)=walk (t+n) x := (orbit_add T _ _ _).symm
  rw [e]
  exact r _

end Collatz.Windows
