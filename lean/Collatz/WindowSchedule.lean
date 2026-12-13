import Collatz.WindowBound
import Collatz.Adjacent

/-!
# From individual trees to a window of visits

A window starts at any position with a known bound (`Bound`).
It must finish after at least one and at most eight new visits to
$20\bmod27$. Its end can lie **between** two visits. We want to
be able to start the next window right there.

Here is a concrete list of budgets indexed by the total number
of visits, including a possible initial offset. In the first
twelve rows, long climbs need an extra check. The later values
follow the elementary growth rule
$$
 B_{i+1}=\lceil 317 B_i/200\rceil+1170.
$$
A tree is needed only if $1000r\le B_i$ and the simple charge
$585r+1170$ for a climb of length $r$ and one visit would exceed
the allowed increment. The predicate `Trees` records exactly
the tests required by this argument.

**Computational input [NoLean]** The two external programs checked
all the trees. Lean proves what follows from successful checks.
Only short examples of the checks themselves are evaluated here.
-/

namespace Collatz.Windows

open VisitPieces

def budget : Nat → Nat
  | 0 => 72250
  | 1 => 76250
  | 2 => 81000
  | 3 => 87435
  | 4 => 97635
  | 5 => 113802
  | 6 => 139427
  | 7 => 180042
  | 8 => 244417
  | 9 => 346451
  | 10 => 508175
  | 11 => 764508
  | 12 => 1170796
  | 13 => 1856882
  | 14 => 2944328
  | 15 => 4667930
  | 16 => 7399840
  | 17 => 11729917
  | 18 => 18593089
  | 19 => 29471217
  | 20 => 46713049
  | _ => 0

theorem increment {i : Nat} (small : i<12) :
    budget i+1170≤budget (i+1) := by
  have c : ∀ j : Fin 12, budget j+1170≤budget (j.val+1) := by decide +kernel
  exact c ⟨i,small⟩

theorem later {i : Nat} (lo : 12≤i) (hi : i<20) :
    budget (i+1)=(317*budget i+199)/200+1170 := by
  have c : ∀ j : Fin 20, 12≤j.val →
      budget (j.val+1)=(317*budget j+199)/200+1170 := by decide +kernel
  exact c ⟨i,hi⟩ lo

def needed (i r : Nat) : Prop :=
  i<12 ∧ 1000*r≤budget i ∧ budget (i+1)<budget i+585*r+1170

def test (i r : Nat) : Bool :=
  check (fun j => budget (i+j)) 127
    (root r (width (budget i) r) (budget i+585*(r:Int)))

def Trees : Prop := ∀ i r : Nat, needed i r → test i r

/-- The four longest rises in each row. This includes both branch
choices and starting values far wider than the register. -/
theorem examples : ∀ i : Fin 12, ∀ k : Fin 4,
    test i (budget i/1000-k.val) := by decide +kernel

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

def Window (i x : Nat) : Prop :=
  ∃ t, 0<arrivals t x ∧ arrivals t x≤8 ∧
    (budget i:Int)+score t x ≤ budget (i+arrivals t x)

theorem after_fall {z : Nat} (a : z%27=26) (b : z%2=0) :
    arrivals 2 z=1 ∧ score 2 z≤1170 := by
  have c : T z%27=13 := by rw [← residue_eq,a,b]; decide
  rcases Nat.mod_two_eq_zero_or_one (T z) with d|d <;>
    simp only [arrivals,arriving,score,← residue_eq,a,b,d] <;> decide

theorem loop_window {x r u i : Nat} (trees : Trees) (early : i<12)
    (start : Bound x (budget i)) (e : x+1=27*2^r*u) (odd : u%2=1) :
    Window i x := by
  obtain ⟨length,small⟩ := root_width e odd start
  obtain ⟨endpt,visits,gain⟩ := climb e
  let g : Int := budget i+585*(r:Int)
  have finish : ∃ t, 0<arrivals t (walk r x) ∧ arrivals t (walk r x)≤8 ∧
      g+score t (walk r x)≤budget (i+arrivals t (walk r x)) := by
    by_cases easy : budget i+585*r+1170≤budget (i+1)
    · obtain ⟨a,b,_⟩ := forced endpt odd small g
      obtain ⟨v,h⟩ := after_fall a b
      refine ⟨2,by omega,by omega,?_⟩
      rw [v]
      unfold g
      omega
    have y := trees i r ⟨early,length,by omega⟩
    obtain ⟨t,_,_,lo,hi,c⟩ := from_loop (limit:=fun j => budget (i+j))
      (g:=g) endpt odd small y
    exact ⟨t,lo,hi,c⟩
  obtain ⟨t,lo,hi,c⟩ := finish
  refine ⟨r+t,?_⟩
  rw [arrivals_add,visits,Nat.zero_add,score_add,gain,← Int.add_assoc]
  exact ⟨lo,hi,c⟩

theorem arriving_window {x i : Nat} (early : i<12) (hit : arriving x=1)
    (unit : x%3≠0) : Window i x := by
  have h : T x%27=20 := by unfold arriving at hit; split at hit <;> simp_all
  have a := table (x%27) (x%2) (by omega) (by omega) (by omega)
  rw [residue_eq,h] at a
  have g : cost (x%27) (x%2)≤1170 := a
  have d := increment early
  exact ⟨1,by rw [arrivals,hit,arrivals]; decide,by rw [arrivals,hit,arrivals]; decide,
    by rw [arrivals,hit,arrivals,Nat.add_zero,score,score]; omega⟩

/-- One successful window from an arbitrary position with a
known future visit. No return at the starting position is required. -/
theorem one_window {x i : Nat} (trees : Trees) (early : i<12)
    (l : Large x) (future : ∃ t, 0<t ∧ InS (walk t x)) (start : Bound x (budget i)) :
    Window i x := by
  obtain ⟨t,pos,hit⟩ := future
  obtain ⟨n,none,charge,e⟩ := first_event l pos hit
  have v : Window i (walk n x) := by
    rcases e with a|⟨a,_⟩
    · exact arriving_window early a (l n).2
    obtain ⟨r,u,f,odd⟩ := factor a
    have b : Bound (walk n x) (budget i) := (start.after l n).weaken (by omega)
    exact loop_window trees early b f odd
  obtain ⟨m,lo,hi,c⟩ := v
  refine ⟨n+m,?_⟩
  rw [arrivals_add,none,Nat.zero_add,score_add]
  exact ⟨lo,hi,by omega⟩

/-!
## Restart until the twelfth row

Every step of this induction consumes between one and eight
visits. Starting from row $\ell<12$, stop the first time the
row number $I$ reaches 12. It can overshoot by at most seven.
The total number of visits consumed is exactly $I-\ell$.
The table then gives
$$
 B_I/1000+2 < (47/10)(317/200)^I.
$$
This is why checking the first twelve rows can improve a bound
for a much longer path.
-/

/-- Every later starting position has a future visit. -/
def Recurrent (x : Nat) := ∀ n, ∃ t, 0<t ∧ InS (walk t (walk n x))

theorem Recurrent.after {x : Nat} (r : Recurrent x) (t : Nat) :
    Recurrent (walk t x) := by
  intro n
  have e : walk n (walk t x)=walk (t+n) x := (orbit_add T _ _ _).symm
  rw [e]
  exact r _

theorem restart_aux {i x fuel : Nat} (trees : Trees) (early : i≤19)
    (room : 12≤i+fuel) (l : Large x) (again : Recurrent x)
    (start : Bound x (budget i)) :
    ∃ t, 12≤i+arrivals t x ∧ i+arrivals t x≤19 ∧
      Bound (walk t x) (budget (i+arrivals t x)) := by
  induction fuel generalizing i x with
  | zero => exact ⟨0,by rw [arrivals]; omega,by rw [arrivals]; omega,start⟩
  | succ k ih =>
    by_cases stop : 12≤i
    · exact ⟨0,stop,early,start⟩
    obtain ⟨u,lo,hi,v⟩ := one_window trees (by omega) l (again 0) start
    have b := (start.after l u).weaken v
    obtain ⟨t,a,d,h⟩ := ih (i:=i+arrivals u x) (by omega) (by omega)
      (l.after u) (again.after u) b
    have e : walk (u+t) x=walk t (walk u x) := orbit_add T _ _ _
    refine ⟨u+t,?_⟩
    rw [arrivals_add,← Nat.add_assoc,e]
    exact ⟨a,d,h⟩

theorem entry_budget {i : Nat} (lo : 12≤i) (hi : i≤19) :
    (budget i+2000)*200^i<4700*317^i := by
  have tab : ∀ j : Fin 20, 12≤j.val →
      (budget j+2000)*200^j.val<4700*317^j.val := by decide +kernel
  exact tab ⟨i,by omega⟩ lo

theorem restart {i x : Nat} (trees : Trees) (early : i<12)
    (l : Large x) (again : Recurrent x) (start : Bound x (budget i)) :
    ∃ t I, 12≤I ∧ I≤19 ∧ i+arrivals t x=I ∧
      Bound (walk t x) (budget I) ∧ (budget I+2000)*200^I<4700*317^I := by
  obtain ⟨t,a,b,d⟩ := restart_aux (fuel:=12-i) trees (by omega) (by omega) l again start
  exact ⟨t,_,a,b,rfl,d,entry_budget a b⟩

/-- A visit to the section is a unit modulo three, and units
are preserved by the shortcut. -/
theorem units_after {x : Nat} (unit : x%3≠0) (t : Nat) : walk t x%3≠0 := by
  induction t generalizing x with
  | zero => exact unit
  | succ t ih =>
    exact ih (x:=T x) (by unfold T; split <;> omega)

theorem on_cycle {x p : Nat} (pos : 0<p) (loop : walk p x=x)
    (high : ∀ n, 2048≤walk n x) : Large x ∧ Recurrent x := by
  have per : Periodic T x := ⟨p,pos,loop⟩
  have big : 2048≤x := high 0
  obtain ⟨t,_,hit⟩ := cycle_hits_20 (show NontrivialCycle x from
    ⟨by omega,per,by omega,by omega⟩)
  obtain ⟨m,back⟩ := per.back t
  have a := units_after (x:=walk t x) (by omega) m
  change walk m (walk t x)=x at back
  rw [back] at a
  refine ⟨fun n => ⟨high n,units_after a n⟩,?_⟩
  intro n
  obtain ⟨k,r⟩ := per.back n
  refine ⟨k+(p+t),by omega,?_⟩
  change orbit T (k+(p+t)) (orbit T n x)%27=20
  rw [orbit_add,r,orbit_add,show orbit T p x=x from loop]
  exact hit

/-- The only recurrence and size facts used by the restart rule
follow just from the closed path and the lower bound along it. -/
theorem cycle_restart {i x p : Nat} (trees : Trees) (early : i<12)
    (pos : 0<p) (loop : walk p x=x)
    (high : ∀ n, 2048≤walk n x) (start : Bound x (budget i)) :
    ∃ t I, 12≤I ∧ I≤19 ∧ i+arrivals t x=I ∧
      Bound (walk t x) (budget I) ∧ (budget I+2000)*200^I<4700*317^I := by
  obtain ⟨l,a⟩ := on_cycle pos loop high
  exact restart trees early l a start

/-!
## Exact scope of the computation

There are 858 required pairs of a row and a climb length.
Each pair represents an entire tree. The following equivalence
reduces the universal input `Trees` to those particular checks.
The count 858 refers to roots, not to the much larger number of
nodes inside the trees.
-/

def firstRun (i : Nat) := (budget (i+1)-budget i-1170)/585+1
def treeCount (i : Nat) := budget i/1000+1-firstRun i

theorem needed_iff (i r : Nat) : needed i r ↔
    i<12 ∧ ∃ k, k<treeCount i ∧ r=firstRun i+k := by
  unfold needed treeCount firstRun
  constructor
  · rintro ⟨a,b,c⟩
    have d := increment a
    refine ⟨a,r-firstRun i,?_⟩
    unfold firstRun
    omega
  · rintro ⟨a,k,b,c⟩
    exact ⟨a,by omega,by omega⟩

theorem root_count : ((List.range 12).map treeCount).sum=858 := by decide +kernel

theorem widths {i r : Nat} (h : needed i r) : width (budget i) r≤72 := by
  have a : ∀ j : Fin 12, budget j≤1000*firstRun j+72000 := by decide +kernel
  obtain ⟨small,k,_,e⟩ := (needed_iff i r).mp h
  have v : budget i≤1000*firstRun i+72000 := a ⟨i,small⟩
  unfold width
  omega

theorem trees_iff : Trees ↔ ∀ i : Fin 12, ∀ k : Fin (treeCount i),
    test i (firstRun i+k.val) := by
  constructor
  · intro a i k
    exact a _ _ ((needed_iff _ _).mpr ⟨i.isLt,k,k.isLt,rfl⟩)
  · intro a i r h
    obtain ⟨small,k,le,rfl⟩ := (needed_iff i r).mp h
    exact a ⟨i,small⟩ ⟨k,le⟩

def shift : Nat → Nat
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | _ => 15

theorem start_level {i x : Nat} (early : i<4) (small : x<19*2^(71+shift i)) :
    Bound x (budget i) := by
  have tab : ∀ j : Fin 4, 72250+1000*shift j≤budget j := by decide +kernel
  exact cut_bound small (tab ⟨i,early⟩)

/-- Omit just the last four tests in each row. These are the
48 roots already proved by `examples`. -/
def Remaining : Prop :=
  ∀ i : Fin 12, ∀ k : Fin (treeCount i-4), test i (firstRun i+k.val)

theorem remaining_count :
    ((List.range 12).map (fun i => treeCount i-4)).sum=810 := by decide +kernel

theorem complete (remaining : Remaining) : Trees := by
  apply trees_iff.mpr
  intro i k
  by_cases short : k.val<treeCount i-4
  · exact remaining i ⟨k.val,short⟩
  have le := k.isLt
  unfold treeCount at le short
  let d := budget i/1000-(firstRun i+k.val)
  have size : d<4 := by unfold d; omega
  have e : firstRun i+k.val=budget i/1000-d := by unfold d; omega
  rw [e]
  exact examples i ⟨d,size⟩

/-- End-to-end restart from a small cut using the reduced list
of computations. -/
theorem small_restart {i x p : Nat} (remaining : Remaining) (early : i<4)
    (pos : 0<p) (loop : walk p x=x)
    (high : ∀ n, 2048≤walk n x) (small : x<19*2^(71+shift i)) :
    ∃ t I, 12≤I ∧ I≤19 ∧ i+arrivals t x=I ∧
      Bound (walk t x) (budget I) ∧ (budget I+2000)*200^I<4700*317^I :=
  cycle_restart (complete remaining) (by omega) pos loop high (start_level early small)

end Collatz.Windows
