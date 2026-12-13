import Collatz.Record

/-!
# The exact period of the record map

Consider a nontrivial cycle of $T$ with **least period** $p$
(`Record.LeastPeriod`) and $q$ odd inputs per lap. Its balance gain $2q-p$ is
positive. Each nonterminal record increases the balance by one. The record
clock (`Record.clock`) adds the original step counts for successive records.

There is a choice of starting point on the cycle at which $2q-p$ records take
exactly $p$ shortcut steps. The record cycle has least period $2q-p$
(`Record.project_least_period`). The word “least” requires a proof that
projection cannot identify a shorter lap.
-/

namespace Collatz.Record

/-- Shortcut steps consumed by `j` applications of the record map. -/
def clock (x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => gap x + clock (landing x) j

theorem clock_add (x i j : Nat) :
    clock x (i+j) = clock x i + clock (orbit landing i x) j := by
  induction i generalizing x with
  | zero => simp [clock,orbit]
  | succ i ih => rw [Nat.succ_add,clock,clock,orbit,ih,Nat.add_assoc]

theorem clock_walk (x j : Nat) :
    walk (clock x j) x = orbit landing j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [clock,walk,orbit_add]
    exact ih _

/-- On an orbit avoiding 1, the j-th record time is exactly the first
time the excess equals j. All earlier values are strictly below j. -/
theorem clock_spec {x : Nat} (hx : x%9 = 8) (hn : ¬ Reaches T x 1) (j : Nat) :
    j ≤ clock x j ∧ excess (clock x j) x = (j : Int) ∧
    (∀ i, i < clock x j → excess i x < (j : Int)) ∧ orbit landing j x % 9 = 8 := by
  induction j generalizing x with
  | zero => exact ⟨Nat.le_refl _,rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim,hx⟩
  | succ j ih =>
    have ne : landing x ≠ 1 := fun e => hn ⟨gap x,e⟩
    have next : ¬ Reaches T (landing x) 1 := fun h => hn (Reaches.trans ⟨gap x,rfl⟩ h)
    obtain ⟨pos,res,one,_⟩ := spec hx
    obtain ⟨le,e,lt,r⟩ := ih (res.resolve_left ne) next
    have add (i : Nat) : excess (gap x+i) x = 1 + excess i (landing x) := by
      rw [excess_add,one ne]
      rfl
    rw [clock,add,e]
    refine ⟨by omega,by omega,?_,r⟩
    intro i hi
    by_cases early : i < gap x
    · have := (initial hx early).2
      omega
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
      have := lt u (by omega)
      rw [add]
      omega

theorem clock_eq {x t j : Nat} (hx : x%9 = 8) (hn : ¬ Reaches T x 1)
    (e : excess t x = (j : Int)) (first : ∀ i, i < t → excess i x < (j : Int)) :
    clock x j = t := by
  obtain ⟨_,h,lt,_⟩ := clock_spec hx hn j
  rcases Nat.lt_trichotomy (clock x j) t with a | a | a
  · have := first _ a
    omega
  · exact a
  · have := lt _ a
    omega

/-- Past one lap of record indices, a shift by the lap's excess is
exactly a shift by one lap of shortcut time. -/
theorem clock_shift {x p k : Nat} (hx : x%9 = 8) (hn : ¬ Reaches T x 1)
    (hp : 0 < p) (lap : walk p x = x) (bound : p ≤ k) :
    0 < excess p x ∧ clock x (k + (excess p x).toNat) = p + clock x k := by
  obtain ⟨le,e,first,_⟩ := clock_spec hx hn k
  have shift (i : Nat) : excess (p+i) x = excess p x + excess i x := by
    rw [excess_add,lap]
  have pos : 0 < excess p x := by
    have a := first (clock x k - p) (by omega)
    have b := shift (clock x k - p)
    rw [Nat.add_sub_of_le (by omega)] at b
    omega
  refine ⟨pos,clock_eq hx hn ?_ ?_⟩
  · rw [shift]
    omega
  · intro i hi
    by_cases early : i < p
    · have := first i (by omega)
      omega
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
      have := first u (by omega)
      rw [shift]
      omega

/-- One period, starting after any initial transient of record choices. -/
theorem project_period {x p : Nat} (hx : x%9 = 8) (hn : ¬ Reaches T x 1)
    (hp : 0 < p) (lap : walk p x = x) :
    0 < excess p x ∧ orbit landing (excess p x).toNat (orbit landing p x) = orbit landing p x := by
  obtain ⟨pos,h⟩ := clock_shift hx hn hp lap (Nat.le_refl _)
  refine ⟨pos,?_⟩
  rw [← orbit_add,← clock_walk,h,walk,orbit_add,show orbit T p x = x from lap]
  exact clock_walk x p

/-- At a periodic record point there is no transient. The records of
one lap consume exactly that lap, even for a nonminimal period. -/
theorem clock_period {x p : Nat} (hx : x%9 = 8) (hn : ¬ Reaches T x 1)
    (recurs : Periodic landing x) (hp : 0 < p) (lap : walk p x = x) :
    0 < excess p x ∧ clock x (excess p x).toNat = p := by
  obtain ⟨j,back⟩ := recurs.back p
  rw [← orbit_add] at back
  obtain ⟨pos,h⟩ := clock_shift hx hn hp lap (Nat.le_add_right p j)
  rw [clock_add,back] at h
  exact ⟨pos,by omega⟩

theorem excess_rotate {x p : Nat} (lap : walk p x = x) (i : Nat) :
    excess p (walk i x) = excess p x := by
  have e := excess_add i p x
  rw [Nat.add_comm,excess_add,lap] at e
  omega

/-- A positive period no larger than any other positive period. -/
def LeastPeriod (f : Nat → Nat) (x p : Nat) : Prop :=
  0 < p ∧ orbit f p x = x ∧ ∀ t, 0 < t → orbit f t x = x → p ≤ t

theorem LeastPeriod.forward {f : Nat → Nat} {x p : Nat} (h : LeastPeriod f x p) (i : Nat) :
    LeastPeriod f (orbit f i x) p := by
  obtain ⟨j,back⟩ := Periodic.back (show Periodic f x from ⟨p,h.1,h.2.1⟩) i
  refine ⟨h.1,by rw [orbit_comm,h.2.1],?_⟩
  intro t ht e
  apply h.2.2 t ht
  rw [← back,orbit_comm,e]

theorem step_period_iff (n j : Nat) :
    orbit step j n = n ↔ orbit landing j (Nine.point n) = Nine.point n := by
  rw [← point_orbit]
  exact ⟨fun e => congrArg Nine.point e,
    fun e => by rw [← Nine.index_point (orbit step j n),e,Nine.index_point]⟩

/-- Lift a positive record cycle to a nontrivial cycle of the shortcut map. -/
theorem step_cycle {n : Nat} (hn : 0 < n) (h : Periodic step n) :
    NontrivialCycle (Nine.point n) := by
  have v := Nine.point_eq hn
  obtain ⟨j,hj,e⟩ := h
  refine ⟨Nine.point_pos _,⟨clock (Nine.point n) j,?_,?_⟩,by omega,by omega⟩
  · cases j with
    | zero => omega
    | succ j =>
      have := gap_pos (x := Nine.point n) (by omega)
      rw [clock]
      omega
  · exact (clock_walk _ _).trans ((step_period_iff _ _).mp e)

/-- A nontrivial shortcut cycle contains a positive periodic record
index. An arbitrary visit to the section may still be transient for
the record map, so we use the point after one lap of record indices. -/
theorem cycle_projects {x : Nat} (h : NontrivialCycle x) :
    ∃ n, 0 < n ∧ Reaches T x (Nine.point n) ∧ Periodic step n := by
  obtain ⟨i,_,enter,_⟩ := Nine.landing_spec h.1
  have q := h.forward i
  have hx : walk i x%9 = 8 := enter.2.1.resolve_left q.2.2.1
  obtain ⟨p,hp,lap⟩ := q.2.1
  obtain ⟨pos,e⟩ := project_period hx q.avoids_one hp lap
  have r := (clock_spec hx q.avoids_one p).2.2.2
  have eq := Nine.point_index (.inr r)
  refine ⟨Nine.index (orbit landing p (walk i x)),?_,?_,?_⟩
  · unfold Nine.index
    omega
  · rw [eq]
    exact Reaches.trans ⟨i,rfl⟩ ⟨_,clock_walk _ _⟩
  · refine ⟨(excess p (walk i x)).toNat,by omega,(step_period_iff _ _).mpr ?_⟩
    rw [eq]
    exact e

theorem positive_cycle_iff :
    (∃ n, 0 < n ∧ Periodic step n) ↔ ∃ x, NontrivialCycle x := by
  constructor
  · rintro ⟨n,hn,p⟩
    exact ⟨_,step_cycle hn p⟩
  · rintro ⟨x,h⟩
    obtain ⟨n,hn,_,p⟩ := cycle_projects h
    exact ⟨n,hn,p⟩

/-- At any positive periodic record index the least record period
is the excess of one least shortcut period. One least record lap
traverses exactly one least shortcut lap. -/
theorem step_least_period {n p : Nat} (hn : 0 < n) (h : Periodic step n)
    (least : LeastPeriod T (Nine.point n) p) :
    0 < excess p (Nine.point n) ∧
    clock (Nine.point n) (excess p (Nine.point n)).toNat = p ∧
    LeastPeriod step n (excess p (Nine.point n)).toNat := by
  have phys := step_cycle hn h
  have hx : Nine.point n%9 = 8 := by have := Nine.point_eq hn; omega
  have recurs : Periodic landing (Nine.point n) := by
    obtain ⟨j,hj,e⟩ := h
    exact ⟨j,hj,(step_period_iff _ _).mp e⟩
  obtain ⟨pos,eq⟩ := clock_period hx phys.avoids_one recurs least.1 least.2.1
  refine ⟨pos,eq,by omega,(step_period_iff _ _).mpr ?_,?_⟩
  · rw [← clock_walk,eq]
    exact least.2.1
  · intro j hj e
    obtain ⟨le,endpt,first,_⟩ := clock_spec hx phys.avoids_one j
    have bound := least.2.2 _ (Nat.lt_of_lt_of_le hj le)
      ((clock_walk _ _).trans ((step_period_iff _ _).mp e))
    rcases Nat.eq_or_lt_of_le bound with h' | h'
    · rw [← h'] at endpt
      omega
    · have := first _ h'
      omega

/-- The starting point on the physical cycle can be arbitrary. The
excess `2 * oddCount p x - p` gives the least record period. -/
theorem project_least_period {x p : Nat} (h : NontrivialCycle x) (least : LeastPeriod T x p) :
    0 < excess p x ∧ ∃ n, 0 < n ∧ Reaches T x (Nine.point n) ∧
      clock (Nine.point n) (excess p x).toNat = p ∧ LeastPeriod step n (excess p x).toNat := by
  obtain ⟨n,hn,⟨i,e⟩,recurs⟩ := cycle_projects h
  have r := least.forward i
  have b := excess_rotate least.2.1 i
  change excess p (orbit T i x) = _ at b
  rw [e] at r b
  have result := step_least_period hn recurs r
  rw [b] at result
  exact ⟨result.1,n,hn,⟨i,e⟩,result.2⟩

/-- Starting later on the same physical orbit eventually hits a record of
the earlier start. Any strict record beyond that later start is a strict
record also relative to the later start. -/
theorem catch_up {x y : Nat} (hx : x%9 = 8) (hy : y%9 = 8) (hn : ¬ Reaches T x 1)
    (path : Reaches T x y) : ∃ j, Reaches landing y (orbit landing j x) := by
  obtain ⟨i,e⟩ := path
  change walk i x = y at e
  have ny : ¬ Reaches T y 1 := fun h => hn (Reaches.trans ⟨i,e⟩ h)
  obtain ⟨le,height,first,_⟩ := clock_spec hx hn (i+1)
  have below := first i le
  let u := clock x (i+1) - i
  let j := ((i : Int)+1-excess i x).toNat
  have eq : i + u = clock x (i+1) := by unfold u; omega
  have shift (a : Nat) : excess (i+a) x = excess i x + excess a y := by
    rw [excess_add,e]
  have recTime : clock y j = u := by
    apply clock_eq hy ny
    · have h := shift u
      rw [eq] at h
      unfold j
      omega
    · intro a lt
      have h := first (i+a) (by omega)
      rw [shift] at h
      unfold j
      omega
  refine ⟨i+1,j,?_⟩
  rw [← clock_walk,recTime,← clock_walk,← eq,← e]
  exact (orbit_add T i u x).symm

/-- A positive periodic record point is reached from every other section
point on its shortcut cycle. This rules out two disjoint record cycles on
the same physical cycle. The other point need not yet be periodic. -/
theorem cycle_unique {n m : Nat} (hn : 0 < n) (hm : 0 < m) (h : Periodic step n)
    (path : Reaches T (Nine.point n) (Nine.point m)) : Reaches step m n := by
  have a := Nine.point_eq hn
  have b := Nine.point_eq hm
  obtain ⟨j,hit⟩ := catch_up (by omega) (by omega) (step_cycle hn h).avoids_one path
  have recurs : Periodic landing (Nine.point n) := by
    obtain ⟨i,hi,e⟩ := h
    exact ⟨i,hi,(step_period_iff _ _).mp e⟩
  obtain ⟨t,e⟩ := hit.trans (recurs.back j)
  rw [← point_orbit] at e
  exact ⟨t,by rw [← Nine.index_point (orbit step t m),e,Nine.index_point]⟩

theorem same_cycle_iff {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (pn : Periodic step n) (pm : Periodic step m) :
    Reaches step n m ↔ Reaches T (Nine.point n) (Nine.point m) := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨clock (Nine.point n) i, (clock_walk _ _).trans
      ((point_orbit n i).symm.trans (congrArg Nine.point e))⟩
  · rintro ⟨i,e⟩
    have back := (step_cycle hn pn).2.1.back i
    rw [e] at back
    exact cycle_unique hm hn pm back

end Collatz.Record
