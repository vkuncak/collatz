import Collatz.WindowTest
import Collatz.VolumeHeight

/-!
# How much could we still see after the test succeeds?

Let $N=\lfloor3m/2\rfloor$. Suppose we knew a date $L$
by which every row of $[m,5m/3]$ loses. No later visit
from that interval can be winning. Thus the **entire**
future of all starts below $N$ uses only the following
list of heights (`Multiplier.short_table`).

* The initial $N$ values.
* From the interval, values at times $0\le s<L$ where
  the row still wins.

Some listed heights need never occur in the lower table.
The inclusion in this direction already controls the time
of the last new value, independently of how large it is.
-/

namespace Collatz.Multiplier

open FirstRows WordGrowth WordComparison

variable {x m n L k : Nat}

set_option exponentiation.threshold 512

def windowRows (m t : Nat) :=
  (List.range' m (5*m/3+1-m)).filter fun v => decide (¬rejected v t)

def windowHeights (m : Nat) : Nat → List Nat
  | 0 => []
  | L+1 => windowHeights m L ++ (windowRows m L).map (walk L)

theorem in_window_rows {v s : Nat} : v ∈ windowRows m s ↔ Window m v ∧ ¬Loss v s := by
  simp only [windowRows, List.mem_filter, List.mem_range', decide_eq_true_eq, rejected_iff_loss]
  unfold Window
  rw [and_congr_left_iff]
  intro _
  constructor
  · rintro ⟨i,a,e⟩;omega
  intro w
  exact ⟨v-m,by omega,by omega⟩

theorem in_window_heights {v s : Nat} (w : Window m v) (h : ¬Loss v s) (l : s<L) :
    walk s v ∈ windowHeights m L := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [windowHeights,List.mem_append]
    by_cases a : s=L
    · subst s
      exact Or.inr (List.mem_map.mpr ⟨v,in_window_rows.mpr ⟨w,h⟩,rfl⟩)
    exact Or.inl (ih (by omega))

theorem short_table (b : 2^500≤m) (h : WindowLoss m L) (n : Nat) :
    seen T (edge m) n ⊆ List.range (edge m) ++ windowHeights m (min (n+1) L) := by
  intro y a
  rw [List.mem_append,List.mem_range]
  by_cases g : y<edge m
  · exact Or.inl g
  obtain ⟨x,i,l,c,rfl⟩ := all_seen.mp a
  obtain ⟨v,s,w,d,e,p⟩ := window_visit b l (Nat.le_of_not_gt g)
  have u : s<L := Nat.lt_of_not_ge fun j => p (((window_loss_iff ..).mp h v w).later_date j)
  apply Or.inr
  change walk i x ∈ _
  rw [← e]
  exact in_window_heights w p (by omega)

theorem window_volume (b : 2^500≤m) (h : WindowLoss m L) (n : Nat) :
    volume T (edge m) n ≤ edge m + (windowHeights m L).length := by
  have u := (unique_seen ..).length_le_of_subset (short_table b h (n+L))
  rw [List.length_append,List.length_range, Nat.min_eq_right (by omega : L≤n+L+1)] at u
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (volume_growth T (edge m) n L)) u

/-!
# A clock for the last discovery

Let $D$ count the winning cells in the interval at times
below $L$, including the cells at time zero. This is
the length of `Multiplier.windowHeights`, with repeats.
There are at most $N+D$ different heights by any date.
The lower table already has $N$ at time zero. As long
as new heights still appear each column contributes at
least one, since [the counts decrease](results.html#r-new-states).
By time $D$ the lower table has seen everything it
will ever see (`Multiplier.last_window_date`). In
particular any first hit of the maximum is that early.
-/

theorem window_length (m L : Nat) :
    (windowHeights m L).length ≤ L*(5*m/3+1-m) := by
  induction L with
  | zero => simp [windowHeights]
  | succ L ih =>
    rw [windowHeights,List.length_append,List.length_map,Nat.succ_mul]
    apply Nat.add_le_add ih
    unfold windowRows
    simpa using List.length_filter_le (fun v => decide (¬rejected v L))
      (List.range' m (5*m/3+1-m))

theorem window_zero (b : 2^500≤m) (h : WindowLoss m L)
    (l : (windowHeights m L).length<n) : width T (edge m) n=0 := by
  have u := volume_growth T (edge m) 0 n
  rw [initial_volume,Nat.zero_add] at u
  have := window_volume b h n
  apply Classical.byContradiction
  intro f
  have := Nat.le_mul_of_pos_right n (show 0<width T (edge m) n by omega)
  omega

theorem last_window_date (b : 2^500≤m) (h : WindowLoss m L) (p : x<edge m) (n : Nat) :
    ∃ z i, z<edge m ∧ i≤(windowHeights m L).length ∧ walk i z=walk n x := by
  obtain ⟨i,z,_,f,e⟩ := first_of p T n
  refine ⟨z,i,f.1,Nat.le_of_not_gt (fun g => ?_),e⟩
  have u := List.length_eq_zero_iff.mp (window_zero b h g)
  have w := mem_rows.mpr f
  rw [u] at w
  contradiction

/-!
# A height bound using the next bit length

Let $m=2^k$. The whole interval has $k+1$ bits.
The largest height from the lower table by step $n$
cannot exceed
$$
        R(k+1,\min(n,L-1)).
$$
Here $R$ (`WordComparison.runningMax`) is the maximum
**through** the given date. The replacement may happen
sooner. A maximum in one column $M(k+1,n)$ would be
a different bound.
-/

theorem window_max (b : 500≤k) (h : WindowLoss (2^k) L)
    (p : x<edge (2^k)) (n : Nat) :
    walk n x≤runningMax (k+1) (min n (L-1)) := by
  have u := Nat.two_pow_pos k
  have g := (running_spec (Nat.succ_pos k) (min n (L-1))).2
  by_cases a : walk n x < edge (2^k)
  · have f : bits (k+1) (edge (2^k)) := by
      rw [bits,Nat.add_sub_cancel,Nat.pow_succ,edge];omega
    exact Nat.le_trans (Nat.le_of_lt a) (Nat.le_trans
      ((maximum (Nat.succ_pos k) 0).2 _ f) (g 0 (Nat.zero_le _)))
  obtain ⟨v,s,w,c,e,q⟩ := window_visit (Nat.pow_le_pow_right (by decide) b) p (Nat.le_of_not_gt a)
  have l : s<L := Nat.lt_of_not_ge fun d => q (((window_loss_iff ..).mp h v w).later_date d)
  have f : bits (k+1) v := by
    rw [bits,Nat.add_sub_cancel,Nat.pow_succ];unfold Window at w;omega
  rw [← e]
  exact Nat.le_trans ((maximum (Nat.succ_pos k) s).2 _ f) (g _ (by omega))

/-!
# When must a single row repeat?

The time $D$ above concerns first appearances in the
**whole table**. A row could still visit many values
already seen elsewhere. Nevertheless by time $N+D$
every single row must repeat (`Multiplier.window_repeat`).
This follows by counting distinct values and works for
any map with a suitable bound on the size of its table.
-/

theorem repeat_from_volume {f : Nat → Nat} {N t : Nat} (p : x<N)
    (cap : volume f N t≤t) : ∃ i j, i<j ∧ j≤t ∧ orbit f i x=orbit f j x := by
  apply Classical.byContradiction
  intro a
  let g := fun i => orbit f i x
  have nd : ((List.range (t+1)).map g).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj d e => ?_) List.nodup_range
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    rcases Nat.lt_or_gt_of_ne d with l|l
    · exact a ⟨i,j,l,by omega,e⟩
    exact a ⟨j,i,l,by omega,e.symm⟩
  have sub : (List.range (t+1)).map g ⊆ seen f N t := by
    intro y h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact all_seen.mpr ⟨x,i,p,Nat.le_of_lt_succ (List.mem_range.mp hi),rfl⟩
  have u := Nat.le_trans (nd.length_le_of_subset sub) cap
  rw [List.length_map,List.length_range] at u
  omega

theorem window_repeat (b : 2^500≤m) (h : WindowLoss m L) (p : x<edge m) :
    ∃ i j, i<j ∧ j≤edge m+(windowHeights m L).length ∧ walk i x=walk j x :=
  repeat_from_volume p (window_volume b h _)

end Collatz.Multiplier
