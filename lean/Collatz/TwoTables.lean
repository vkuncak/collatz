import Collatz.MissGrowth

/-!
# The full answer for two small tables

The general theorem describes eventual slopes. It
says nothing about the number of heights missed
before the slope settles. For two small tables we
can compute the count at **every** deadline $t$.
$$
\begin{aligned}
 U_{28}(t)&=\min(54,t-4),\\
 U_{32}(t)&=\min(3,t-8,58-t).
\end{aligned}
$$
All subtractions on the right stop at zero.
Here $U_N(t)$ means `Multiplier.missedCount` at
cutoff $N$ and deadline $t$.

Why do the visits from 27 and 31 give the entire
answer? The rows below 27 stay within a [small
closed set](results.html#r-lost-peak) of 35 heights
(`Multiplier.trap27`). All its heights are predicted
by step four. The extra rows 28, 29 and 30 enter
this set in at most one step. The only long path
to check is therefore the one shared by 27 and 31.
-/

namespace Collatz.Multiplier

open FirstRows

variable {i x y N t s : Nat}

theorem trap_ready : ∀ v ∈ trap27, Predicted 28 4 v := by decide +kernel

theorem four_small (h : x<27) (b : i≤t) : Predicted 28 t (walk i x) := by
  by_cases g : t<4
  · apply predicted_later _ b
    have l : oddCount i x≤i := by have := WordGrowth.split_count i x;omega
    exact predicted_of_cost (by omega)
  have e : x ∈ trap27 := List.mem_append_left _ (List.mem_range.mpr h)
  exact predicted_later (trap_ready _ (closed_forever trap27_closed e i)) (by omega)

theorem path_open (b : x<N) (l : i≤t) (u : i≤s) (g : ¬Over N s x) :
    Predicted N t (walk i x) :=
  prediction_path.mpr ⟨x,i,b,l,rfl,fun h => g (h.later u)⟩

theorem past27 (b : 59≤i) (l : i≤t) : Predicted 28 t (walk i 27) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
  apply predicted_later (trap_ready _ _) (by omega)
  rw [show walk (59+k) 27=walk k (walk 59 27) from orbit_add ..]
  exact closed_forever trap27_closed (by decide +kernel) k

theorem missed28 (t y : Nat) :
    Miss t y 28 ↔ ∃ i, 5≤i ∧ i≤58 ∧ i≤t ∧ walk i 27=y := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨v,i,b,l,rfl⟩ := all_seen.mp s
    by_cases u : v<27
    · exact (h (four_small u l)).elim
    have e : v=27 := by omega
    subst v
    by_cases p : i≤4
    · exact (h (path_open (by decide) l p (by unfold Over;decide +kernel))).elim
    by_cases q : 59≤i
    · exact (h (past27 q l)).elim
    exact ⟨i,by omega,by omega,l,rfl⟩
  rintro ⟨i,b,u,l,rfl⟩
  exact ⟨all_seen.mpr ⟨27,i,by decide,l,rfl⟩,(permanent_misses b u).2 t⟩

theorem enlarge28 (g : Predicted 28 t y) : Predicted 32 t y :=
  predicted_start.mpr (Nat.lt_trans (predicted_start.mp g) (by decide))

theorem small32 (h : x<31) (b : i≤t) : Predicted 32 t (walk i x) := by
  by_cases u : x<27
  · exact enlarge28 (four_small u b)
  by_cases a : x=27
  · subst x
    by_cases l : 59≤i
    · exact enlarge28 (past27 l b)
    exact path_open (by decide) b (show i≤58 by omega) (by unfold Over;decide +kernel)
  cases i with
  | zero => exact path_open (by omega) b (Nat.le_refl _) (by simp [Over,oddCount,walk,orbit];omega)
  | succ i =>
    have g : T x ∈ trap27 := by
      have : x=28 ∨ x=29 ∨ x=30 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    by_cases w : t<4
    · exact full_prediction (k:=5) (by omega) (all_seen.mpr ⟨x,i+1,by omega,b,rfl⟩)
    exact enlarge28 (predicted_later (trap_ready _ (closed_forever trap27_closed g i)) (by omega))

theorem missed32 (t y : Nat) :
    Miss t y 32 ↔ ∃ i, 9≤i ∧ i≤55 ∧ i≤t ∧ t<i+3 ∧ walk i 31=y := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨v,i,b,l,rfl⟩ := all_seen.mp s
    by_cases u : v<31
    · exact (h (small32 u l)).elim
    have e : v=31 := by omega
    subst v
    by_cases p : i≤8
    · exact (h (path_open (by decide) l p (by unfold Over;decide +kernel))).elim
    by_cases q : 56≤i
    · have g : walk i 31 ∈ trap27 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le q
        rw [show walk (56+k) 31=walk k (walk 56 31) from orbit_add ..]
        exact closed_forever trap27_closed (by decide +kernel) k
      exact (h (enlarge28 (predicted_later (trap_ready _ g) (by omega)))).elim
    have c := three_later (i:=i) (by omega) (by omega)
    exact ⟨i,by omega,by omega,l,Nat.lt_of_not_ge (fun r => h (predicted_later c.1 r)),rfl⟩
  rintro ⟨i,b,u,l,w,rfl⟩
  exact ⟨all_seen.mpr ⟨31,i,by decide,l,rfl⟩,(due_first.mp (three_later b u)).2 t w⟩

/-!
# Counting the outstanding heights

In the first table count $5\le i\le\min(58,t)$
on row 27. In the second count
$\max(9,t-2)\le i\le\min(55,t)$ on row 31.
Distinct dates in each interval give distinct
heights, since these are all first arrivals. The
following lemma (`Multiplier.interval_misses`)
turns an interval of first dates on a single row
into an exact count, without searching an inverse
tree for each height.
-/

theorem interval_misses {a b : Nat}
    (first : ∀ i, a≤i → i<b → First T N i x)
    (which : ∀ y, Miss t y N ↔ ∃ i, a≤i ∧ i<b ∧ walk i x=y) :
    missedCount N t=b-a := by
  let zs := List.range' a (b-a)
  let hs := zs.map (fun i => walk i x)
  have r (i : Nat) : i ∈ zs ↔ a≤i ∧ i<b := by unfold zs;rw [List.mem_range'_1];omega
  have eq (y : Nat) : y ∈ unseenByTest N t t ↔ y ∈ hs := by
    simp only [mem_unseen,which,hs,List.mem_map,r,and_assoc]
  have nd : hs.Nodup := by
    apply List.pairwise_map.mpr
    have u : zs.Nodup := List.nodup_range' 1
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj ne e => ?_) u
    have p := (r i).mp hi
    have q := (r j).mp hj
    exact ne ((first i p.1 p.2).unique (first j q.1 q.2) e).1
  have w : (unseenByTest N t t).length=hs.length :=
    Nat.le_antisymm ((unseen_nodup ..).length_le_of_subset (fun {y} h => (eq y).mp h))
      (nd.length_le_of_subset (fun {y} h => (eq y).mpr h))
  simpa [missedCount,missingUpTo,hs,zs] using w

theorem count28 (t : Nat) : missedCount 28 t=min 54 (t-4) := by
  rw [show min 54 (t-4)=min 59 (t+1)-5 by omega]
  apply interval_misses (x:=27)
  · exact fun i a b => (permanent_misses a (by omega)).1
  intro y
  rw [missed28]
  constructor
  · exact fun ⟨i,a,b,l,e⟩ => ⟨i,a,by omega,e⟩
  exact fun ⟨i,a,b,e⟩ => ⟨i,a,by omega,by omega,e⟩

theorem count32 (t : Nat) : missedCount 32 t=min 3 (min (t-8) (58-t)) := by
  rw [show min 3 (min (t-8) (58-t))=min 56 (t+1)-max 9 (t-2) by omega]
  apply interval_misses (x:=31)
  · exact fun i a b => first31 (by omega)
  intro y
  rw [missed32]
  constructor
  · exact fun ⟨i,a,b,l,d,e⟩ => ⟨i,by omega,by omega,e⟩
  exact fun ⟨i,a,b,e⟩ => ⟨i,by omega,by omega,by omega,by omega,e⟩

/-!
## Check the dates

| Deadline | Missing below 28 | Missing below 32 |
| --- | --- | --- |
| 5 | 1 | 0 |
| 9 | 5 | 1 |
| 10 | 6 | 2 |
| 11 | 7 | 3 |
| 42 | 38 | 3 |
| 55 | 51 | 3 |
| 56 | 52 | 2 |
| 57 | 53 | 1 |
| 58 | 54 | 0 |

Both counts have eventual rate zero. One stays at
54 forever. The other returns to zero because it
had only a delay. An unchanged count over dozens
of dates can still change again. At cutoff 32 even
the identities of the three missing heights change
as the deadline moves.
-/

end Collatz.Multiplier
