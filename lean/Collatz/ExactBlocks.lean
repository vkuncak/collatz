import Collatz.ExactTail

/-!
# Counting correct dates

Fix a block of $L$ dates starting at $n$ on which
the least source has one value $a<2^k$. When the
target heights are distinct, there are at most
$2k+3$ dates with zero error (`Multiplier.zeroTimes`).
Every such height must be on the first $2k+3$
positions of the trajectory from $a$, including
position zero. This is just a count of images.
-/

namespace Collatz.Multiplier

open FirstRows

variable {x n L a k t : Nat}

def zeroTimes (x n L : Nat) :=
  (List.range' n L).filter (fun i => decide (errorAt x i=0))


@[simp]
theorem mem_zeroTimes : t ∈ zeroTimes x n L ↔
    (n≤t ∧ t<n+L) ∧ errorAt x t=0 := by
  simp [zeroTimes,List.mem_range'_1]

theorem count_images {b : Nat}
    (witness : ∀ t, n≤t → t<n+L → errorAt x t=0 → ∃ s, s<b ∧ walk s a=walk t x)
    (inj : ∀ i j, n≤i → i<j → j<n+L → walk i x≠walk j x) :
    (zeroTimes x n L).length≤b := by
  let ys := (zeroTimes x n L).map (fun i => walk i x)
  have nd : ys.Nodup := by
    apply List.pairwise_map.mpr
    have ht : (zeroTimes x n L).Nodup := List.Pairwise.filter _ (List.nodup_range' 1)
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj ne e => ?_) ht
    obtain ⟨⟨b,c⟩,_⟩ := mem_zeroTimes.mp hi
    obtain ⟨⟨u,v⟩,_⟩ := mem_zeroTimes.mp hj
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact inj i j b h v e
    exact inj j i u h c e.symm
  have sub : ys ⊆ (List.range b).map (fun i => walk i a) := by
    intro y h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨b,c⟩,z⟩ := mem_zeroTimes.mp ht
    obtain ⟨s,m,w⟩ := witness t b c z
    exact List.mem_map.mpr ⟨s,List.mem_range.mpr m,w⟩
  simpa [ys] using nd.length_le_of_subset sub

theorem exact_count (p : 0<x) (f : ∀ t, n≤t → t<n+L → rowAt x t=a) (l : a<2^k)
    (inj : ∀ i j, n≤i → i<j → j<n+L → walk i x≠walk j x) :
    (zeroTimes x n L).length≤2*k+3 := by
  refine count_images (a:=a) ?_ inj
  intro t b c z
  have e : leastInput t (walk t x)=a := f t b c
  obtain ⟨s,_,m,w,_⟩ := zero_short (walk_pos p t) (by rwa [e] : leastInput t (walk t x)<2^k) z
  rw [e] at w
  exact ⟨s,by omega,w⟩

/-!
# Why the heights are distinct

Suppose a loop of $P$ steps contains only values
at least $2^k$ and never visits one. We use the
bound $P>10(2k+5)$ (`Multiplier.LongLaps`).
[The Mathlib argument](results.html#r-exact-spacing)
proves it from the estimates on cycles and the
kernel check of the initial interval. The factor ten
makes the following alternative easy to state.
Here $k$ will be $\lfloor\log_2 a\rfloor$, one
less than the bit length in the preceding count.

If a block of at most $10(2k+5)$ dates avoids one
and its heights are at least $2^k$, a repetition
would give just such a loop. Every value visited by
the loop occurs already between the two equal dates.
-/

def LongLaps : Prop :=
  ∀ {x P k : Nat}, 0<x → ¬Reaches T x 1 → 0<P → walk P x=x →
    (∀ i, 2^k≤walk i x) → 10*(2*k+5)<P

theorem repeat_in_lap {P : Nat} (u : 0<P) (b : walk P x=x) (t : Nat) :
    ∃ j, j<P ∧ walk t x=walk j x := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases l : t<P
    · exact ⟨t,l,rfl⟩
    obtain ⟨j,m,h⟩ := ih (t-P) (by omega)
    refine ⟨j,m,?_⟩
    conv => lhs; arg 1; rw [← Nat.add_sub_of_le (Nat.le_of_not_lt l)]
    rw [show walk (P+(t-P)) x=walk (t-P) (walk P x) from orbit_add T _ _ _,b,h]

theorem LongLaps.distinct (long : LongLaps) (p : 0<x)
    (f : ∀ t, n≤t → t<n+L → 2^k≤walk t x ∧ walk t x≠1)
    (l : L≤10*(2*k+5)) :
    ∀ i j, n≤i → i<j → j<n+L → walk i x≠walk j x := by
  intro i j lo lt hi e
  have u : 0<j-i := by omega
  have b : walk (j-i) (walk i x)=walk i x := by
    unfold walk at *
    rw [← orbit_add,Nat.add_sub_of_le (Nat.le_of_lt lt),e]
  have lap (t : Nat) : 2^k≤walk t (walk i x) ∧ walk t (walk i x)≠1 := by
    obtain ⟨s,m,h⟩ := repeat_in_lap u b t
    rw [h,show walk s (walk i x)=walk (i+s) x from (orbit_add T _ _ _).symm]
    exact f _ (by omega) (by omega)
  have nc : ¬Reaches T (walk i x) 1 := fun ⟨s,h⟩ => (lap s).2 h
  have := long (walk_pos p i) nc u b fun t => (lap t).1
  omega

/-!
# A finite block with a fixed least row

Put $b(a)=2\lfloor\log_2 a\rfloor+5$
(`Multiplier.rowLimit`). If $b(a)+1$ consecutive
dates all have the same least start $a$ and the
estimate is exact throughout, the trajectory from
$x$ visits one **within those dates**. This is a
recognition criterion. Checking it can be much more
expensive than testing the trajectory for one.
-/

def rowLimit (a : Nat) := 2*a.log2+5

theorem LongLaps.block (long : LongLaps) (p : 0<x)
    (f : ∀ t, n≤t → t<n+L → rowAt x t=a)
    (nc : ∀ t, n≤t → t<n+L → walk t x≠1)
    (l : L≤10*rowLimit a) :
    (zeroTimes x n L).length≤rowLimit a := by
  by_cases h : 0<L
  · have ap : 0<a := by
      rw [← f n (Nat.le_refl _) (by omega)]
      exact least_positive _ (walk_pos p n)
    have low (t) (b : n≤t) (c : t<n+L) : 2^a.log2≤walk t x ∧ walk t x≠1 := by
      refine ⟨Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt ap)) ?_,nc _ b c⟩
      rw [← f t b c]
      exact (row_at_bounds ..).2
    have := exact_count p f Nat.lt_log2_self (long.distinct p low l)
    unfold rowLimit
    omega
  rw [show L=0 by omega]
  simp [zeroTimes]

theorem full_block (z : ∀ t, n≤t → t<n+L → errorAt x t=0) :
    (zeroTimes x n L).length=L := by
  unfold zeroTimes
  rw [List.filter_eq_self.mpr, List.length_range']
  intro t h
  obtain ⟨l,u⟩ := List.mem_range'_1.mp h
  exact decide_eq_true (z t l u)

def FlatBlock (x n a : Nat) :=
  ∀ t, n≤t → t<n+(rowLimit a+1) → rowAt x t=a ∧ errorAt x t=0

theorem LongLaps.flat (long : LongLaps) (p : 0<x) (e : FlatBlock x n a) :
    ∃ t, n≤t ∧ t<n+(rowLimit a+1) ∧ walk t x=1 := by
  apply Classical.byContradiction
  intro h
  have b : rowLimit a+1≤10*rowLimit a := by unfold rowLimit;omega
  have w := long.block p (n:=n) (fun t l u => (e t l u).1)
    (fun t l u g => h ⟨t,l,u,g⟩) b
  rw [full_block (fun t l u => (e t l u).2)] at w
  omega

/-!
# How often is the estimate right?

After the least start has settled, partition dates
into blocks of length $10b(a)$. On a trajectory
avoiding one, every such block has at most $b(a)$
correct dates. The same holds for every translate of
a block sufficiently far out (`Multiplier.SparseExact`).
If instead the orbit reaches one, every sufficiently
late date is correct.

In particular arbitrarily long consecutive runs of
correct estimates (`Multiplier.ExactRuns`) suffice for
convergence. Here the least row is allowed to vary and
the runs may occur anywhere on the trajectory.
-/

def SparseExact (x : Nat) :=
  ∃ b N, 0<b ∧ ∀ n, N≤n → (zeroTimes x n (10*b)).length≤b

def ExactRuns (x : Nat) := ∀ L, ∃ n, ∀ t, n≤t → t<n+L → errorAt x t=0

theorem LongLaps.sparse (long : LongLaps) (p : 0<x) (nc : ¬Reaches T x 1) :
    SparseExact x := by
  obtain ⟨a,N,_,_,_,f⟩ := settled_row p
  exact ⟨rowLimit a,N,by unfold rowLimit;omega,fun n l =>
    long.block p (fun t b _ => f t (Nat.le_trans l b))
      (fun t _ _ e => nc ⟨t,e⟩) (Nat.le_refl _)⟩

theorem EventuallyExact.runs (h : EventuallyExact x) : ExactRuns x := by
  obtain ⟨N,f⟩ := h
  exact fun _ => ⟨N,fun t b _ => f t b⟩

theorem ExactRuns.frequent (h : ExactRuns x) : ¬SparseExact x := by
  rintro ⟨b,N,p,f⟩
  obtain ⟨n,g⟩ := h (N+10*b)
  have c := f (n+N) (by omega)
  rw [full_block (fun t l u => g t (by omega) (by omega))] at c
  omega

theorem LongLaps.of_runs (long : LongLaps) (p : 0<x) (r : ExactRuns x) :
    Reaches T x 1 :=
  Classical.byContradiction fun nc => r.frequent (long.sparse p nc)

theorem flat_of_reaches (p : 0<x) (r : Reaches T x 1) : ∃ n a, FlatBlock x n a := by
  obtain ⟨a,N,_,_,_,f⟩ := settled_row p
  obtain ⟨M,g⟩ := reached_exact r
  exact ⟨N+M,a,fun t l _ => ⟨f t (by omega),g t (by omega)⟩⟩

theorem LongLaps.of_flat (long : LongLaps) (p : 0<x) (h : ∃ n a, FlatBlock x n a) :
    Reaches T x 1 := by
  obtain ⟨n,a,g⟩ := h
  obtain ⟨t,_,_,e⟩ := long.flat p g
  exact ⟨t,e⟩

/-!
## Exercise 36.1

**Statement.** Suppose the least row is $13$ for
$110$ consecutive dates. Could $12$ of the estimates
in that block be right? Is the block
length $110$ a bound on how long the calculation
needs in order to decide convergence?

<details class="proof" markdown="1">
<summary>Solution</summary>

Here $\lfloor\log_2 13\rfloor=3$, so $b(13)=11$.
The bound on correct dates is eleven. Thus twelve
correct estimates force a visit to one within that
block. At that date even the empty path from one is
available, contradicting the least row being $13$.
A block with fewer correct estimates does
not decide what happens later. The least row could
change after this block. We have no general test for when it settles.

</details>

**Open question** Can we force arbitrarily long
runs of exact estimates for every positive start?
[The converse implications](results.html#r-exact-convergence)
show that this question is equivalent to the Collatz
conjecture.
-/

end Collatz.Multiplier
