import Collatz.ExceptionSize
import Collatz.SyracuseCost

/-!
# The test on the odd map itself

Does counting odd inputs really give the comparison on
odd numbers? Recall [Chapter 18](Chapter18.html).
One step of the Syracuse map $S$ (`InverseTime.S`)
from an odd input is a rise followed by all the falls
up to the next odd number. Write $A_h(x)$ for the
number of shortcut steps used by $h$ such jumps
(`InverseTime.totalCost`).

For odd $x$, `Multiplier.SyracuseMinimum` says that the
only way to reach $S^h(x)$ from **any odd** $v\le x$
in at most $h$ jumps is from $x$ in exactly $h$ jumps.

This single comparison at the end is equivalent to
**all** the shortcut prefix tests through time $A_h(x)$.
There are two reasons.

* A visitor at an intermediate step can follow the
  rest of our path. Its odd count stays within budget.
  Agreement of the two starts and durations at the
  end implies agreement at the intermediate visit.
* A visitor may start even. Remove its initial halvings
  to obtain an odd start no larger than the original
  one. If we removed anything, it is strictly smaller.
  From an odd start to an odd target we can now use
  `InverseTime.cost_iff`.
-/

namespace Collatz.Multiplier

open FirstRows InverseTime ResidueProduct

variable {x v z n t s h a i : Nat}

theorem minimum_prefix (b : OddMinimum x n) (l : i≤n) : OddMinimum x i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  intro v s u q e
  have f : walk (s+m) v=walk (i+m) x := by rw [walk,orbit_add,orbit_add]; exact congrArg (walk m) e
  have d : oddCount (s+m) v≤oddCount (i+m) x := by rw [oddCount_add,oddCount_add,e]; omega
  obtain ⟨a,c⟩ := b v (s+m) u d f
  exact ⟨a,by omega⟩

theorem odd_prefix_iff (x n : Nat) : OddPrefixes x n ↔ OddMinimum x n :=
  ⟨fun p => p n (Nat.le_refl _),fun p _ => minimum_prefix p⟩

def SyracuseMinimum (x h : Nat) := ∀ v a, v%2=1 → v≤x → a≤h →
  orbit S a v=orbit S h x → v=x ∧ a=h

theorem strip_visitor (p : walk s v%2=1) :
    ∃ u, u%2=1 ∧ u≤v ∧ orbit S (oddCount s v) u=walk s v ∧
      (u=v → totalCost (oddCount s v) u=s) := by
  induction s using Nat.strongRecOn generalizing v with
  | ind s ih =>
    by_cases o : v%2=1
    · have w := (cost_iff o p).mp ⟨rfl,rfl⟩
      exact ⟨v,o,Nat.le_refl _,w.1,fun _ => w.2⟩
    cases s with
    | zero => exact (o p).elim
    | succ s =>
      have e : v%2=0 := by omega
      obtain ⟨u,q,l,g,_⟩ := ih s (by omega) (v:=T v) p
      have y : T v=v/2 := by simp [T,e]
      rw [oddCount,e,Nat.zero_add]
      exact ⟨u,q,by omega,g,by intro;omega⟩

theorem syracuse_iff (o : x%2=1) (h : Nat) :
    SyracuseMinimum x h ↔ OddPrefixes x (totalCost h x) := by
  obtain ⟨y,c,w⟩ := odd_clock o h
  rw [odd_prefix_iff]
  constructor
  · intro p v s b l e
    obtain ⟨u,q,a,g,f⟩ := strip_visitor (show walk s v%2=1 by rw [e,y,w])
    obtain ⟨m,k⟩ := p u (oddCount s v) q (by omega) (by omega) (g.trans (e.trans y))
    have r := f (by omega)
    rw [m,k] at r
    exact ⟨by omega,r.symm⟩
  intro p v a q b l e
  obtain ⟨j,r,_⟩ := odd_clock q a
  have z := p v _ b (by rw [r,c];exact l) (j.trans (e.trans y.symm))
  rw [z.2,z.1] at r
  exact ⟨z.1,r.symm.trans c⟩

theorem cost_mono (o : x%2=1) (l : i≤h) : totalCost i x≤totalCost h x := by
  obtain ⟨y,b,w⟩ := odd_clock o h
  have r := (odd_clock o i).2.1
  have p : walk (totalCost h x) x%2=1 := by rw [y,w]
  exact Nat.le_of_not_gt fun q =>
    Nat.not_lt_of_ge (by omega) (next_rise p q)

theorem SyracuseMinimum.prefix (p : SyracuseMinimum x h) (o : x%2=1)
    (l : i≤h) : SyracuseMinimum x i :=
  (syracuse_iff o i).mpr (fun _ k =>
    (syracuse_iff o h).mp p _ (Nat.le_trans k (cost_mono o l)))

/-!
# Which visitors are part of our own path?

At the $i$-th odd target, the predecessor $a$ jumps
back along our path is $S^{i-a}(x)$. Call it the
**trunk** predecessor. Manuscripts 152 and 167 ask
that every *other* odd predecessor of depth $a\le i$
be strictly larger than $x$ (`Multiplier.OffTrunk`),
for every $i\le h$.

They also require that each nonempty odd prefix has
multiplier greater than one, $3^i>2^{A_i(x)}$
(`Multiplier.OddBallot`). This is sometimes called a
ballot condition. It makes the forward path stay
strictly above $x$ at every positive odd depth.
So the trunk predecessor cannot spoil our test.
At $a=i$ it is $x$ itself, the one allowed visit.
-/

def OffTrunk (x h : Nat) := ∀ i≤h, ∀ v a, v%2=1 → a≤i → orbit S a v=orbit S i x →
  v≠orbit S (i-a) x → x<v

/-!
The last valuation gives an even shorter test.
If the two last valuations at a meeting agree, the
previous odd values are equal. Move both paths one
jump back. Continue until the last valuations differ
(the test in Definition 1.2 of manuscript 152) or
the visitor's depth is zero (the trunk case).
-/

def LastValuation (x h : Nat) := ∀ i, i<h → ∀ v a, v%2=1 → a≤i →
  orbit S (a+1) v=orbit S (i+1) x →
  divisions (orbit S a v)≠divisions (orbit S i x) → x<v

theorem last_valuation_iff (x h : Nat) : LastValuation x h ↔ OffTrunk x h := by
  constructor
  · intro p i k v a q l e b
    induction a generalizing i with
    | zero =>
      rw [Nat.sub_zero] at b
      exact (b e).elim
    | succ a ih =>
      cases i with
      | zero => omega
      | succ i =>
        by_cases f : divisions (orbit S a v)=divisions (orbit S i x)
        · have y := (odd_map (orbit S a v)).1
          have z := (odd_map (orbit S i x)).1
          rw [orbit_succ,orbit_succ] at e
          rw [e,f] at y
          exact ih i (by omega) (by omega) (by omega) (by simpa using b)
        exact p i k v a q (by omega) e f
  intro p i l v a q k e d
  refine p (i+1) l v (a+1) q (by omega) e (fun b => d ?_)
  rw [b,← orbit_add,show i+1-(a+1)+a=i by omega]

def OddBallot (x h : Nat) := ∀ i≤h, 0<i → 2^totalCost i x<3^i

theorem odd_ballot (o : x%2=1) (p : ¬Loss x (totalCost h x)) : OddBallot x h := by
  intro i l b
  have k := (odd_clock o i).2.1
  have a := WordGrowth.split_count (totalCost i x) x
  have z := winner_growing p _ (cost_mono o l) (by omega)
  rwa [k] at z

theorem OddBallot.above (p : OddBallot x h) (o : x%2=1) (l : i≤h) (b : 0<i) :
    x<orbit S i x := by
  obtain ⟨y,g,_⟩ := odd_clock o i
  have z := TwoSided.backward (totalCost i x) x
  rw [y,g] at z
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (p i l b) (by omega : 0<x)) z)

theorem SyracuseMinimum.off (p : SyracuseMinimum x h) (o : x%2=1) : OffTrunk x h := by
  intro i l v a q b m d
  apply Nat.lt_of_not_ge
  intro u
  obtain ⟨f,g⟩ := p.prefix o l v a q u b m
  exact d (by rw [f,g,Nat.sub_self];rfl)

theorem off_trunk_iff (o : x%2=1) (p : OddBallot x h) : OffTrunk x h ↔ SyracuseMinimum x h := by
  refine ⟨?_,fun b => b.off o⟩
  intro k v a q b l m
  have t : v=orbit S (h-a) x := Classical.byContradiction fun d =>
    Nat.not_lt_of_ge b (k h (Nat.le_refl _) v a q l m d)
  have z : h-a=0 := Nat.eq_zero_of_not_pos fun u => Nat.not_lt_of_ge (by omega)
    (p.above o (Nat.sub_le _ _) u)
  rw [z] at t
  exact ⟨t,by omega⟩

end Collatz.Multiplier
