import Collatz.CompleteClimbs

/-!
# How many extra rows buy all the discoveries?

Keep a cutoff $N$ and a time horizon $n$. We want
every height visited by time $t$ in the first $N$
rows to be predicted at size $N+b$ **by that very
date**, for every $t\le n$ (`Multiplier.CoversThrough`).
Let $Q_n(N)$ be the smallest such $b$
(`Multiplier.extraRows`).

This is a one-sided guarantee. The added rows may
introduce other heights. For an exact list of heights
in the original table one can [revisit its final rows](results.html#r-final-rows).

For each cell $(x,t)$ compute the inverse estimate
$D_t(T^t(x))$. The least number of extra rows to
make this one prediction true is
$$
                  \max(0,D_t(T^t(x))+1-N).
$$
Take the maximum of these charges over the entire
rectangle, with zero for the empty table. This is
computable. It suffices to check each cell at its
own date since all predictions persist.
-/

namespace Collatz.Multiplier

open FirstRows

variable {N M n t b x i y : Nat}

def CoversThrough (N n b : Nat) :=
  ∀ t≤n, ∀ y ∈ seen T N t, Predicted (N+b) t y

def extraRows (N n : Nat) : Nat :=
  (((List.range N).flatMap fun x => (List.range (n+1)).map
    (fun t => profileStart t (walk t x)+1-N)).max?).getD 0

theorem max_zero (xs : List Nat) (b : Nat) :
    xs.max?.getD 0≤b ↔ ∀ v ∈ xs, v≤b := by
  cases h : xs.max? with
  | none => exact ⟨fun _ v p => (List.ne_nil_of_mem p (List.max?_eq_none_iff.mp h)).elim,
      fun _ => Nat.zero_le _⟩
  | some v =>
    obtain ⟨u,f⟩ := List.max?_eq_some_iff.mp h
    exact ⟨fun l _ p => Nat.le_trans (f _ p) l,fun g => g _ u⟩

theorem extra_cells :
    extraRows N n≤b ↔ ∀ x<N, ∀ t≤n, profileStart t (walk t x)<N+b := by
  rw [extraRows,max_zero]
  constructor
  · intro f x l t g
    have := f _ (List.mem_flatMap.mpr ⟨x,List.mem_range.mpr l,
      List.mem_map.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le g),rfl⟩⟩)
    omega
  intro f v p
  obtain ⟨x,l,h⟩ := List.mem_flatMap.mp p
  obtain ⟨t,g,rfl⟩ := List.mem_map.mp h
  have := f _ (List.mem_range.mp l) _ (Nat.le_of_lt_succ (List.mem_range.mp g))
  omega

theorem extra_spec : extraRows N n≤b ↔ CoversThrough N n b := by
  rw [extra_cells]
  constructor
  · intro h t l y g
    obtain ⟨x,i,u,a,rfl⟩ := all_seen.mp g
    exact predicted_later (predicted_start.mpr (h x u _ (Nat.le_trans a l))) a
  intro h x l t u
  exact predicted_start.mp (h _ u _ (all_seen.mpr ⟨x,t,l,Nat.le_refl _,rfl⟩))

theorem extra_fits (N n : Nat) : CoversThrough N n (extraRows N n) :=
  extra_spec.mp (Nat.le_refl _)

theorem extra_le (l : x<N) (p : t≤n) :
    profileStart t (walk t x)<N+extraRows N n :=
  (extra_cells.mp (Nat.le_refl _)) _ l _ p

theorem extra_time (h : t≤n) : extraRows N t≤extraRows N n :=
  extra_spec.mpr fun _ l => extra_fits _ _ _ (Nat.le_trans l h)

theorem extra_quarter (N n : Nat) : 4*extraRows N n≤n := by
  have a : extraRows N n≤n/4 := by
    apply extra_spec.mpr
    intro t l y w
    have := (least_seen ..).mpr w
    have f := excess_quarter t y
    unfold excess at f
    exact predicted_start.mpr (by omega)
  omega

theorem extra_full (h : n≤t) : extraRows (2^t) n=0 := by
  apply Nat.eq_zero_of_le_zero
  rw [extra_spec,CoversThrough,Nat.add_zero]
  exact fun i l _ => full_prediction (Nat.le_trans l h)

/-!
# Three basic checks

1. At fixed $N$, the charge $Q_n(N)$ can only rise
   as we ask to cover more dates. It eventually becomes
   constant. The [cap for a fixed starting row](results.html#r-rival-range)
   bounds every cell independently of time.
2. Moving the cutoff up one row can save at most one
   extra row. Equivalently $N+Q_n(N)$ never decreases.
3. The cost is at most $\lfloor n/4\rfloor$ by the
   [quarter bound](results.html#r-quarter-error).
   It vanishes for a complete binary table of size
   $2^k$ when $k\ge n$. In between it can be positive.

For example, through date five the table of 28 rows
needs one extra row to cover the [height 71](results.html#r-worst-five).
At the same date a table with 32 rows needs none.
-/

theorem cutoff_mono (h : N≤M) : N+extraRows N n≤M+extraRows M n := by
  have e : extraRows N n≤M+extraRows M n-N := by
    apply extra_cells.mpr
    intro x l t u
    have := extra_le (Nat.lt_of_lt_of_le l h) u
    omega
  omega

theorem extra_cap (N n : Nat) : N+extraRows N n≤fixedCap N+1 := by
  have p : N≤fixedCap N := by unfold fixedCap;omega
  have u : extraRows N n≤fixedCap N+1-N := by
    apply extra_cells.mpr
    intro x l t _
    have := cap_prediction (Nat.le_refl t) (show walk t x=walk t x from rfl)
    have : fixedCap x≤fixedCap N := by unfold fixedCap;omega
    omega
  omega

theorem extra_eventual (N : Nat) :
    ∃ n, (∀ t, n≤t → extraRows N t=extraRows N n) ∧
      ∀ b, CoversTable N (N+b) ↔ extraRows N n≤b := by
  obtain ⟨b,u,g⟩ := least_nat (P:=fun b => ∀ t, extraRows N t≤b)
    ⟨fixedCap N+1,fun t => by have := extra_cap N t;omega⟩
  have h : ∃ n, extraRows N n=b := by
    apply Classical.byContradiction
    intro z
    have f (n) : extraRows N n<b := Nat.lt_of_le_of_ne (u n) (fun e => z ⟨n,e⟩)
    have := g (b-1) (fun n => by have := f n;omega)
    have := f 0
    omega
  obtain ⟨n,w⟩ := h
  refine ⟨n,fun _ l => Nat.le_antisymm (by rw [w];exact u _) (extra_time l),fun v => ?_⟩
  exact ⟨fun p => extra_spec.mpr (fun _ _ _ a => p a),
    fun l {_ _} a => extra_spec.mp (Nat.le_trans (u _) (w ▸ l)) _ (Nat.le_refl _) _ a⟩

theorem early_examples : extraRows 28 5=1 ∧ extraRows 32 5=0 := by
  have f := extra_le (N:=28) (by decide : 27<28) (Nat.le_refl 5)
  rw [error71.1,error71.2.2.2.2.1] at f
  have := extra_quarter 28 5
  refine ⟨by omega,?_⟩
  rw [show (32:Nat)=2^5 by decide]
  exact extra_full (Nat.le_refl 5)

end Collatz.Multiplier
