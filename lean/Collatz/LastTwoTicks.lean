import Collatz.TerminalClock

/-!
# Can the same start be last on both clocks?

Suppose we have computed a column $n\ge2$ with compressed
maximum $M_D(k,n)=1$ (`FallClock.dMax`). Every start has
arrived by then. How many **shortcut** steps did the slowest
start need? The time to complete $n$ ticks gives an upper
bound $S_{n-1}(k)+1$. It can include extra trips around $1,2$
for starts that actually arrived earlier.

There is an exact test for equality in that bound. Look at
the last two entries before the column of ones. Their difference
is one or two. A difference of one means that some start first
arrives at the upper bound (`FallClock.FirstOne`). A difference
of two means every start arrives strictly earlier.

Here is why. One tick before the column of ones every start
is at 1 or 2. The last tick costs **two** steps from 1 but
only **one** from 2. In the latter case this is the very first
arrival. If the latest time increases by only one, a start
winning the previous time column must be at 2. Conversely, a
first arrival at the upper bound must be from 2, so the previous
time column is just one step behind.
-/

namespace Collatz.FallClock

open WordGrowth

/-- The first visit to one, measured in shortcut steps. -/
def FirstOne (x t : Nat) : Prop :=
  walk t x = 1 ∧ ∀ u, u < t → walk u x ≠ 1

theorem first_exists {x : Nat} (reach : Reaches T x 1) : ∃ t, FirstOne x t := by
  obtain ⟨n,h⟩ := reach
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ u, u<n ∧ walk u x = 1
    · obtain ⟨u,l,a⟩ := e
      exact ih u l a
    exact ⟨n,h,fun u l a => e ⟨u,l,a⟩⟩

theorem FirstOne.le {x t u : Nat} (first : FirstOne x t) (hit : walk u x = 1) :
    t ≤ u := Nat.le_of_not_gt (fun h => first.2 u h hit)

theorem tick_one {x n : Nat} (h : orbit step n x = 1) :
    walk (time x n) x = 1 := (sample x n).1.trans h

theorem arrived {k n : Nat} (hk : 0 < k) (done : dMax k n = 1)
    {x : Nat} (sx : bits k x) : orbit step n x = 1 := by
  obtain ⟨t,e,h⟩ := (dMax_one hk).mp done x sx
  exact one_at_tick e h

theorem padded_bound {k b t x : Nat} (hk : 0 < k) (done : dMax k (b+1) = 1)
    (sx : bits k x) (first : FirstOne x t) :
    t ≤ latest k b + 1 ∧ falls t x ≤ b+1 := by
  have before := first.le (tick_one (arrived hk done sx))
  have := time_eq x b
  have := (latest_spec hk b).2 _ sx
  have e : falls t x ≤ falls (time x (b+1)) x := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le before
    rw [e,falls_add]
    omega
  have f := (sample x (b+1)).2
  omega

theorem last_step {x n : Nat} (pos : 0 < x) (done : orbit step (n+1) x = 1) :
    orbit step n x = 1 ∨ orbit step n x = 2 := by
  obtain ⟨e,f⟩ := sample x n
  have h := (to_peak f).2
  rw [e,(at_peak x n).2,done] at h
  have := walk_pos pos (time x n)
  omega

theorem last_inc (x b : Nat) :
    lastTime x (b+1) = lastTime x b + cost (orbit step (b+1) x) := by
  have := time_eq x b
  have := time_eq x (b+1)
  have := time_succ x (b+1)
  omega

theorem last_cases {k b : Nat} (hk : 0 < k) (done : dMax k (b+2) = 1)
    {x : Nat} (sx : bits k x) :
    (lastTime x (b+1) = lastTime x b + 1 ∧ orbit step (b+1) x = 2) ∨
    (lastTime x (b+1) = lastTime x b + 2 ∧ orbit step (b+1) x = 1) := by
  have p := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) sx.1
  have h := last_inc x b
  rcases last_step p (arrived hk done sx) with e|e
  · rw [e,show cost 1 = 2 by decide +kernel] at h
    exact .inr ⟨h,e⟩
  · rw [e,show cost 2 = 1 by decide +kernel] at h
    exact .inl ⟨h,e⟩

theorem one_or_two {k b : Nat} (hk : 0 < k) (done : dMax k (b+2) = 1) :
    latest k (b+1) = latest k b + 1 ∨ latest k (b+1) = latest k b + 2 := by
  obtain ⟨⟨x,sx,ex⟩,lo⟩ := latest_spec hk b
  obtain ⟨⟨z,sz,ez⟩,hi⟩ := latest_spec hk (b+1)
  have := lo _ sz
  have := hi _ sx
  have := last_cases hk done sx
  have := last_cases hk done sz
  omega

theorem last_arrival {x b : Nat} (done : orbit step (b+1) x = 1)
    (prev : orbit step b x = 2) : FirstOne x (time x (b+1)) := by
  refine ⟨tick_one done,?_⟩
  intro u le hit
  have a := one_at_tick hit ((at_most x u b).mpr le)
  omega

theorem last_test {k b : Nat} (hk : 0 < k) (done : dMax k (b+2) = 1) :
    latest k (b+1) = latest k b + 1 ↔
      ∃ x, bits k x ∧ FirstOne x (latest k (b+1)+1) := by
  constructor
  · intro gap
    obtain ⟨x,sx,e⟩ := (latest_spec hk b).1
    have up := (latest_spec hk (b+1)).2 _ sx
    obtain ⟨u,v⟩ := (last_cases hk done sx).resolve_right (by rintro ⟨a,_⟩; omega)
    have h := last_arrival (arrived hk done sx) v
    have te : time x (b+2) = lastTime x (b+1)+1 := time_eq x (b+1)
    rw [show latest k (b+1)+1 = time x (b+2) by omega]
    exact ⟨x,sx,h⟩
  · rintro ⟨x,sx,first⟩
    have hi := first.le (tick_one (arrived hk done sx))
    have lo := (latest_spec hk b).2 _ sx
    have te : time x (b+2) = lastTime x (b+1)+1 := time_eq x (b+1)
    have := time_eq x b
    have diff := one_or_two hk done
    rcases last_cases hk done sx with h|h
    · omega
    have v := first.le (tick_one h.2)
    omega

/-!
## Adding two maxima

Write $t_x$ for the first arrival, $e_x$ for its fall count
and $a_x=t_x-2e_x$ for the final excess of rises over falls.
At any column $n$ where all have arrived, the largest elapsed
time is $2n+\max_x a_x$ (`FallClock.offset`).
Choose $n=\max_x e_x$, the first column of ones.
The test above decides exactly when
$$
                \max_x t_x = 2\max_x e_x + \max_x a_x .
$$
This requires a common maximizing start. The earliest successful
time in the peak problem concerned a **minimum**. Here we are
asking for two maxima on the same trajectory.
-/

theorem offset {k b x t : Nat} (hk : 0 < k) (done : dMax k (b+1) = 1)
    (sx : bits k x) (first : FirstOne x t) :
    lastTime x b + 1 + 2*falls t x = 2*(b+1)+t := by
  have h := (padded_bound hk done sx first).2
  by_cases eq : falls t x = b+1
  · have c := hit_clock first.1
    rw [eq,time_eq] at c
    omega
  have := terminal_time first.1 (show falls t x ≤ b by omega)
  omega

theorem joint {k b : Nat} (hk : 0 < k) (done : dMax k (b+2) = 1) :
    latest k (b+1) = latest k b + 1 ↔
    ∃ x t, bits k x ∧ FirstOne x t ∧ falls t x = b+2 ∧
      ∀ y u, bits k y → FirstOne y u → u + 2*falls t x ≤ t + 2*falls u y := by
  rw [last_test hk done]
  constructor
  · rintro ⟨x,sx,h⟩
    have a := offset hk done sx h
    have c := (padded_bound hk done sx h).2
    have hi := (latest_spec hk (b+1)).2 _ sx
    refine ⟨x,_,sx,h,by omega,fun y u sy f => ?_⟩
    have := offset hk done sy f
    have := (latest_spec hk (b+1)).2 _ sy
    omega
  · rintro ⟨x,t,sx,h,eq,m⟩
    obtain ⟨z,sz,w⟩ := (latest_spec hk (b+1)).1
    obtain ⟨u,f⟩ := first_exists ⟨_, tick_one (arrived hk done sz)⟩
    have := m _ _ sz f
    have := offset hk done sz f
    have := (padded_bound hk done sx h).1
    rw [show latest k (b+1)+1=t by omega]
    exact ⟨x,sx,h⟩

end Collatz.FallClock
