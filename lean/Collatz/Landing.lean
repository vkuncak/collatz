import Collatz.Loops

/-!
# Dynamics of the total landing map

## A second clock

One tick of $L$ costs $g(x)$ ticks of $T$. To recover the elapsed shortcut
time, sum the gaps at successive landings. Every gap is positive, so
the total increases strictly. `landing_sample` identifies the two
descriptions of the endpoint. This is the first example of a technique
we will use repeatedly, sampling a trajectory at selected times.

Sampling could hide information. Here the stop test forces every visit
to 1 to be noticed. Also $L(1)=1$. Further results below compare repeated
values, escape to infinity and mergers (two walks sharing some future
value, possibly at different times).

The positive-time samples are exactly the visits to {1} ∪ S, even after
arrival at one. This identifies the basin, periodic points and divergent
orbits of the induced map. It also preserves arbitrary-clock mergers.
-/

namespace Collatz

/-- Shortcut time of the i-th landing, counting the starting point as sample zero. -/
def landingTime (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => gap x + landingTime (landing x) i

theorem landingTime_add (x i j : Nat) :
    landingTime x (i+j) = landingTime x i + landingTime (orbit landing i x) j := by
  induction i generalizing x with
  | zero => simp [landingTime, orbit]
  | succ i ih =>
    rw [Nat.succ_add, landingTime, landingTime, orbit, ih, Nat.add_assoc]

theorem landingTime_ge (x i : Nat) : i ≤ landingTime x i := by
  induction i generalizing x with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have pos : 0 < gap x := Nat.succ_pos _
    have := ih (landing x)
    rw [landingTime]
    omega

theorem landingTime_strict (x : Nat) {i j : Nat} (h : i < j) :
    landingTime x i < landingTime x j := by
  have e := landingTime_add x i (j-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt h)] at e
  have := landingTime_ge (orbit landing i x) (j-i)
  omega

/-- Sampling keeps the exact state and the elapsed shortcut time. -/
theorem landing_sample (x i : Nat) :
    orbit landing i x = walk (landingTime x i) x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [orbit, ih, landingTime]
    exact (orbit_add T (gap x) (landingTime (landing x) i) x).symm

theorem landing_pos {x : Nat} (hx : 0 < x) : 0 < landing x :=
  walk_pos hx (gap x)

theorem landing_stop {x i : Nat} (hx : 0 < x) (hi : 0 < i) :
    Stop (orbit landing i x) := by
  cases i with
  | zero => omega
  | succ i =>
    rw [orbit_succ]
    have hp : 0 < orbit landing i x := by
      rw [landing_sample]
      exact walk_pos hx _
    exact (gap_spec hp).2.2.1

theorem landing_one : landing 1 = 1 := by
  rcases (gap_spec (x:=1) (by omega)).2.2.1 with h | h
  · exact h
  · change InS (walk (gap 1) 1) at h
    rcases trivial_walk (gap 1) with e | e <;> rw [e] at h <;> revert h <;> decide

/-- Every stop appears at its original shortcut time, with no skipped visits. -/
theorem landing_enumerates {x t : Nat} (hx : 0 < x) (hit : Stop (walk t x)) :
    ∃ i, landingTime x i = t := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases ht : t = 0
    · exact ⟨0,ht.symm⟩
    have pos := (gap_spec hx).1
    have le : gap x ≤ t := by
      by_cases h : t < gap x
      · exact False.elim ((gap_spec hx).2.2.2 t (by omega) h hit)
      · omega
    have e : walk (t-gap x) (landing x) = walk t x := by
      change orbit T (t-gap x) (orbit T (gap x) x) = orbit T t x
      rw [← orbit_add, Nat.add_sub_of_le le]
    obtain ⟨i,hi⟩ := ih (t-gap x) (by omega) (landing_pos hx) (by rw [e]; exact hit)
    exact ⟨i+1, by rw [landingTime,hi,Nat.add_sub_of_le le]⟩

theorem landing_time_iff {x t : Nat} (hx : 0 < x) (ht : 0 < t) :
    (∃ i, landingTime x i = t) ↔ Stop (walk t x) := by
  refine ⟨?_,landing_enumerates hx⟩
  rintro ⟨i,rfl⟩
  rw [← landing_sample]
  apply landing_stop hx
  cases i with
  | zero => rw [landingTime] at ht; omega
  | succ i => exact Nat.succ_pos _

theorem landing_reaches_iff {x y : Nat} (hx : 0 < x) (hy : Stop y) :
    Reaches landing x y ↔ Reaches T x y := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨landingTime x i, (landing_sample x i).symm.trans e⟩
  · rintro ⟨t,e⟩
    have hit : Stop (walk t x) := by rw [show walk t x = y from e]; exact hy
    obtain ⟨i,hi⟩ := landing_enumerates hx hit
    exact ⟨i,by rw [landing_sample,hi]; exact e⟩

theorem landing_reaches_one_iff {x : Nat} (hx : 0 < x) :
    Reaches landing x 1 ↔ Reaches T x 1 := landing_reaches_iff hx (.inl rfl)

theorem landing_conjecture_iff : Conjecture landing ↔ CollatzConjecture := by
  rw [conjecture_iff]
  exact ⟨fun h x hx => (landing_reaches_one_iff hx).mp (h x hx),
    fun h x hx => (landing_reaches_one_iff hx).mpr (h x hx)⟩

/-- The starting point can recur under landing precisely when it is a
stop and periodic for T. -/
theorem landing_periodic_stop_iff {x : Nat} (hx : 0 < x) :
    Periodic landing x ↔ Stop x ∧ Periodic T x := by
  constructor
  · rintro ⟨i,hi,e⟩
    have s := landing_stop hx hi
    rw [e] at s
    exact ⟨s,landingTime x i,Nat.lt_of_lt_of_le hi (landingTime_ge x i),
      (landing_sample x i).symm.trans e⟩
  · rintro ⟨s,p,hp,e⟩
    have visit : Stop (walk p x) := by rw [show walk p x = x from e]; exact s
    obtain ⟨i,hi⟩ := landing_enumerates hx visit
    refine ⟨i,?_,by rw [landing_sample,hi]; exact e⟩
    cases i with
    | zero => rw [landingTime] at hi; omega
    | succ i => exact Nat.succ_pos _

theorem landing_periodic_iff {x : Nat} (hx : 0 < x) :
    Periodic landing x ↔ x = 1 ∨ (InS x ∧ NontrivialCycle x) := by
  rw [landing_periodic_stop_iff hx]
  constructor
  · rintro ⟨e | s,p⟩
    · exact .inl e
    · refine .inr ⟨s,hx,p,?_,?_⟩ <;> unfold InS at s <;> omega
  · rintro (rfl | ⟨s,h⟩)
    · exact ⟨.inl rfl,2,by decide,rfl⟩
    · exact ⟨.inr s,h.2.1⟩

private theorem periodic_of_repeat {f : Nat → Nat} {x i j : Nat} (h : i < j)
    (e : orbit f i x = orbit f j x) : Periodic f (orbit f i x) := by
  refine ⟨j-i,by omega,?_⟩
  rw [← orbit_add,Nat.add_sub_of_le (Nat.le_of_lt h),e]

/-- Existence of any repeated state, including one after a transient prefix,
is unchanged by sampling. The two repetition times may change. -/
theorem landing_repeats_iff {x : Nat} (hx : 0 < x) :
    (∃ i j, i < j ∧ orbit landing i x = orbit landing j x) ↔
    (∃ i j, i < j ∧ walk i x = walk j x) := by
  constructor
  · rintro ⟨i,j,h,e⟩
    exact ⟨landingTime x i,landingTime x j,landingTime_strict x h,
      by rw [← landing_sample, ← landing_sample, e]⟩
  · rintro ⟨i,j,h,e⟩
    have hp := periodic_of_repeat (f:=T) (x:=x) h e
    have le : i ≤ landingTime x (i+1) := Nat.le_trans (Nat.le_succ i) (landingTime_ge x _)
    have per : Periodic T (orbit landing (i+1) x) := by
      rw [landing_sample]
      have hp' := hp.forward (landingTime x (i+1)-i)
      rw [← orbit_add, Nat.add_sub_of_le le] at hp'
      exact hp'
    have pos : 0 < orbit landing (i+1) x := by
      rw [landing_sample]
      exact walk_pos hx _
    obtain ⟨p,hp,loop⟩ := (landing_periodic_stop_iff pos).mpr
      ⟨landing_stop hx (Nat.succ_pos i),per⟩
    exact ⟨i+1,i+1+p,by omega,by rw [orbit_add landing (i+1) p,loop]⟩

/-- Escape to infinity means eventually exceeding each fixed bound. -/
def Escapes (f : Nat → Nat) (x : Nat) : Prop :=
  ∀ b, ∃ n, ∀ t, n ≤ t → b < orbit f t x

/-- For a deterministic function on naturals, a value either recurs or
is absent after some finite time. Avoiding every repeat gives escape. -/
theorem escapes_iff_no_repeat (f : Nat → Nat) (x : Nat) :
    Escapes f x ↔ ¬ ∃ i j, i < j ∧ orbit f i x = orbit f j x := by
  constructor
  · rintro escape ⟨i,j,h,e⟩
    obtain ⟨n,bound⟩ := escape (orbit f i x)
    obtain ⟨t,ret⟩ := (periodic_of_repeat h e).back n
    specialize bound (i+n+t) (by omega)
    rw [orbit_add, orbit_add, ret] at bound
    omega
  · intro distinct
    have avoid (b : Nat) : ∃ n, ∀ t, n ≤ t → orbit f t x ≠ b := by
      by_cases hit : Reaches f x b
      · obtain ⟨n,hn⟩ := hit
        exact ⟨n+1,fun t ht e => distinct ⟨n,t,ht,hn.trans e.symm⟩⟩
      · exact ⟨0,fun t _ e => hit ⟨t,e⟩⟩
    intro b
    induction b with
    | zero =>
      obtain ⟨n,hn⟩ := avoid 0
      exact ⟨n,fun t ht => Nat.pos_of_ne_zero (hn t ht)⟩
    | succ b ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨m,hm⟩ := avoid (b+1)
      refine ⟨max n m,?_⟩
      intro t ht
      specialize hn t (by omega)
      specialize hm t (by omega)
      omega

theorem landing_escapes_iff {x : Nat} (hx : 0 < x) :
    Escapes landing x ↔ Escapes T x := by
  rw [escapes_iff_no_repeat,escapes_iff_no_repeat]
  exact not_congr (landing_repeats_iff hx)

/-- Orbit intersection allows two independently chosen times. For the
reverse implication, take one more landing after any common T-state. -/
theorem landing_merger_iff {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    (∃ z, Reaches landing x z ∧ Reaches landing y z) ↔
    (∃ z, Reaches T x z ∧ Reaches T y z) := by
  constructor
  · rintro ⟨z,⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨z,⟨landingTime x i,(landing_sample x i).symm.trans hi⟩,
      ⟨landingTime y j,(landing_sample y j).symm.trans hj⟩⟩
  · rintro ⟨z,fx,fy⟩
    have pos : 0 < z := by
      obtain ⟨t,rfl⟩ := fx
      exact walk_pos hx t
    have stop := (gap_spec pos).2.2.1
    have step : Reaches T z (landing z) := ⟨gap z,rfl⟩
    exact ⟨landing z,(landing_reaches_iff hx stop).mpr (fx.trans step),
      (landing_reaches_iff hy stop).mpr (fy.trans step)⟩

/-!
## Exact images and explicit preimages

Can every stop occur as the next landing, even when the start
must also be in $S$? For the target 1, take 20. For a target
$y\in S$, the obvious predecessor $2y$ lies outside $S$. Keep
doubling until the residue returns to 20. The first positive
power of two congruent to 1 modulo 27 is $2^{18}$. Thus
$2^{18}y$ is in $S$ and the eighteen halvings back to $y$ have
no intermediate stop (`landing_gap18`, `landing_section`).

For example, $5242880=2^{18}\cdot20$ lands at 20 and then at
1. This takes two jumps and 24 shortcut steps. Repeating the
construction gives a start needing exactly $k+1$ jumps and
$18k+6$ shortcut steps (`landing_stopping_times`). This proves
that arbitrarily long landing histories occur even for starts
that reach one.
-/

private theorem stop_pos {y : Nat} (h : Stop y) : 0 < y := by
  rcases h with e | e
  · omega
  · unfold InS at e; omega

/-- A stop is reached in one shortcut step from twice its value. -/
theorem landing_double {y : Nat} (hy : Stop y) : landing (2*y) = y := by
  have pos := stop_pos hy
  have step : walk 1 (2*y) = y := by
    change T (2*y) = y
    rw [T, ite_eq_left (by omega)]
    omega
  have spec := gap_spec (x:=2*y) (by omega)
  have stop : Stop (walk 1 (2*y)) := by rw [step]; exact hy
  have bound : gap (2*y) ≤ 1 := by
    by_cases late : 1 < gap (2*y)
    · exact False.elim (spec.2.2.2 1 (by decide) late stop)
    · omega
  have := spec.1
  unfold landing
  rw [show gap (2*y) = 1 by omega,step]

theorem landing_image (y : Nat) :
    (∃ x, 0 < x ∧ landing x = y) ↔ Stop y := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (gap_spec hx).2.2.1
  · intro stop
    have pos := stop_pos stop
    exact ⟨2*y,by omega,landing_double stop⟩

/-- Halving k times from a sufficiently divisible input. -/
private theorem walk_pow_two (y : Nat) {d k : Nat} (h : k ≤ d) :
    walk k (2^d * y) = 2^(d-k) * y := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      have e : T (2^(d+1) * y) = 2^d * y := by
        rw [Nat.pow_succ, Nat.mul_comm (2^d), Nat.mul_assoc]
        rw [T, ite_eq_left (by omega)]
        omega
      change walk k (T (2^(d+1) * y)) = 2^(d+1-(k+1)) * y
      rw [e, Nat.succ_sub_succ, ih (Nat.le_of_succ_le_succ h)]

private theorem pow_two_avoid : ∀ d : Fin 18,
    (2^d.val * 20) % 27 = 20 → d.val = 0 := by
  decide

theorem landing_section_mem {y : Nat} (hy : InS y) : InS (2^18 * y) := by
  unfold InS at *
  rw [Nat.mul_mod,hy]

/-- Every target in S has a first-return preimage in S. Since 2 has
order 18 modulo 27, none of the intervening halvings visits S. -/
theorem landing_gap18 {y : Nat} (hy : InS y) : gap (2^18 * y) = 18 := by
  have large : 1 < y := by unfold InS at hy; omega
  have pos : 0 < 2^18 * y := by omega
  have le : gap (2^18 * y) ≤ 18 := by
    apply gap_le pos (by decide)
    rw [walk_pow_two y (Nat.le_refl 18), Nat.sub_self, Nat.pow_zero, Nat.one_mul]
    exact hy
  have spec := gap_spec pos
  let d := 18 - gap (2^18 * y)
  have lt : d < 18 := by have := spec.1; unfold d; omega
  have stop : Stop (2^d * y) := by
    have h := spec.2.2.1
    unfold landing at h
    rw [walk_pow_two y le] at h
    exact h
  rcases stop with h | h
  · have bound := Nat.le_mul_of_pos_left y (show 0 < 2^d from Nat.pow_pos (by decide))
    omega
  · have noEarlier := pow_two_avoid ⟨d,lt⟩
    change (2^d * 20) % 27 = 20 → d = 0 at noEarlier
    unfold InS at h hy
    rw [Nat.mul_mod,hy] at h
    have zero : d = 0 := noEarlier (by rw [Nat.mul_mod]; exact h)
    unfold d at zero
    omega

theorem landing_section {y : Nat} (hy : InS y) : landing (2^18 * y) = y := by
  unfold landing
  rw [landing_gap18 hy, walk_pow_two y (Nat.le_refl 18), Nat.sub_self, Nat.pow_zero, Nat.one_mul]

theorem landing_twenty : landing 20 = 1 := by decide

/-- Restricting the source to S leaves the entire positive image unchanged. -/
theorem landing_image_s (y : Nat) :
    (∃ x, InS x ∧ landing x = y) ↔ Stop y := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have pos : 0 < x := by unfold InS at hx; omega
    exact (gap_spec pos).2.2.1
  · rintro (rfl | h)
    · exact ⟨20,by decide,landing_twenty⟩
    · exact ⟨2^18*y,landing_section_mem h,landing_section h⟩

theorem landing_section_pow_mem {y : Nat} (hy : InS y) (k : Nat) :
    InS ((2^18)^k * y) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm ((2^18)^k), Nat.mul_assoc]
    exact landing_section_mem ih

/-- Any target in S has an explicit sequence of k successive incoming
returns, each of shortcut length exactly 18. -/
theorem landing_section_pow {y : Nat} (hy : InS y) {i k : Nat} (le : i ≤ k) :
    orbit landing i ((2^18)^k * y) = (2^18)^(k-i) * y ∧
    landingTime ((2^18)^k * y) i = 18*i := by
  induction i generalizing k with
  | zero => simp [orbit, landingTime]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      have mem := landing_section_pow_mem hy k
      obtain ⟨state,time⟩ := ih (Nat.le_of_succ_le_succ le)
      rw [Nat.pow_succ (2^18) k, Nat.mul_comm ((2^18)^k), Nat.mul_assoc,
        orbit, landingTime, landing_section mem, landing_gap18 mem,
        Nat.succ_sub_succ, state, time]
      omega

/-- Every positive number of landing steps occurs as a first hitting
time of one, even if we restrict the starting point to S. -/
theorem landing_stopping_times (k : Nat) :
    let x := (2^18)^k * 20
    InS x ∧ orbit landing (k+1) x = 1 ∧
      (∀ i, i < k+1 → orbit landing i x ≠ 1) ∧
      landingTime x (k+1) = 18*k + 6 := by
  have mem : InS 20 := by decide
  obtain ⟨state,time⟩ := landing_section_pow mem (Nat.le_refl k)
  rw [Nat.sub_self,Nat.pow_zero,Nat.one_mul] at state
  refine ⟨landing_section_pow_mem mem k, ?_, ?_, ?_⟩
  · rw [orbit_succ,state,landing_twenty]
  · intro i hi
    rw [(landing_section_pow mem (show i ≤ k by omega)).1]
    have pos : 0 < (2^18)^(k-i) := Nat.pow_pos (by decide)
    omega
  · rw [landingTime_add _ k 1,state,time,show landingTime 20 1 = 6 by decide]

end Collatz
