import Collatz.FallClock

/-!
# What should we maximize after a fixed number of falls?

Use the same $k$-bit starts as for $M(k,t)$ (`WordGrowth.bits`).
Now compare $D^n(x)$ after exactly $n$ **complete ticks** of the
previous map (`FallClock.step`). Call the maximum $M_D(k,n)$
(`FallClock.dMax`). Each endpoint is exactly half the height
immediately before its last fall. Thus there is no need to lose
the high points when we compress the walk.

Number the falls starting at one. With $b$ falls already used,
the last time before the next fall is $s_b(x)=\tau_{b+1}(x)-1$
(`FallClock.lastTime`). Compare two columns of numbers,
$$
 S_b(k)=\max_x s_b(x),\qquad
 P_b(k)=2M_D(k,b+1)=\max_x T^{s_b(x)}(x).
$$
One measures the latest time (`FallClock.latest`), the other the
greatest height (`FallClock.peakMax`). We call the state just
before any fall a peak, even if two falls are consecutive.

For example, with five bits, $S_0=5$ and $P_0=242$. At the next
peak $S_1=8$ and $P_1=242$. The same height now takes three
more steps. We will see a case in which the largest and latest
peaks in a **single** column belong to different starts.
-/

namespace Collatz.FallClock

open WordGrowth

/-- The maximum after exactly $n$ ticks. -/
def dMax (k n : Nat) := bandMax k (orbit step n)

/-- Time just before fall number $b+1$. -/
def lastTime (x b : Nat) := time x (b+1) - 1

/-- Largest shortcut time achievable within a budget of $b$ falls. -/
def latest (k b : Nat) := bandMax k (fun x => lastTime x b)

/-- Largest value seen when exactly $b$ falls have already occurred. -/
def peakMax (k b : Nat) := 2 * dMax k (b+1)

theorem time_eq (x b : Nat) : time x (b+1) = lastTime x b + 1 := by
  unfold lastTime
  rw [time_succ,cost]
  omega

theorem last_iff (x t b : Nat) : t ≤ lastTime x b ↔ falls t x ≤ b := by
  rw [at_most,time_eq]
  omega

theorem at_peak (x b : Nat) :
    falls (lastTime x b) x = b ∧
    walk (lastTime x b) x = 2 * orbit step (b+1) x := by
  have lo := (last_iff x (lastTime x b) b).mp (Nat.le_refl _)
  obtain ⟨v,h⟩ := sample x (b+1)
  rw [time_eq,falls_add] at h
  rw [time_eq,show walk (lastTime x b + 1) x = T (walk (lastTime x b) x)
    from orbit_succ _ _ _,T] at v
  simp only [falls,oddCount] at h
  unfold falls at lo ⊢
  split at v <;> omega

/-- Between the preceding fall and the next peak all steps rise. -/
theorem to_peak {x b t : Nat} (h : falls t x = b) :
    t ≤ lastTime x b ∧ walk t x ≤ walk (lastTime x b) x := by
  have le := (last_iff x t b).mpr (Nat.le_of_eq h)
  refine ⟨le,?_⟩
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le le
  have c := (at_peak x b).1
  rw [e,falls_add,h] at c
  have rise := (PeakTail.climb ((no_falls r (walk t x)).mp (by omega))).1
  rw [e,show walk (t+r) x = walk r (walk t x) from orbit_add _ _ _ _]
  suffices ∀ i, i ≤ r → walk t x ≤ walk i (walk t x) from this r (Nat.le_refl _)
  intro i
  induction i with
  | zero => exact fun _ => Nat.le_refl _
  | succ i ih =>
    intro hi
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (rise i hi))

theorem latest_spec {k : Nat} (hk : 0 < k) (b : Nat) :
    (∃ x, bits k x ∧ latest k b = lastTime x b) ∧
    ∀ x, bits k x → lastTime x b ≤ latest k b := band_spec hk _

theorem peak_spec {k : Nat} (hk : 0 < k) (b : Nat) :
    (∃ x, bits k x ∧ peakMax k b = walk (lastTime x b) x) ∧
    ∀ x t, bits k x → falls t x = b → walk t x ≤ peakMax k b := by
  obtain ⟨⟨x,s,h⟩,all⟩ := band_spec hk (orbit step (b+1))
  refine ⟨⟨x,s,?_⟩,?_⟩
  · rw [(at_peak x b).2,peakMax,dMax,h]
  intro z t sz e
  refine Nat.le_trans (to_peak e).2 ?_
  rw [(at_peak z b).2]
  exact Nat.mul_le_mul_left 2 (all z sz)

/-!
## Recovering both earlier questions

A column $t$ has some start with at most $b$ falls if and only if
$t\le S_b(k)$ (`FallClock.latest_iff`). For $b+2\le k$, crossing the
old height target at $t=k+3b$ is precisely the comparison
$S_b(k)\ge k+3b$ (`FallClock.target_iff_latest`).

If time is unlimited we can instead read all the $P_b(k)$ columns.
Every ordinary endpoint can only rise up to the next peak on its
own row (`FallClock.to_peak`). Every peak is an ordinary endpoint.
So $\sup_t M(k,t)=\sup_b P_b(k)$, allowing infinity. Lean states
this one cutoff at a time (`FallClock.excursion_iff_peaks`).
-/

theorem latest_iff {k : Nat} (hk : 0 < k) (b t : Nat) :
    t ≤ latest k b ↔ ∃ x, bits k x ∧ falls t x ≤ b := by
  obtain ⟨⟨x,s,h⟩,all⟩ := latest_spec hk b
  constructor
  · intro e
    exact ⟨x,s,(last_iff x _ _).mp (h ▸ e)⟩
  · rintro ⟨y,sy,c⟩
    exact Nat.le_trans ((last_iff y _ _).mpr c) (all y sy)

theorem target_iff_latest {k b : Nat} (room : b+2 ≤ k) :
    3^k*9^b ≤ 2*8^b*M k (k+3*b) ↔ k+3*b ≤ latest k b := by
  rw [maximum_iff room,latest_iff (show 0 < k by omega)]
  simp only [score_iff]

theorem excursion_iff_peaks {k : Nat} (hk : 0 < k) (B : Nat) :
    (∃ t, B ≤ M k t) ↔ ∃ b, B ≤ peakMax k b := by
  rw [WordGrowth.excursion_iff hk]
  constructor
  · rintro ⟨x,s,t,h⟩
    exact ⟨falls t x,Nat.le_trans h ((peak_spec hk _).2 x t s rfl)⟩
  · rintro ⟨b,h⟩
    obtain ⟨x,s,e⟩ := (peak_spec hk b).1
    exact ⟨x,s,lastTime x b,e ▸ h⟩

theorem five_bits :
    latest 5 0 = 5 ∧ peakMax 5 0 = 242 ∧ latest 5 1 = 8 ∧
    peakMax 5 1 = 242 ∧ dMax 5 2 = 121 := by
  decide +kernel

end Collatz.FallClock
