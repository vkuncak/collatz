import Collatz.NewStates
import Collatz.AboveBand
import Collatz.ClockLimits

/-!
# A first-arrival test for a whole bit length

Use the ordinary shortcut $T$ with the cutoff $N=2^k$.
At time zero all the small numbers are already present.
Which of them could contribute a **new** value at step one?
Only starts from the top band $[N/2,N)$, since a step at
most doubles the input. Every later winner is also a winner
at step one (`FirstRows.First.prefix`). So we can use the
full table below $N$, including zero, to study the extremes
of the original band. In fact each winning positive-time
prefix stays at least $N$ after the start.

At one time the number of first arrivals might fall from
two to one. That leaves open whether the last row too will
eventually be deleted. If the number ever reaches zero,
every future value is already present. This certifies
boundedness, allowing any eventual cycle.
-/

namespace Collatz.FirstRows

open WordGrowth BandRecord WordComparison FallClock

variable {k x t : Nat}

theorem First.band (h : First T (2^k) t x) (p : 0<t) : bits k x := by
  have a := (h.prefix p).outside (by decide : 0 < 1)
  change 2^k ≤ T x at a
  have b := h.1
  by_cases e : k=0
  · subst k; simp at b; subst x; contradiction
  have eq : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k=k-1+1 by omega,Nat.pow_succ]
  refine ⟨?_,b⟩
  unfold T at a
  split at a <;> omega

theorem First.above (h : First T (2^k) t x) : Above k t x :=
  fun _ le p => (h.prefix le).outside p

theorem First.simple (h : First T (2^k) t x) : Simple (t+1) x := by
  intro i j l u e
  have := (h.prefix (by omega : i ≤ t)).unique (h.prefix (by omega : j ≤ t)) e
  omega

theorem width_bound (hk : 0<k) (le : k ≤ t) :
    width T (2^k) t ≤ (survivors k).length := by
  apply (unique_rows _ _ _).length_le_of_subset
  intro x m
  have h := (mem_rows.mp m).prefix le
  exact (mem_survivors hk).mpr ⟨h.band hk,h.above⟩

theorem band_rate (k : Nat) :
    Rate T (2^k) 0 ↔ BoundedBand k := by
  rw [rate_zero]
  constructor
  · intro h
    rcases bounded_or_escaping k with b|⟨x,sx,g⟩
    · exact b
    exact False.elim (h _ sx.2 g)
  rintro ⟨B,b⟩ x hx a
  obtain ⟨y,p,_⟩ := representative hx a
  have sy := (p 1).band (by decide)
  obtain ⟨n,g⟩ := p.escapes B
  exact Nat.not_lt_of_ge (b y sy n) (g _ (Nat.le_refl _))

theorem band_flat (k : Nat) :
    (∃ t, volume T (2^k) (t+1) = volume T (2^k) t) ↔ BoundedBand k :=
  (flat_iff _ _).trans (band_rate k)

/-!
## Reading height from the same table

The largest state seen by time $t$ equals $R(k,t)$
(`WordComparison.runningMax`). Thus any upper bound on
height is also a bound on the number of distinct states.
Time zero contributes $2^k$ of them. At any later time
every row that is still winning contributed one new value
at **each** preceding positive time. These values are
all distinct.
-/

theorem maximum_iff {b : Nat} (hk : 0<k) (t : Nat) :
    runningMax k t ≤ b ↔ ∀ y, y ∈ seen T (2^k) t → y ≤ b := by
  constructor
  · intro l y hy
    obtain ⟨i,g,h⟩ := mem_seen.mp hy
    obtain ⟨z,m,rfl⟩ := mem_layer.mp h
    have a := Nat.le_trans ((running_spec hk t).2 i g) l
    by_cases e : i=0
    · subst i
      have q := before_cut hk (Nat.zero_le _)
      simp at q
      have := m.1
      change z ≤ b
      omega
    exact Nat.le_trans ((maximum hk i).2 z (m.band (by omega))) a
  intro all
  obtain ⟨i,z,g,_,sz,w,h⟩ := record_spec hk t
  rw [← h,← w]
  exact all _ (all_seen.mpr ⟨z,i,sz.2,g,rfl⟩)

theorem initial_volume (N : Nat) : volume T N 0 = N := by
  have q : rows T N 0=List.range N := by
    apply List.filter_eq_self.mpr
    intro x h
    exact decide_eq_true (initial (List.mem_range.mp h) T)
  simp [volume,seen,layer,q]

theorem volume_lower (N t : Nat) : N+t*width T N t ≤ volume T N t := by
  induction t with
  | zero => simp [initial_volume]
  | succ t ih =>
    have a := Nat.mul_le_mul_left t (width_anti T N (by omega : t ≤ t+1))
    rw [increment,Nat.succ_mul]
    omega

theorem volume_upper (hk : 0<k) (t : Nat) :
    volume T (2^k) t ≤ runningMax k t+1 := by
  have h := (maximum_iff hk t).mp (Nat.le_refl _)
  have a : seen T (2^k) t ⊆ List.range (runningMax k t+1) :=
    fun _ m => List.mem_range.mpr (Nat.lt_succ_of_le (h _ m))
  simpa [volume] using (unique_seen _ _ _).length_le_of_subset a

theorem width_height (hk : 0<k) (t : Nat) :
    2^k + t*width T (2^k) t ≤ runningMax k t+1 :=
  Nat.le_trans (volume_lower _ _) (volume_upper hk _)

end Collatz.FirstRows
