import Collatz.ArcBudget

/-!
# How high by a given time?

Suppose we keep only a table of **times**. For each $j$, it
tells us the latest time $S_j(k)$ we can reach with at most
$j$ falls (`FallClock.latest`). Can we estimate the largest
**value** that any $k$-bit start can reach by time $u$?

For each $0\le j\le u$ stop at
$s=\min\{u,S_j(k)\}$ (`BandRecord.cutTime`). Pretend that we
started at $2^k$, made $s-j$ rises and $j$ falls, and omitted
the added ones. This gives the estimate
$$
                  E_j=2^k\,3^{s-j}/2^s .
$$
The latest time is at least $j$ since a step costs at most
one fall. So $s-j$ is nonnegative. Take the best of these
estimates. For $k\ge500$ the answer is between half this
estimate and $9/8$ of it, at **every** deadline $u$.
The ratio between the upper and lower bounds is $9/4$.

The lower bound works for every positive $k$. Some start
can get to $s$ with at most $j$ falls. The added ones only
help, and the start is at least $2^{k-1}$. The Lean statement
(`BandRecord.time_lower`) clears denominators.
-/

namespace Collatz.BandRecord

open WordGrowth FallClock

/-- Deadline or the latest time allowed by the fall budget, whichever comes first. -/
def cutTime (k u j : Nat) : Nat := min u (latest k j)

theorem enough_time {k : Nat} (hk : 0 < k) (j : Nat) : j ≤ latest k j := by
  obtain ⟨x,sx,e⟩ := (latest_spec hk j).1
  have := (at_peak x j).1
  have := split_count (lastTime x j) x
  omega

theorem time_lower {k : Nat} (hk : 0 < k) (j s : Nat) (le : s ≤ latest k j) :
    3^(s-j)*2^(k-1) ≤ 2^s*M k s := by
  obtain ⟨x,sx,h⟩ := (latest_iff hk j s).mp le
  have := split_count s x
  have p := Nat.pow_le_pow_right (by decide : 0 < 3) (show s-j ≤ oddCount s x by omega)
  exact Nat.le_trans (Nat.mul_le_mul p sx.1) (Nat.le_trans (TwoSided.backward s x)
    (Nat.mul_le_mul_left _ ((maximum hk _).2 _ sx)))

/-!
## Why the upper bound also works

The added ones could be a problem on a walk that goes low
or repeats a loop. Instead, for any height observed by the
deadline, look at the **first** column reaching or beating it.
The new winner stays high and has no repeats. The correction
bound (`BandRecord.RecordBound`) applies. If it used $j$ falls,
we can increase its time to $s$ in the estimate, since each
extra rise multiplies the estimate by $3/2$.

This does not presume that the same start can make these extra
rises. It is the existence of **some** witness at $s$ that
gives the lower bound.
-/

theorem later {k t s x j : Nat} (cap : RecordBound k) (record : Fresh k t)
    (size : bits k x) (win : walk t x = M k t) (count : falls t x = j)
    (le : t ≤ s) : 8*(2^s*M k t) < 9*(3^(s-j)*2^k) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have a := split_count t x
  have main := cap t x record size win
  rw [win] at main
  have larger := Nat.mul_le_mul_left (3^oddCount t x) (Nat.le_of_lt size.2)
  have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le main
    (Nat.mul_le_mul_left 9 larger)) (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm, Nat.mul_left_comm (2^d) 9] at h
  have p := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  rw [show t+d-j = d+oddCount t x by omega, Nat.add_comm t, Nat.pow_add, Nat.pow_add,
      Nat.mul_assoc (2^d), Nat.mul_assoc (3^d)]
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p))

theorem time_upper {k t u : Nat} (hk : 0 < k) (cap : RecordBound k) (le : t ≤ u) :
    ∃ j, j ≤ u ∧ 8*(2^cutTime k u j*M k t) < 9*(3^(cutTime k u j-j)*2^k) := by
  obtain ⟨i,lt,hi,prior⟩ := first_hit (Nat.le_refl (M k t))
  have new : Fresh k i := fun r l => Nat.lt_of_lt_of_le (prior r l) hi
  obtain ⟨x,sx,w⟩ := (maximum hk i).1
  have last := (latest_iff hk (falls i x) i).mpr ⟨x,sx,Nat.le_refl _⟩
  have := split_count i x
  refine ⟨falls i x,by omega,?_⟩
  have e : i ≤ cutTime k u (falls i x) := Nat.le_min.mpr ⟨by omega,last⟩
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi))
    (later cap new sx w.symm rfl e)

theorem time_envelope {k : Nat} (hk : 500 ≤ k) (u : Nat) :
    (∀ j, j ≤ u → 3^(cutTime k u j-j)*2^(k-1) ≤ 2^cutTime k u j*M k (cutTime k u j)) ∧
    (∀ t, t ≤ u → ∃ j, j ≤ u ∧
      8*(2^cutTime k u j*M k t) < 9*(3^(cutTime k u j-j)*2^k)) :=
  ⟨fun j _ => time_lower (by omega) j _ (Nat.min_le_right _ _),
    fun _ => time_upper (by omega) (record_bound (by omega)
      (Nat.pow_le_pow_right (by decide) hk) arc_at_500)⟩

/-!
## Removing the deadline

At $u=S_b(k)$ the table can be cut off at $j=b$. The
first column reaching any given height has a winner using at most
$b$ falls (`BandRecord.all_budgets`). For each $j\le b$ the
whole time $S_j(k)$ is available.

Write $\rho=\log_{3/2}3$. The estimate for row $j$ becomes
$$
             3^k (3/2)^{S_j(k)-k-\rho j}.
$$
So look for large values of the **time surplus**
$S_j(k)-k-\rho j$. One extra step multiplies the estimate by
$3/2$, and adding one to the fall budget at fixed time divides
it by three. The point of this expression is that it allows
arbitrary budgets and takes only times as inputs.
-/

theorem latest_mono {k i j : Nat} (hk : 0 < k) (h : i ≤ j) :
    latest k i ≤ latest k j := by
  obtain ⟨x,sx,e⟩ := (latest_spec hk i).1
  rw [e]
  exact (latest_iff hk _ _).mpr ⟨x,sx,Nat.le_trans (Nat.le_of_eq (at_peak x i).1) h⟩

theorem by_budget {k : Nat} (hk : 0 < k) (cap : RecordBound k) (b : Nat) :
    (∀ j, j ≤ b → latest k j ≤ latest k b ∧
      3^(latest k j-j)*2^(k-1) ≤ 2^latest k j*M k (latest k j)) ∧
    (∀ t, t ≤ latest k b → ∃ j, j ≤ b ∧
      8*(2^latest k j*M k t) < 9*(3^(latest k j-j)*2^k)) := by
  refine ⟨fun j h => ⟨latest_mono hk h,time_lower hk _ _ (Nat.le_refl _)⟩, ?_⟩
  intro t le
  obtain ⟨i,lt,hi,prior⟩ := first_hit (Nat.le_refl (M k t))
  have new : Fresh k i := fun r l => Nat.lt_of_lt_of_le (prior r l) hi
  obtain ⟨x,sx,w⟩ := (maximum hk i).1
  have last := (latest_iff hk (falls i x) i).mpr ⟨x,sx,Nat.le_refl _⟩
  exact ⟨_, (all_budgets hk cap new sx w.symm b).mpr (by omega),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi))
      (later cap new sx w.symm rfl last)⟩

theorem record_bound_500 {k : Nat} (hk : 500 ≤ k) : RecordBound k :=
  record_bound (by omega) (Nat.pow_le_pow_right (by decide) hk) arc_at_500

end Collatz.BandRecord
