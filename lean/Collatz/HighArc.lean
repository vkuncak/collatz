import Collatz.BandRecord

/-!
# Arbitrarily many falls on a record walk

The last allowance charged the same small amount for each fall.
To get rid of the limit on their number, remember something
different about the first path to a height. The path never
repeats a state. Otherwise we could remove a loop.

An earlier estimate on [competition between inverse paths](https://github.com/vkuncak/collatz/blob/38305f52dd247fde3037661d952021aad1d84ec5/research_directions/inverse-competition-2026-12-13/CORRECTION.md)
bounds the **whole** correction on a path of distinct inputs
at least $2^{71}$ by a factor of $10/9$. We state the integer
inequality as an explicit hypothesis (`BandRecord.ArcBound`).
The written proof counts how few different states one trajectory
can visit in each size range. Its numerical calculation is outside
this Lean file.

With $k\ge71$ all inputs after the first on a record path
satisfy the size requirement. We pay separately for the first
step. With $h$ odd inputs the resulting comparison is
$$
       8\cdot 2^t T^t(x) < 9\cdot 3^h x .
$$
The factor $9/8$ gives us exactly enough room to apply the
two-time argument again. The hypothesis refers to sizes **on
this path**. No verification of convergence up to $2^{71}$
is needed.
-/

namespace Collatz.BandRecord

open WordGrowth FallClock

/-- The input values before the endpoint are distinct. -/
def Simple (t x : Nat) : Prop :=
  ∀ i j, i < j → j < t → walk i x ≠ walk j x

/-- Bound the total correction on one simple arc. Repeated laps are excluded. -/
def ArcBound (N : Nat) : Prop :=
  ∀ x t, (∀ i, i < t → N ≤ walk i x) → Simple t x →
    9*(2^t*walk t x) ≤ 10*(3^oddCount t x*x)

/-- What we need on the winning paths, with a little slack for the first step. -/
def RecordBound (k : Nat) : Prop :=
  ∀ t x, Fresh k t → bits k x → walk t x = M k t →
    8*(2^t*walk t x) < 9*(3^oddCount t x*x)

theorem simple {k t x : Nat} (hk : 0 < k) (record : Fresh k t)
    (size : bits k x) (win : walk t x = M k t) : Simple (t+1) x := by
  intro i j lt le eq
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ t)
  have h : walk (i+u) x = walk t x := by
    rw [e,walk,orbit_add,orbit_add T j,show orbit T i x = orbit T j x from eq]
  have pre := record (i+u) (by omega)
  have := (maximum hk (i+u)).2 x size
  omega

theorem record_bound {k N : Nat} (hk : 6 ≤ k) (low : N ≤ 2^k)
    (arc : ArcBound N) : RecordBound k := by
  intro t x recd size win
  have p : 0 < k := by omega
  have hi : 32 ≤ x := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k-1 by omega)) size.1
  cases t with
  | zero => simp [walk,orbit,oddCount]; omega
  | succ t =>
    have sp := simple p recd size win
    have top := outside p recd size win
    have e := arc (T x) t
      (fun i lt => Nat.le_trans low (top (i+1) (by omega) (by omega)))
      (fun i j ij jt => sp (i+1) (j+1) (by omega) (by omega))
    have first := top 1 (by omega) (by omega)
    change 2^k ≤ T x at first
    have lo := size.2
    have one : x%2=1 ∧ 160*T x < 243*x := by
      unfold T at first ⊢
      split at first <;> split <;> omega
    have h := Nat.mul_lt_mul_of_pos_left one.2 (Nat.pow_pos (by decide : 0<3)
      (n:=oddCount t (T x)))
    rw [Nat.mul_left_comm, Nat.mul_left_comm _ 243] at h
    rw [Nat.pow_succ', Nat.mul_assoc 2, oddCount, one.1, Nat.pow_add, Nat.pow_one,
      Nat.mul_assoc 3, show walk (t+1) x = walk t (T x) by rfl]
    omega

/-!
## Minimum fall count on a record

Take a winning start and any rival with fewer falls at this time.
The rival has at least one more rise, a factor of at least three.
The range of starts costs a factor of two, and the correction
costs a factor below $9/8$. Their product is still below three.
So there is no such rival. The fall count of each winner is
the minimum in the column (`BandRecord.fewest`).
-/

theorem fewest {k t x z : Nat} (hk : 0 < k) (cap : RecordBound k)
    (record : Fresh k t) (size : bits k x) (win : walk t x = M k t)
    (sz : bits k z) : falls t x ≤ falls t z := by
  apply Nat.le_of_not_gt
  intro bad
  have a := split_count t x
  have b := split_count t z
  have c := cap t x record size win
  have e := (maximum hk t).2 _ sz
  rw [← win] at e
  have rise := Nat.pow_le_pow_right (by decide : 0<3)
    (show oddCount t x+1 ≤ oddCount t z by omega)
  have low := Nat.le_trans (Nat.mul_le_mul_right z rise)
    (Nat.le_trans (TwoSided.backward t z) (Nat.mul_le_mul_left (2^t) e))
  rw [Nat.pow_succ',Nat.mul_assoc] at low
  have half : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
  have := size.2
  have := sz.1
  have h := Nat.mul_lt_mul_of_pos_left (show x < 2*z by omega)
    (Nat.pow_pos (by decide : 0<3) (n:=oddCount t x))
  rw [Nat.mul_left_comm] at h
  omega

theorem all_budgets {k t x : Nat} (hk : 0 < k) (cap : RecordBound k)
    (record : Fresh k t) (size : bits k x) (win : walk t x = M k t) (b : Nat) :
    falls t x ≤ b ↔ t ≤ latest k b := by
  rw [latest_iff hk]
  constructor
  · exact fun h => ⟨x,size,h⟩
  · rintro ⟨z,sz,h⟩
    exact Nat.le_trans (fewest hk cap record size win sz) h

theorem aligned_all {k N : Nat} (hk : 6 ≤ k) (low : N ≤ 2^k)
    (arc : ArcBound N) (b : Nat) : Aligned k b :=
  fun _ _ new size win => all_budgets (by omega) (record_bound hk low arc) new size win b

theorem simultaneous_all {k N b B : Nat} (hk : 6 ≤ k) (low : N ≤ 2^k)
    (arc : ArcBound N) (reach : B ≤ peakMax k b)
    (least : ∀ j, j < b → peakMax k j < B) :
    ∃ t, t ≤ latest k b ∧ B ≤ M k t ∧ (∀ i, i < t → M k i < B) ∧
      ∀ x, bits k x → walk t x = M k t → falls t x = b :=
  (aligned_all hk low arc b).simultaneous (by omega) reach least

private theorem two_later {t u x z : Nat} (same : falls t x = falls u z)
    (extra : t+2 ≤ u) (beats : walk u z ≤ walk t x) :
    9*(3^oddCount t x*z) ≤ 4*(2^t*walk t x) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le extra
  have a := split_count t x
  have b := split_count (t+2+d) z
  have e := Nat.le_trans (TwoSided.backward (t+2+d) z) (Nat.mul_le_mul_left _ beats)
  rw [show oddCount (t+2+d) z = d+(2+oddCount t x) by omega,
      show 2^(t+2+d)=2^(d+(2+t)) by congr 1; omega, Nat.pow_add, Nat.pow_add 3 2,
      Nat.pow_add, Nat.pow_add 2 2, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_assoc (2^d), Nat.mul_assoc (2^2)] at e
  have g := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ g) e) (Nat.two_pow_pos _)

/-!
## The time of a new peak with no limit on the fall count

If $P_b(k)$ beats all earlier peak columns, let $t$ be the very
first time this height is attained. Every winner at time $t$
has exactly $b$ falls. A path using the full possible time $S_b$
with the same count cannot gain two extra rises over that winner.
The factor $9/4$ would cover both the band ratio and the correction.
Thus $t=S_b$ or $t=S_b-1$ (`BandRecord.first_peak`). All peak
times attaining $P_b$ are at least that early time and at most $S_b$.

This extension requires a new **peak** record. The earlier theorem
(`FallClock.two_times`) needs no such condition in its range.
-/

theorem first_peak {k b : Nat} (hk : 0 < k) (cap : RecordBound k)
    (high : ∀ j, j < b → peakMax k j < peakMax k b) :
    ∃ t, (t = latest k b ∨ t+1 = latest k b) ∧ M k t = peakMax k b ∧
      ∀ i, i < t → M k i < peakMax k b := by
  have ok : Aligned k b := fun _ _ a s h => all_budgets hk cap a s h _
  obtain ⟨t,le,hit,early,all⟩ := ok.simultaneous hk (Nat.le_refl _) high
  obtain ⟨x,sx,w⟩ := (maximum hk t).1
  have fx := all _ sx w.symm
  have val := (peak_spec hk b).2 x _ sx fx
  refine ⟨t,?_,by omega,early⟩
  obtain ⟨z,sz,u⟩ := (latest_spec hk b).1
  have fz := (at_peak z b).1
  by_cases d : t+2 ≤ lastTime z b
  · have v := (peak_spec hk _).2 _ _ sz fz
    have low := two_later (fx.trans fz.symm) d (by omega)
    have h := cap t x (fun i l => Nat.lt_of_lt_of_le (early i l) hit) sx w.symm
    have half : 2^k = 2^(k-1)*2 := by
      conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
    have := sx.2
    have := sz.1
    have g := Nat.mul_lt_mul_of_pos_left (show x < 2*z by omega)
      (Nat.pow_pos (by decide : 0<3) (n:=oddCount t x))
    rw [Nat.mul_left_comm] at g
    omega
  · omega

end Collatz.BandRecord
