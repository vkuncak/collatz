import Collatz.ClockMaximum

/-!
# Can we look only at the longest walk?

Suppose that $b+3\le k$. In the previous section we found
the last shortcut time $S_b(k)$ possible with $b$ falls. Here
is a restriction on **all** the highest peaks with that count.
Each occurs at one of just two times,
$$
                       S_b(k)-1,\qquad S_b(k).
$$
This is the two-time rule (`FallClock.two_times`). It only asks
for the number of falls. They may occur anywhere.

Why two? Fix the number of falls and lengthen the walk by two.
The multiplier gains $(3/2)^2=9/4$. The starting band costs
a factor less than two. By the earlier estimate
(`WordGrowth.envelope`), the additive terms cost at most $2^b$
in units of the start. But $2^b\le2^k/8$. Even the smallest
possible start on the longer path beats the shorter path.
One extra step would buy only $3/2$.

For nine bits and three falls the last time is 15. The start
283 reaches 4616 then, the highest peak at that time with three
falls. Yet the start 511 already reached 5536 at step 14.
We will also compare two clocks when the height is a new record.
-/

namespace Collatz.FallClock

open WordGrowth

/-- At equal fall counts, an advantage of at least $q$ steps
has to be offset by a corresponding difference in starts. -/
theorem delayed {x z t u b q : Nat} (fx : falls t x = b) (fz : falls u z = b)
    (delay : t+q ≤ u) (win : walk u z ≤ walk t x) :
    3^q * z < 2^q * (x+2^b) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le delay
  have hx := split_count t x
  have hz := split_count (t+q+r) z
  have l := TwoSided.backward (t+q+r) z
  have v := envelope t x
  rw [fx] at v
  rw [show oddCount (t+q+r) z = (q+r)+oddCount t x by omega, Nat.pow_add,
      show 2^(t+q+r)=2^(q+r)*2^t by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mul_assoc (2^(q+r))] at l
  have a := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le win) (Nat.two_pow_pos t))
    (Nat.two_pow_pos (q+r))
  have e := Nat.lt_of_le_of_lt l (Nat.lt_of_lt_of_le a (Nat.mul_le_mul_left _ v))
  rw [Nat.mul_right_comm, Nat.mul_comm _ (3^oddCount t x),
      Nat.mul_left_comm (2^(q+r))] at e
  have l' := Nat.lt_of_mul_lt_mul_left e
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_right_comm, Nat.mul_right_comm (2^q)] at l'
  have cmp := Nat.mul_le_mul_left (2^q*(x+2^b)) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) r)
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le l' cmp)

theorem two_times {k b x : Nat} (room : b+3 ≤ k) (size : bits k x)
    (win : walk (lastTime x b) x = peakMax k b) :
    lastTime x b = latest k b ∨ lastTime x b + 1 = latest k b := by
  have hk : 0 < k := by omega
  obtain ⟨⟨z,sz,s⟩,all⟩ := latest_spec hk b
  have le := all x size
  by_cases late : lastTime x b + 2 ≤ lastTime z b
  · have lose := (peak_spec hk b).2 z _ sz (at_peak z b).1
    rw [← win] at lose
    have bad := delayed (at_peak x b).1 (at_peak z b).1 late lose
    have cap := Nat.pow_le_pow_right (by decide : 0 < 2) room
    rw [Nat.pow_add] at cap
    have half : 2^k = 2^(k-1)*2 := by
      conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
    have := sz.1
    have := size.2
    omega
  · omega

/-!
## Which part of the old table has been searched?

In a column $t\le S_b(k)$ at least one start can finish with
at most $b$ falls. All winners then have at most $b$ falls by
the height test (`WordGrowth.budget_iff`). Following one of them
to its next peak only increases the value. Conversely, all
peaks through count $b$ occur by time $S_b(k)$. Hence when
$b+2\le k$ we have
$$
             \max_{t\le S_b(k)} M(k,t)
             =\max_{j\le b} P_j(k).
$$
This compares **running** maxima (`FallClock.rectangle`).
It does not identify the two last columns.

If $P_b(k)$ beats all previous peak columns, then at any time
$t$ when the winning peak occurs we also have $M(k,t)=P_b(k)$
(`FallClock.record_column`). For $b+3\le k$ the preceding proof
locates that column among the last two.
-/

theorem winning_budget {k b t x : Nat} (room : b+2 ≤ k) (early : t ≤ latest k b)
    (size : bits k x) (win : walk t x = M k t) : falls t x ≤ b := by
  have hk : 0 < k := by omega
  obtain ⟨z,sz,hz⟩ := (latest_iff hk b t).mp early
  rw [budget_iff size room,win]
  exact Nat.le_trans ((budget_iff sz room t).mp hz)
    (Nat.mul_le_mul_left _ ((maximum hk t).2 z sz))

theorem rectangle {k b : Nat} (room : b+2 ≤ k) (B : Nat) :
    (∃ t, t ≤ latest k b ∧ B ≤ M k t) ↔ ∃ j, j ≤ b ∧ B ≤ peakMax k j := by
  have hk : 0 < k := by omega
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨x,size,e⟩ := (maximum hk t).1
    exact ⟨_,winning_budget room ht size e.symm,
      Nat.le_trans (show B ≤ walk t x by omega) ((peak_spec hk _).2 x t size rfl)⟩
  · rintro ⟨j,hj,h⟩
    obtain ⟨x,size,e⟩ := (peak_spec hk j).1
    have before := (latest_iff hk b (lastTime x j)).mpr ⟨x,size,by rw [(at_peak x j).1]; exact hj⟩
    exact ⟨_,before,Nat.le_trans (show B ≤ walk (lastTime x j) x by omega)
      ((maximum hk _).2 x size)⟩

theorem record_column {k b x : Nat} (room : b+2 ≤ k)
    (record : ∀ j, j < b → peakMax k j < peakMax k b)
    (size : bits k x) (win : walk (lastTime x b) x = peakMax k b) :
    M k (lastTime x b) = peakMax k b := by
  have hk : 0 < k := by omega
  have le := (latest_spec hk b).2 x size
  have reach := (maximum hk (lastTime x b)).2 x size
  obtain ⟨j,hj,h⟩ := (rectangle room _).mp ⟨_,le,Nat.le_refl _⟩
  rcases Nat.eq_or_lt_of_le hj with e|lt
  · rw [e] at h
    omega
  · have := record j lt
    omega

/-- The final time with budget $b$ always uses the full budget
on a winning walk. -/
theorem latest_column {k b : Nat} (room : b+2 ≤ k) :
    M k (latest k b) ≤ peakMax k b := by
  have hk : 0 < k := by omega
  obtain ⟨x,size,e⟩ := (maximum hk (latest k b)).1
  have h := winning_budget room (Nat.le_refl _) size e.symm
  have same := Nat.le_antisymm ((latest_spec hk b).2 x size)
    ((last_iff x _ b).mpr h)
  rw [e,← same]
  exact (peak_spec hk b).2 _ _ size (at_peak x b).1

/-- If the two last times both require all $b$ falls, just compare
the old maximum at these two times. -/
theorem two_columns {k b : Nat} (more : b+1+3 ≤ k)
    (gap : latest k b + 2 ≤ latest k (b+1)) :
    peakMax k (b+1) =
      max (M k (latest k (b+1)-1)) (M k (latest k (b+1))) := by
  have hk : 0 < k := by omega
  have room : b+1+2 ≤ k := by omega
  obtain ⟨x,size,e⟩ := (peak_spec hk (b+1)).1
  apply Nat.le_antisymm
  · have le := (maximum hk (lastTime x (b+1))).2 x size
    rw [e]
    rcases two_times more size e.symm with eq | eq
    · rw [eq] at le ⊢
      exact Nat.le_trans le (Nat.le_max_right _ _)
    · rw [show lastTime x (b+1)=latest k (b+1)-1 by omega] at le ⊢
      exact Nat.le_trans le (Nat.le_max_left _ _)
  apply Nat.max_le.mpr
  refine ⟨?_,latest_column room⟩
  obtain ⟨y,sy,ey⟩ := (maximum hk (latest k (b+1)-1)).1
  have c := winning_budget (b:=b+1) room (by omega) sy ey.symm
  have gt : b < falls (latest k (b+1)-1) y := by
    apply Nat.lt_of_not_ge
    intro bad
    have := (latest_iff hk _ _).mpr ⟨y,sy,bad⟩
    omega
  rw [ey]
  exact (peak_spec hk _).2 y _ sy (by omega)

/-!
## When does that give a formula for the peak?

If $S_b(k)\ge S_{b-1}(k)+2$ and $1\le b\le k-3$, both
final times require at least $b$ falls. Their maxima use exactly
that many. Thus (`FallClock.two_columns`)
$$
 P_b(k)=\max\{M(k,S_b(k)-1), M(k,S_b(k))\}.
$$
Here is the example from the start of the section. The kernel
checks a single nine-bit band. We do not need a conjecture
about the behavior of long walks.
-/

set_option maxHeartbeats 800000 in
theorem nine_bits :
    latest 9 2 = 13 ∧ latest 9 3 = 15 ∧
    lastTime 511 3 = 14 ∧ walk 14 511 = 5536 ∧
    lastTime 283 3 = 15 ∧ walk 15 283 = 4616 ∧
    M 9 14 = 5536 ∧ M 9 15 = 4616 ∧ peakMax 9 3 = 5536 := by
  decide +kernel

end Collatz.FallClock
