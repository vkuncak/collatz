import Collatz.Index
import Collatz.Lift

/-!
# Odd sources for every landing index

## Can we prescribe the parity of the source?

Yes. For any target $f$, the construction (`OddSection.preimage`) gives an odd
index $k$ with $F(k)=f$ (`OddSection.right`). This is a **right inverse**. It
chooses one input for each target. Applying it to $F(k)$ need not recover the
particular $k$ we started with.

Thirteen first-return branches cover the targets. On a branch with delay $d$
and $q$ odd steps, increasing the source index by $2^d$ increases the target
index by $3^q$. The chosen path uses at most 25 shortcut steps
(`OddSection.deadline`). Even for $f=0$ the construction lands at 20 itself.
-/

namespace Collatz.OddSection

private structure Row where
  j : Nat
  d : Nat
  q : Nat

private def row (i : Nat) : Row :=
  if i % 3 = 2 then ⟨467, 9, 1⟩ else
  if i % 9 = 0 then ⟨83, 10, 2⟩ else
  if i % 9 = 3 then ⟨211, 9, 2⟩ else
  if i % 9 = 6 then ⟨3067, 12, 2⟩ else
  if i % 9 = 7 then ⟨13, 4, 2⟩ else
  if i % 27 = 1 then ⟨2163315, 25, 3⟩ else
  if i % 27 = 4 then ⟨5747, 15, 3⟩ else
  if i % 27 = 10 then ⟨1668515, 22, 3⟩ else
  if i % 27 = 13 then ⟨2083, 12, 3⟩ else
  if i % 27 = 22 then ⟨107, 7, 3⟩ else
  if i = 19 then ⟨15971, 16, 4⟩ else
  if i = 46 then ⟨4723, 13, 4⟩ else
  ⟨931, 10, 4⟩

/-- An odd index whose first landing is the requested point. -/
def preimage (k : Nat) : Nat :=
  let r := row (k % 81)
  r.j + 2^r.d * (k / 3^r.q)

private abbrev Valid (r : Row) (i : Nat) : Prop :=
  r.j % 2 = 1 ∧ 2^r.d % 2 = 0 ∧ 81 % 3^r.q = 0 ∧
  gap (point r.j) = r.d ∧ r.d ≤ 25 ∧
  oddCount r.d (point r.j) = r.q ∧ r.q ≤ 4 ∧
  landing (point r.j) = point (i % 3^r.q) ∧
  27 * point r.j + 1129 ≤ 2^25 * point (i % 3^r.q) ∧
  27 * 2^r.d ≤ 2^25 * 3^r.q

private theorem certificate : ∀ i : Fin 81, Valid (row i.val) i.val := by
  decide

private theorem valid (k : Nat) : Valid (row (k % 81)) k := by
  have h := certificate ⟨k % 81, Nat.mod_lt k (by decide)⟩
  change Valid (row (k % 81)) (k % 81) at h
  have dvd := Nat.dvd_of_mod_eq_zero h.2.2.1
  unfold Valid at h
  rw [Nat.mod_mod_of_dvd k dvd] at h
  exact h

theorem odd (k : Nat) : preimage k % 2 = 1 := by
  obtain ⟨hj, hd, _⟩ := valid k
  unfold preimage
  dsimp only
  rw [Nat.add_mod, Nat.mul_mod, hj, hd]
  simp

private theorem point_add (a b : Nat) : point (a + b) = point a + 27 * b := by
  unfold point
  omega

private theorem lifted (k : Nat) :
    landing (point (preimage k)) = point k ∧
    gap (point (preimage k)) ≤ 25 ∧
    oddCount (gap (point (preimage k))) (point (preimage k)) ≤ 4 := by
  let r := row (k % 81)
  let m := k / 3^r.q
  have hv : Valid r k := valid k
  obtain ⟨_, _, _, hg, hd, hc, hq, hl, _⟩ := hv
  have hs : InS (landing (point r.j)) := hl.symm ▸ point_mem _
  have h := landing_branch r.j m hs
  change gap (point (r.j + 2^(gap (point r.j)) * m)) = gap (point r.j) ∧
    landing (point (r.j + 2^(gap (point r.j)) * m)) =
      landing (point r.j) + 27 * (3^(oddCount (gap (point r.j)) (point r.j)) * m) ∧
    oddCount (gap (point r.j)) (point (r.j + 2^(gap (point r.j)) * m)) =
      oddCount (gap (point r.j)) (point r.j) at h
  rw [hg, hc, hl, ← point_add, show k % 3^r.q + 3^r.q * m = k from Nat.mod_add_div _ _] at h
  change gap (point (preimage k)) = r.d ∧
    landing (point (preimage k)) = point k ∧
    oddCount r.d (point (preimage k)) = r.q at h
  exact ⟨h.2.1, h.1 ▸ hd, by rw [h.1, h.2.2]; exact hq⟩

/-- Exact landing, including target 20 at index zero. -/
theorem land (k : Nat) : landing (point (preimage k)) = point k :=
  (lifted k).1

theorem right (k : Nat) : indexStep (preimage k) = k := by
  rw [indexStep, land]
  unfold point
  omega

theorem deadline (k : Nat) : gap (point (preimage k)) ≤ 25 :=
  (lifted k).2.1

theorem odd_steps (k : Nat) :
    oddCount (gap (point (preimage k))) (point (preimage k)) ≤ 4 :=
  (lifted k).2.2

theorem size (k : Nat) : 27 * point (preimage k) + 1129 ≤ 2^25 * point k := by
  let r := row (k % 81)
  let m := k / 3^r.q
  have hv : Valid r k := valid k
  obtain ⟨_, _, _, _, _, _, _, _, hb, hs⟩ := hv
  have step := Nat.mul_le_mul_right m hs
  rw [Nat.mul_assoc 27, Nat.mul_assoc (2^25)] at step
  have target : point k = point (k % 3^r.q) + 27 * (3^r.q * m) := by
    rw [← point_add, show k % 3^r.q + 3^r.q * m = k from Nat.mod_add_div _ _]
  change 27 * point (r.j + 2^r.d * m) + 1129 ≤ 2^25 * point k
  rw [point_add, target]
  omega

end Collatz.OddSection
