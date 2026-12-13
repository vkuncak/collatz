import Collatz.Sparse.Basic

/-!
# A score bound backwards from a record visit

Start in the six classes (`InSix`) and read the path backwards from a record
at time $t$. At an earlier time $i$ the **debt** is the earlier score minus
the record score. A positive debt means the intervening segment lost points.
At earlier visits to the six classes the debt is at most zero. What about in
between?

The residue table (`Sparse.potential`) bounds the debt at $i$ using only
$T^i(x)\bmod729$ (`Sparse.record_bound`). It vanishes on the six target
classes and is everywhere at most 502. We can reject a proposed past as soon
as its debt exceeds the table entry.
-/
namespace Collatz.Sparse

/-- Residue potential from `sparse.py`. Entry r is stored as 502 minus
the potential, in bits 11*r through 11*r+10. Nonunits have value 0.
Only the inequalities below are needed to trust the table. -/
def potential (r : Nat) : Int :=
  (502 : Int) - (((0x66c807dabc2273ec7da581f62bf2c0fb5259607d9f43643ed2c2f69f67d1348fb2cd8ba7d9f47083ed2c1f41f6539028fb25889c7da929903ed175901f6815988fb45d9607d9cab203ec4f6b49f6c80b34fb1f67d07d9905783ed494ea1f6684b34fb3e89427d9c34b03eca722e9f6191900fb68472a7d92c4a13ec606271f6b35494fb45d72a7d9f44f43ed176929f64b12c0fb320d6a7da50be83ecd0abc1f640b138fb5784b07d99029c3ed497201f6961494fb42c8ba7d8865473ed5e13d1f640b174fb3e8bda7d9ecb203ed1755f1f67d15e0fb45da4a7d9cab423ec817841f6af0924fb320b787d966ded3ed3d1b21f67b30b0fb3e8af07d9c359a3ec89e691f68bb668fb5ed8147d966c5d3ece562e9f6858c80fb31172a7da2ee403ed34abc1f67d0c80fb2cdbda7daf6be83ec7d9ec9f66416f0fb3b759a7da582be3ecc82581f670cf64fb2cd9607d8c860f3ed6f12c1f63a91fcfb2588ba7dabc3953ed0b1f41f68bbad4fb4b09e87d9cad253ecc83311f68fed08fb27a9607d8d944e3ed5e09e9f672ab34fb4b0d087da92c2c3ecfa1889f64b15a4fb5bc7d07d8fb4b03eca72691f6960960fb36472a7da2eca13ece19db9f64f5494fb190c627db203203ecc82581f63032c0fb6409607da7a3e83ecd0abc1f6a4b5e0fb2498587d94e6403ed2c22e9f66c9348fb2589607da5812e3ecbbd5f1f69a57b4fb42caf07da053953ec3aabc1f69a4c80fb258a4a7d9a15253ecfa1029f672aaf8fb320bda7d9cacb03ecfa1b21f64b1d30fb5694927d966d253ec816929f6af0fa0fb3d98147da586403ecd92f69f64b13d0fb395c807da92cb03ece56929f6641494fb40a59a7d988be83ed496de1f69e92c0fb3425de7d902eb53ed4962e9f63ecf64fb2cdb347d9f43953ed0b15f1f66231fcfb3867d07d9f43953ec003421f6a8ec80fb2589e87d8c85783ed7b5f41f676ed08fb516c807d9cad783ecc82581f659ba10fb5786c87d99042c3ec752271f6bda960fb3e87d07da167083ed2c2051f68bac44fb190af07dacd3203ec7d9db9f64f53d0fb45d3647d9f43203ece56581f670cfa0fb3209607d83ae313ed7b5669f640b284fb1908587dade45d3ed2c22e9f66c9348fb4b0bda7d924c0a3ec9eaf69f6942e54fb3e89e87d99044e3ed174641f67d0c80fb4f4d6a7da055de3ed2c1f41f6321900fb4f45387d966cb03ecd92bc1f67b2960fb3e857c7d977d253ecfa22e9f68bafa0fb320d6a7dab4a583ece56bc1f64b15e0fb4d26847d9f44b03ece56929f67d16f0fb320af07d9f45bc3ed5e2161f66412c0fb2cd9607da583e83ecc822e9f6961668fb5788ba7d9b23e83ec963201f6af0e54fb2587d07d9cae403ed2c1901f6814c80fb311af07d9f43d93ecc81f41f6 : Nat) >>> (11 * (r % 729))) % 2048 : Nat)

theorem potential_le (r : Nat) : potential r ≤ 502 := by
  unfold potential
  omega

theorem potential_target {x : Nat} (h : InSix x) : potential (x%729) = 0 := by
  rcases h with h | h | h | h | h | h <;> rw [h] <;> decide

theorem walk_unit {x : Nat} (hx : InSix x) (i : Nat) : walk i x % 3 ≠ 0 := by
  induction i with
  | zero =>
    change x % 3 ≠ 0
    unfold InSix at hx
    omega
  | succ i ih =>
    rw [walk, orbit_succ]
    change T (walk i x) % 3 ≠ 0
    unfold T
    split <;> omega

/-- Either an exceptional residue or a visit ends this part of the
calculation. Otherwise we can bound the score by propagating forward. -/
private def checkEdge (y : Nat) : Bool :=
  let u := y%729
  let v := T y%729
  decide (y%3 = 0 ∨ InSix (T y) ∨ v = 728 ∨ v = 364 ∨
    (u ≠ 728 ∧ u ≠ 364 ∧
      potential u + (317 * ((y%2 : Nat) : Int) - 200) ≤ potential v))

set_option maxHeartbeats 1600000 in
private theorem table : ∀ i : Fin 27, ∀ j : Fin 54, checkEdge (54*i.val + j.val) = true := by
  decide +kernel

private theorem potential_edge {y : Nat} (hu : y%3 ≠ 0)
    (h : ¬ InSix (T y)) (h₁ : T y%729 ≠ 728) (h₂ : T y%729 ≠ 364) :
    y%729 ≠ 728 ∧ y%729 ≠ 364 ∧
      potential (y%729) + (317 * ((y%2 : Nat) : Int) - 200) ≤ potential (T y%729) := by
  have e := table ⟨(y%1458)/54, by omega⟩ ⟨y%54, by omega⟩
  change checkEdge (54*((y%1458)/54) + y%54) = true at e
  have next : T (y%1458) % 729 = T y % 729 := by
    unfold T
    split <;> split <;> omega
  rw [show 54*((y%1458)/54) + y%54 = y%1458 by omega] at e
  simp only [checkEdge, decide_eq_true_eq, next, show y%1458%729 = y%729 by omega,
    show y%1458%3 = y%3 by omega, show y%1458%2 = y%2 by omega] at e
  have h' : ¬ InSix (T (y%1458)) := by unfold InSix; rw [next]; exact h
  exact (((e.resolve_left hu).resolve_left h').resolve_left h₁).resolve_left h₂

private theorem ordinary_bound {x t : Nat} (hx : InSix x) (ht : Record x t)
    (i : Nat) (hi : i ≤ t) (h₁ : walk i x % 729 ≠ 728) (h₂ : walk i x % 729 ≠ 364) :
    score x i - score x t ≤ potential (walk i x % 729) := by
  induction i with
  | zero =>
    rw [potential_target (show InSix (walk 0 x) from hx)]
    have := ht.2 0 hi hx
    omega
  | succ i ih =>
    by_cases h : InSix (walk (i+1) x)
    · rw [potential_target h]
      have := ht.2 _ hi h
      omega
    have e : walk (i+1) x = T (walk i x) := orbit_succ T i x
    rw [e] at h h₁ h₂ ⊢
    obtain ⟨g₁,g₂,le⟩ := potential_edge (walk_unit hx i) h h₁ h₂
    have := ih (by omega) g₁ g₂
    rw [score_succ]
    omega

-- The exceptional residues propagate their bounds in the reverse direction.
private theorem exit_bound {x t : Nat} (ht : Record x t)
    (d i : Nat) (hi : i + d = t) (h : walk i x % 729 = 728 ∨ walk i x % 729 = 364) :
    score x i - score x t ≤ potential (walk i x % 729) := by
  induction d generalizing i with
  | zero =>
    have hit : InSix (walk i x) := by rw [show i = t by omega]; exact ht.1
    unfold InSix at hit
    omega
  | succ d ih =>
    have next : walk (i+1) x = T (walk i x) := orbit_succ T i x
    have step := score_succ x i
    rcases h with h | h
    · rw [h, show potential 728 = 400 from rfl]
      by_cases he : walk i x % 2 = 0
      · have e : walk (i+1) x % 729 = 364 := by
          rw [next, T, ite_eq_left he]; omega
        have le := ih (i+1) (by omega) (.inr e)
        rw [e, show potential 364 = 200 from rfl] at le
        omega
      · have e : walk (i+1) x % 729 = 728 := by
          rw [next, T, ite_eq_right he]; omega
        have le := ih (i+1) (by omega) (.inl e)
        rw [e, show potential 728 = 400 from rfl] at le
        omega
    · rw [h, show potential 364 = 200 from rfl]
      have e : InSix (walk (i+1) x) := by
        left
        rw [next, T]
        split <;> omega
      have := ht.2 (i+1) (by omega) e
      omega

/-- At a record visit, every earlier point bounds the score deficit of
its suffix using only its residue modulo 729. -/
theorem record_bound {x t : Nat} (hx : InSix x) (ht : Record x t)
    (i : Nat) (hi : i ≤ t) :
    score x i - score x t ≤ potential (walk i x % 729) := by
  by_cases he : walk i x % 729 = 728 ∨ walk i x % 729 = 364
  · exact exit_bound ht (t-i) i (by omega) he
  · exact ordinary_bound hx ht i hi (fun e => he (.inl e)) (fun e => he (.inr e))

end Collatz.Sparse
