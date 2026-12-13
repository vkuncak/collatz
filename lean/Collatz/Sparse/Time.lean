import Collatz.Sparse.Basic

/-!
# Logarithmic time to reach one or the six classes

A positive start $x$ reaches 1 or one of the six classes (`InSix`) within
$192(\lfloor\log_2 x\rfloor+1)$ shortcut steps (`Sparse.six_soon`). This is
linear in the bit length. The target can be larger than the start, so this
time bound by itself supplies no descent.

A second set of weights gives a uniform contraction on every ordinary
edge. After at most 115 steps per halving of the weighted value, the
remaining cases need only a countdown of the factors of two in x+1.
-/
namespace Collatz.Sparse

/-- The constant in the shortcut time bound. -/
def timeConst : Nat := 192

-- Entry r occupies bits 14*r through 14*r+13. To reproduce the table,
-- start all weights at 512. Make 27 passes over x = 2,...,1459, skipping
-- the six residues, 364 and 728. With y = T x raise the input weight to
-- at least ceil(165 * w[y%729] * y / (164 * x)). All uses are certified
-- by the kernel checks below.
private def w (r : Nat) : Nat :=
  (0x200bd9af557d6cfcbbdc82006d86f4929caf55bd8df536d4afa77d6db63bd914c0c23af4e7e45b5bbdf12246d7af6336fef51bd3df565f52f6d487db57bd74c04bd3ef557d9091bbf45f586daaf49530b080bd69f6b6d46f814871b57bd6c6ebbd76f4c7d6d7d7be102006d6af4f530ef4cbf1df53247afa88085b79bd5d4d0c5c6f5e7de1b4ebddd21c6d82f551256f66bd8df555f42f723f2db5bbd38bfebd96f577d5db52bee1f556d96f645303082bd4df926d96f7148cdb5ebdd0dc9bd52f4f7d857cebdcd2166d8af512ffef4fbda9f5b0c1afd37d99b63bd3d4c1c25af4c7db9b51be5d21f6d6af5c1bb2f4ebd49f5c5f8af754865b5abda14c1bd4afc77d9491abebe0226e26f4853ab172bdf1f6d6d46f784885b57bd6c491be16f537d5d7d2be4cfc56d7ef502feef53bd75f586da2fa67d5db66be314c5c222f547eb9b5abddd2246de6f6036fef57be05f555f4af744861b55bd5cc01be32f537d7c305c051f566d9ef50531b07ebd4df706e06f7e4879b5bbeecdbfbd5af537e997d6bdf02006ea2f4d5526f53c1d5f526d56fb28305b78bd394d1cbbaf5d7dc9b52ca7921c6d6ef5d0c1af63bd6df593f32f6f3f1db60bd3ca72bd6ef607d5db51beb5f596d9af62530f08bbd51f906d7af7a4899b5dbda4dc2bd5ef4d7d697d3bdcd21e6d6af5a3012f4dbd6df62246efcf7d71b69bd3d4c1c21ef577dbdb4fbe1d21b6d6af591bb2f5abd4df595f6ef820801b58bd594c2bd4efc47d5c921bebe01f6df6f54534f16ebd95f766d4af74487db5fbd70499bdb6f617d657cfbde4fca6d7ef4b2ff2f62bd79f556d5afb57d65b63bdb14bfc226f507e61b63bde12326d8ef71372af52bd5df605f4af704865b60bd64bffbd5ef677d80200bf6df646d9ef4c5313093bd55f6c6d56f944889b59bd906ebbd5af4f7d897e1bdf92186d7ef655312f4fbf41f63246efac80a1b87bd454e8c5eef797dcdb50be092206d72f58124af82bd71f555f5af903f21b5dbd64c00bd72f597d79b66bec1f556db2f88532b084bd79fab6d82f7348a1b77bdacdbfbd8af7e7d717d0bdfd2176d6ef532ffaf88bd79f5d0c1b0107d79b65bd6d4c4c226f4f7de1b7ebe2921d6d8afb73702f52bd7dfa45f72f780801ba6bd65547bd7f0717d69b53befa0be6dfef4a535f2e9bda9f6f6d6b2994885b59bdac305bdc6f577d88fd5bdf4fc56da2f4b29d6f57bdb9f546d66fa87d8db63bdc14c1c26af4f7e69b5cbe252246d9af6436faf52bd71f575f6ef6f4891b57bda8c0dbd76f577db4922bf7df586dcef4b5323082bda5f6c6d66f834889b57bdac6ebbdb6f4e7d997d8be502006d8ef51532ef4ebf61f54247afaa80b5b7abda54d0c60ef607e11b4ebe2521d6daef571256f68bdd9f565f6af743f45b5cbd88bfcbde6f597d95b53bf35f566dc6f66532b083bda5f946dcaf7248f1b5fbe30dd9bdb2f517dc97cfbe2d2176dc2f533006f51be11f5c0c1efd47de1b64bda94c1c2cef4e7e05b52bed52206db2f5d1bc2f50bdc5f5d5fcef774899b5bbe294c1bdd2fc97df092abf520236e7ef4a53eb174be91f6e6da6f7a48c5b58be18495bec6f547dd57d2bf08fc66deef512feef54be41f596e1efa87df1b67bf154c6c312f567f59b5bbed92256e7ef623706f59bf25f565fe2f7648d9b56bea4bffbf8ef557e6c91bc1d5f586e8af5253d7080bf15f716f22f814941b5dc128e18bfbef5580597d7c0d1219707ef4f56c2f55c601f537012fb486e5b79c41d4d2d546f5f8611b54e0d121d6d62f60 >>> (14*r)) % 16384

private def height (x : Nat) := w (x%729) * x

private theorem height_bounds (x : Nat) : 512*x ≤ height x ∧ height x ≤ 16384*x := by
  have table : ∀ i : Fin 27, ∀ j : Fin 27,
      512 ≤ w (i.val * 27 + j.val) ∧ w (i.val * 27 + j.val) ≤ 16384 := by
    decide +kernel
  have e := table ⟨(x%729)/27, by omega⟩ ⟨x%27, by omega⟩
  have eq : (x%729)/27*27 + x%27 = x%729 := by omega
  change 512 ≤ w ((x%729)/27*27 + x%27) ∧ w ((x%729)/27*27 + x%27) ≤ 16384 at e
  rw [eq] at e
  exact ⟨Nat.mul_le_mul_right x e.1, Nat.mul_le_mul_right x e.2⟩

private def Gate (x : Nat) : Prop :=
  x = 1 ∨ InSix x ∨ x%729 = 364 ∨ x%729 = 728

private def increment (x : Nat) := if x%2 = 0 then 729 else 2187

private def testEdge (x : Nat) : Bool :=
  let u := 164 * w (x%729)
  let v := 165 * w (T x%729)
  decide (InSix x ∨ x%729 = 364 ∨ x%729 = 728 ∨
    (v * T x ≤ u * x ∧ v * increment x ≤ u * 1458))

set_option maxHeartbeats 1600000 in
private theorem table : ∀ i : Fin 27, ∀ j : Fin 54,
    testEdge (2 + i.val*54 + j.val) = true := by
  decide +kernel

private theorem contraction {x : Nat} (hx : 0 < x) (h : ¬ Gate x) :
    165 * height (T x) ≤ 164 * height x := by
  have lo : 2 ≤ x := by
    have : x ≠ 1 := fun e => h (.inl e)
    omega
  let r := 2 + (x-2)%1458
  let m := (x-2)/1458
  have hr : x = r + 1458*m := by unfold r m; omega
  have he : T x = T r + increment r * m := by
    unfold T increment
    split <;> split <;> simp only [*] <;> omega
  have hm : r%729 = x%729 := by omega
  have hn : T r%729 = T x%729 := by
    unfold increment at he
    split at he <;> omega
  have e := table ⟨(r-2)/54, by unfold r; omega⟩ ⟨(r-2)%54, by omega⟩
  change testEdge (2 + (r-2)/54 * 54 + (r-2)%54) = true at e
  rw [show 2 + (r-2)/54 * 54 + (r-2)%54 = r by unfold r; omega] at e
  simp only [testEdge, decide_eq_true_eq, hn, hm] at e
  have hs : ¬ InSix r := by
    have ne : ¬ InSix x := fun a => h (.inr (.inl a))
    unfold InSix
    rw [hm]
    exact ne
  have h₁ : x%729 ≠ 364 := fun a => h (.inr (.inr (.inl a)))
  have h₂ : x%729 ≠ 728 := fun a => h (.inr (.inr (.inr a)))
  obtain ⟨base, step⟩ := ((e.resolve_left hs).resolve_left h₁).resolve_left h₂
  have le := Nat.mul_le_mul_right m step
  rw [Nat.mul_assoc (165 * _), Nat.mul_assoc (164 * _)] at le
  have drop := Nat.add_le_add base le
  rw [← Nat.mul_add, ← Nat.mul_add, ← he, ← hr, Nat.mul_assoc, Nat.mul_assoc] at drop
  exact drop


-- Either a gate was reached without increasing height above the
-- initial value, or the contraction holds over the whole segment.
private theorem segment {x : Nat} (hx : 0 < x) (n : Nat) :
    (∃ t ≤ n, Gate (walk t x) ∧ height (walk t x) ≤ height x) ∨
    (height (walk n x) ≤ height x ∧ 165^n * height (walk n x) ≤ 164^n * height x) := by
  induction n with
  | zero => exact .inr ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    rcases ih with ⟨t,ht,g,h⟩ | ⟨bound,pow⟩
    · exact .inl ⟨t, by omega, g, h⟩
    by_cases g : Gate (walk n x)
    · exact .inl ⟨n, by omega, g, bound⟩
    have c := contraction (walk_pos hx n) g
    rw [← show walk (n+1) x = T (walk n x) from orbit_succ T n x] at c
    refine .inr ⟨by omega, ?_⟩
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ c)
    rw [Nat.mul_left_comm (165^n) 164, Nat.mul_left_comm (164^n) 164]
    exact Nat.mul_le_mul_left 164 pow

private theorem gate_time {x : Nat} (hx : 0 < x) :
    ∃ t ≤ 115*(x.log2+6), Gate (walk t x) ∧ walk t x < 2^(x.log2+6) := by
  let d := x.log2 + 6
  have top : height x < 512 * 2^d := by
    have h := (height_bounds x).2
    have lt := Nat.lt_log2_self (n := x)
    rw [show d = (x.log2+1)+5 by rfl, Nat.pow_add]
    omega
  rcases segment hx (115*d) with ⟨t,ht,g,h⟩ | ⟨_,le⟩
  · have low := (height_bounds (walk t x)).1
    exact ⟨t,ht,g,by change walk t x < 2^d; omega⟩
  · have half : 2^d * 164^(115*d) ≤ 165^(115*d) := by
      rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide +kernel) d
    have c := Nat.le_trans (Nat.mul_le_mul_right _ half) le
    rw [Nat.mul_comm (2^d), Nat.mul_assoc] at c
    have h := Nat.le_of_mul_le_mul_left c (Nat.pow_pos (by decide))
    have low := (height_bounds (walk (115*d) x)).1
    have hpos := walk_pos hx (115*d)
    have lb := Nat.mul_le_mul_left (2^d) (show 512 ≤ height (walk (115*d) x) by omega)
    rw [Nat.mul_comm (2^d) 512] at lb
    omega

private theorem twos_bound {n : Nat} (hn : 0 < n) : 2^(twos n) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [twos, ite_eq_right (by omega)]
    split
    · rw [Nat.pow_succ]
      have := ih (n/2) (by omega) (by omega)
      omega
    · exact hn

private theorem finish {y d : Nat} (hy : 0 < y) (g : Gate y) (h : y < 2^d) :
    ∃ t ≤ d+2, walk t y = 1 ∨ InSix (walk t y) := by
  rcases g with one | six | exit | loop
  · exact ⟨0, Nat.zero_le _, .inl one⟩
  · exact ⟨0, Nat.zero_le _, .inr six⟩
  · have rank : sixRank y ≤ 1 := by
      unfold sixRank
      rw [ite_eq_left exit]
      split <;> omega
    obtain ⟨t,ht,e⟩ := one_or_six hy
    exact ⟨t, by omega, e⟩
  · have tv : twos (y+1) ≤ d := by
      have p := twos_bound (show 0 < y+1 by omega)
      by_cases e : d < twos (y+1)
      · have := Nat.pow_lt_pow_right (show 1 < 2 by decide) e
        omega
      · omega
    have rank : sixRank y ≤ d+2 := by
      unfold sixRank
      rw [ite_eq_left loop]
      split <;> first | omega | split <;> omega
    obtain ⟨t,ht,e⟩ := one_or_six hy
    exact ⟨t, by omega, e⟩

/-- An affine version, showing the asymptotic coefficient separately. -/
theorem six_time_affine {x : Nat} (hx : 0 < x) :
    ∃ t ≤ 116*x.log2 + 698, walk t x = 1 ∨ InSix (walk t x) := by
  obtain ⟨i,hi,g,h⟩ := gate_time hx
  obtain ⟨j,hj,e⟩ := finish (walk_pos hx i) g h
  refine ⟨i+j,by omega,?_⟩
  rw [walk,orbit_add]
  exact e

-- A small finite check absorbs the affine constant into the final bound.
set_option maxHeartbeats 1600000 in
private theorem small : ∀ i : Fin 128,
    walk 80 (i.val+1) = 1 ∨ walk 80 (i.val+1) = 2 := by
  decide +kernel

/-- A positive shortcut orbit reaches one or the six classes in at most
192 times the number of bits of the starting integer. -/
theorem six_soon {x : Nat} (hx : 0 < x) :
    ∃ t, t ≤ timeConst * (x.log2+1) ∧ (walk t x = 1 ∨ InSix (walk t x)) := by
  unfold timeConst
  by_cases h : 128 ≤ x
  · have bits : 7 ≤ x.log2 := (Nat.le_log2 (by omega)).mpr h
    obtain ⟨t,ht,e⟩ := six_time_affine hx
    exact ⟨t, by omega, e⟩
  · have e := small ⟨x-1,by omega⟩
    change walk 80 (x-1+1) = 1 ∨ walk 80 (x-1+1) = 2 at e
    rw [Nat.sub_add_cancel hx] at e
    rcases e with h₁ | h₂
    · exact ⟨80, by omega, .inl h₁⟩
    · refine ⟨81, by omega, .inl ?_⟩
      rw [show walk 81 x = T (walk 80 x) from orbit_succ T 80 x, h₂]
      rfl

end Collatz.Sparse
