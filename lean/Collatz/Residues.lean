import Collatz.Repetitions

/-!
# Chapter overview

Chapter 2 reduced the convergence question to the marks
$27k+20$ (`point`). Could we test just a small fraction of
these indices $k$? A set is **sufficient** if convergence from
all of its members implies convergence from every positive
integer. We need a reason that a trajectory avoiding 1 cannot
avoid the selected set for ever.

Begin with six residues of $k$ modulo 27 (`GoodIndex`). Then
inspect more digits in base three. The test at depth $d$
(`Sparse.Ad`) accepts a list of residues (`Sparse.A`) modulo
$3^d$. Every deeper test refines the preceding one. Allowing
the depth to depend on $k$ (`Sparse.Adaptive`) gives a single
sufficient set of density zero.

The proof has two jobs. Counting shows the set is small.
Recurrence shows that every trajectory still in question
visits it repeatedly. Neither statement supplies the missing
descent from each of these starts. In the last two sections we
return to $M(k,t)$ and count a different population, the bit
lengths admitting a near-maximal climb.
-/

/-!
# Six sufficient residue classes modulo 729

The first section had one representative out of every 27 positive
integers. Can we sample its visits more selectively? Write $x=27k+20$
as before. Our next test accepts

$$
k\bmod 27\ \in\ \{6,9,15,18,24,26\}.
$$

Multiply each entry by 27 and add 20 to get six residues modulo 729 (`InSix`).
The landing from index 1 to index 6, or from 47 to 182 on the original scale,
already passes the new test. The rank for this smaller target (`sixRank`)
explains why every positive path reaches a target or 1.

The long hexadecimal integer in `sixWeight` packs a table of 729 small
integers. The proof checks the inequalities for the entries, so its
validity is independent of the procedure used to find the weights.

## Exercise 5.1

**Statement.** What fraction of section indices pass? What fraction of
all starting integers belong to these six raw classes?

<details class="proof" markdown="1">
<summary>Solution</summary>

In a block of 729 consecutive integers, 27 are in the original section
and six satisfy the new test. Hence the fractions are $6/27$ and
$6/729$. These are counts of possible representatives. A trajectory
starting elsewhere may enter the set.

</details>

The weights are a finite certificate. For each residue and each parity
we check the least input above one and the increment on adding 1458.
Residue 728 instead uses the number of remaining odd steps.
-/
namespace Collatz

/-- The section value $x$ belongs to one of the six selected classes modulo $729=27^2$. -/
def InSix (x : Nat) : Prop :=
  x % 729 = 182 ∨ x % 729 = 263 ∨ x % 729 = 425 ∨
  x % 729 = 506 ∨ x % 729 = 668 ∨ x % 729 = 722

instance (x : Nat) : Decidable (InSix x) := by unfold InSix; infer_instance

theorem InSix.inS {x : Nat} (h : InSix x) : InS x := by
  unfold InSix at h
  unfold InS
  omega

/-- The 729 weights, indexed by residue, packed in 10-bit entries.
To reproduce them, start with all weights 4. Repeatedly scan 2 through
1459 in order, skipping the target residues and 364, 728. Raise the
weight of each source to at least 1 + (target weight * T x) / x using
integer division. The checker only needs the resulting inequalities. -/
def sixWeight (r : Nat) : Nat :=
  (0x46d1b4488926d0043f9b4189b46d1223f9b4488fe6d0c16f5b4488fe6d0a93f9b4201b46d12237db42a4fe6d0706d1b4488556d1223f9b4305bd6d1223f9b42a4fe6d0416d1b4488df6d0043f9b4305b46dd22155b44a0fe6d0c1719b4488fe6d0a93f9b40adb46d12237db4250fe6d0706d1b4488fe6d1223f9b4305bd6d1223f9b42a4fe6d0806d1b4488df6d0a93f9b41c1b46d52201db4488fe6d0c16f9b4488fe6d4a93f9b4105b46d12237db42a4fe6d4c16d1b7488556d1283f9b4305c66d5223f9b42a4fe6d00b6d5b4488df6d4943f9b41c1b46d1223f9b4488fe6d4c16f5b4488fe6d0a93f9b4201b46d52237db42a4fe6d0706d5b4488076dd223f9b4305bd6d122401b42a4fe6dc806d1b4490df6d004401b4315b46f5223f9b44b8fe6d0c174db4488fe740a93f9b401db46d122249b4250fe6d0626d1b4488fe6d1223f9b4305bd6d1223f9b42a4fe6d0806d1b4488df6d0a93f9b41c1b46d122155b4488fe6d0c16f5b4488fe6d0a93f9b4105b46d12237db4010fe6d0c16d1b7488556d1283f9b4305c66d1223f9b42a4fe6d02b6d1b4488df6d0943f9b41c1b46d1223f9b4488fe6d0c16f5b4488fe6d0a93f9b4201b46d12237db42a4fe6d0706d1b5488046d1223f9b4305be6d1223f9b52a4fe6d0416d1b4488df6d0a93f9b5305b46dd22155b44a0fe6d0c1719b5488fe6d0a93f9b402db56d12237db5250fe6d0706d1b4488fe6d1223f9b5305bd6d1223f9b42a4fe6d0806d1b5488df6d0a93f9b41c1b56d12201db7488fe6d0c16f5b4489006d0a93f9b7201b46d12437db4011006d0c56d1bd488fe6d12e3f9b4305d36d1223f9d02a4fe6d0076d1b4488926d0943f9b4189b46d1223f9b4488fe6d0c16f5b4488fe6d0a93f9b4201b46d12237db42a4fe6d0706d1b4488556d1223f9b4305bd6d1223f9b42a4fe6d0416d1b448cdf6d0043f9b4305b46dd22155b44a4fe6d0c1719b448cfe6d0a93fdb40adb46d12237db4250fe6d0706d1b448cfe6d1223fdb4305bd6d5223fdb42a4fe6d4806d5b448cdf6d4a93fdb41c1b46d92201db448cfe6d4c16fdb448cfe6d8a93fdb4105b46d52237db42a4fe6d8c16d5b748c566d5283fdb4305c66dd223fdb42a4fe6d42b6ddb448cdf6dc943fdb41c1b46d9223fdb448cfe6dcc16fdb4490fe6d8a9401b4201b46e122381b42a8fe6dc706e1b4490556e922401b4309bd6e122409b42a8fe6f0836e5b44a0df6e8a9411b4325b471922415b44dcfe710c17a5b44d4fe810a93f9b4 >>> (10*r)) % 1024

private def increment (x : Nat) := if x%2 = 0 then 729 else 2187

private def testEdge (x : Nat) : Bool :=
  let u := sixWeight (x%729)
  let v := sixWeight (T x%729)
  decide (InSix x ∨ x%729 = 364 ∨ x%729 = 728 ∨
    (v * T x < u * x ∧ v * increment x ≤ u * 1458))

set_option maxHeartbeats 1600000 in
private theorem sixEdges : ∀ i : Fin 27, ∀ j : Fin 54,
    testEdge (2 + i.val*54 + j.val) = true := by
  decide +kernel

private theorem test_edge_range {r : Nat} (lo : 2 ≤ r) (hi : r < 1460) :
    testEdge r = true := by
  have e := sixEdges ⟨(r-2)/54, by omega⟩ ⟨(r-2)%54, by omega⟩
  change testEdge (2 + (r-2)/54 * 54 + (r-2)%54) = true at e
  rwa [show 2 + (r-2)/54 * 54 + (r-2)%54 = r by omega] at e

private theorem six_weighted_drop {x : Nat} (hx : 1 < x) (h : ¬ InSix x)
    (h₁ : x%729 ≠ 364) (h₂ : x%729 ≠ 728) :
    sixWeight (T x%729) * T x < sixWeight (x%729) * x := by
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
  have e := test_edge_range (r := r) (by unfold r; omega) (by unfold r; omega)
  simp only [testEdge, decide_eq_true_eq, hn, hm] at e
  have hs : ¬ InSix r := by unfold InSix at *; rwa [hm]
  obtain ⟨base, step⟩ := ((e.resolve_left hs).resolve_left h₁).resolve_left h₂
  have le := Nat.mul_le_mul_right m step
  rw [Nat.mul_assoc, Nat.mul_assoc] at le
  have drop := Nat.add_lt_add_of_lt_of_le base le
  rw [← Nat.mul_add, ← Nat.mul_add, ← he, ← hr] at drop
  exact drop

/-- A rank for reaching one or one of the six residues. 728 exits to
364 on the first even step. Either next parity then leads to 182. -/
def sixRank (x : Nat) : Nat :=
  if InSix x then 0 else
  if x%729 = 364 then 1 else
  if x%729 = 728 then twos (x+1) + 2 else sixWeight (x%729) * x

theorem sixRank_le {x : Nat} (hx : 0 < x) : sixRank x ≤ sixWeight (x%729) * x := by
  unfold sixRank
  split
  · exact Nat.zero_le _
  split
  · rename_i h
    rw [h, show sixWeight 364 = 4 from rfl]
    omega
  split
  · rename_i h
    rw [h, show sixWeight 728 = 4 from rfl]
    have := twos_le (x+1)
    omega
  exact Nat.le_refl _

/-- All positive steps outside the stopping set decrease the rank. -/
theorem sixRank_drop {x : Nat} (hx : 0 < x) (h1 : x ≠ 1) (h : ¬ InSix x) :
    sixRank (T x) < sixRank x := by
  by_cases h₁ : x%729 = 364
  · have hit : InSix (T x) := by
      left
      unfold T
      split <;> omega
    simp [sixRank, hit, h, h₁]
  by_cases h₂ : x%729 = 728
  · by_cases he : x%2 = 0
    · have e : T x % 729 = 364 := by rw [T, ite_eq_left he]; omega
      have ne : ¬ InSix (T x) := by unfold InSix; omega
      simp [sixRank, e, ne, h, h₂]
    · have e : T x % 729 = 728 := by rw [T, ite_eq_right he]; omega
      have ne : ¬ InSix (T x) := by unfold InSix; omega
      have eq : T x + 1 = 3*((x+1)/2) := by rw [T, ite_eq_right he]; omega
      have v : twos (x+1) = twos ((x+1)/2) + 1 := by
        rw [twos.eq_def (x+1), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [sixRank, e, ne, h, h₂, eq, twos_three, v]
  have d := six_weighted_drop (x := x) (by omega) h h₁ h₂
  exact Nat.lt_of_le_of_lt (sixRank_le (T_pos hx)) (by simpa [sixRank,h,h₁,h₂] using d)

private theorem sixWeight_bound : ∀ i : Fin 27, ∀ j : Fin 27,
    sixWeight (i.val*27 + j.val) ≤ 516 := by
  decide +kernel

theorem sixRank_bound {x : Nat} (hx : 0 < x) : sixRank x ≤ 516 * x := by
  have e := sixWeight_bound ⟨(x%729)/27, by omega⟩ ⟨x%27, by omega⟩
  change sixWeight ((x%729)/27*27 + x%27) ≤ 516 at e
  rw [show (x%729)/27*27 + x%27 = x%729 by omega] at e
  exact Nat.le_trans (sixRank_le hx) (Nat.mul_le_mul_right x e)

/-- The rank bounds the waiting time for either one or a selected residue. -/
theorem one_or_six {x : Nat} (hx : 0 < x) :
    ∃ t ≤ sixRank x, walk t x = 1 ∨ InSix (walk t x) := by
  suffices ∀ fuel y, 0 < y → sixRank y ≤ fuel →
      ∃ t ≤ fuel, walk t y = 1 ∨ InSix (walk t y) from
    this (sixRank x) x hx (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro y hy h
    refine ⟨0,Nat.le_refl _,?_⟩
    change y = 1 ∨ InSix y
    by_cases h₁ : y = 1
    · exact .inl h₁
    by_cases h₂ : InSix y
    · exact .inr h₂
    have := sixRank_drop hy h₁ h₂
    omega
  | succ fuel ih =>
    intro y hy h
    by_cases h₁ : y = 1
    · exact ⟨0, Nat.zero_le _, .inl h₁⟩
    by_cases h₂ : InSix y
    · exact ⟨0, Nat.zero_le _, .inr h₂⟩
    have drop := sixRank_drop hy h₁ h₂
    obtain ⟨t,ht,e⟩ := ih (T y) (T_pos hy) (by omega)
    exact ⟨t+1, Nat.succ_le_succ ht, e⟩

theorem reaches_six {x : Nat} (hx : 0 < x) (h : ¬ Reaches T x 1) :
    ∃ t, InSix (walk t x) := by
  obtain ⟨t,_,e⟩ := one_or_six hx
  exact ⟨t,e.resolve_left (fun hit => h ⟨t,hit⟩)⟩

/-- Every tail of a nonconvergent orbit visits the six classes. -/
theorem recurrent_six {x : Nat} (hx : 0 < x) (h : ¬ Reaches T x 1) (i : Nat) :
    ∃ t ≥ i, InSix (walk t x) := by
  have hn : ¬ Reaches T (walk i x) 1 := fun hit => h (Reaches.trans ⟨i,rfl⟩ hit)
  obtain ⟨j,e⟩ := reaches_six (walk_pos hx i) hn
  exact ⟨i+j, by omega, by rw [walk, orbit_add]; exact e⟩

theorem cycle_hits_six {x : Nat} (h : NontrivialCycle x) :
    ∃ t, InSix (walk t x) := reaches_six h.1 h.avoids_one

/-- Global convergence is equivalent to convergence on just six classes
modulo 729, all contained in the original sufficient set. -/
theorem six_sufficient : CollatzConjecture ↔ ∀ x, InSix x → Reaches T x 1 := by
  rw [conjecture_iff]
  constructor
  · intro h x e
    have hs := e.inS
    unfold InS at hs
    exact h x (by omega)
  · intro h x hx
    obtain ⟨t,_,e⟩ := one_or_six hx
    rcases e with h₁ | h₂
    · exact ⟨t,h₁⟩
    · exact Reaches.trans ⟨t,rfl⟩ (h _ h₂)

end Collatz
