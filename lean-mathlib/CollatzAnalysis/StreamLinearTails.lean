import CollatzAnalysis.StreamAllTails

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology
open scoped Classical
noncomputable section

open Multiplier Mixing

/-!
# A positive mass of words wins no matter what follows

For a rise bias above the critical one, the probability of
winning to length $n$ but losing later is at most $C a^n$
for some $a<1$. Choose $D>0$ with $(1+z)a^D<1$. Even after
paying for the least likely continuation of length
$\lfloor n/D\rfloor$, the loss still tends to zero.

The constant $D$ depends on the bias. This matters when the
bias is later brought arbitrarily close to the critical one.
-/

theorem geometric_room {a : ℝ} (ha : 0<a) (ua : a<1) (b : ℝ) :
    ∃ D : ℕ, 0<D ∧ b*a^D<1 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ua).const_mul b
  rw [mul_zero] at h
  exact ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists

theorem pay_for_suffix {a b C p : ℝ} (ha : 0<a) (ua : a<1)
    (hb : 0<b) (hc : 0<C) (hp : 0<p) :
    ∃ D : ℕ, 0<D ∧ ∀ᶠ n : ℕ in atTop, b^(n/D)*(C*a^(n+1))≤p := by
  obtain ⟨D,ld,lt⟩ := geometric_room ha ua b
  have tt : Tendsto (fun n : ℕ => n/D) atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (i*D)] with n hn
    exact (Nat.le_div_iff_mul_le ld).mpr hn
  have q := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0≤b*a^D by positivity) lt).comp tt
  have v := q.const_mul C
  rw [mul_zero] at v
  refine ⟨D,ld,?_⟩
  filter_upwards [v.eventually (gt_mem_nhds hp)] with n hn
  have l : D*(n/D)≤n+1 := (Nat.mul_div_le ..).trans (Nat.le_succ _)
  refine le_trans ?_ hn.le
  change _ ≤ C*(b*a^D)^(n/D)
  rw [mul_pow,← pow_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ua.le l) hc.le) (by positivity)

theorem linear_tails {z : ℝ} (lo : 1<z) (d : 0<drift z) :
    ∃ D : ℕ, 0<D ∧ ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ mass z (AllTails Live (n/D)) n := by
  have hz : 0<z := by linarith
  obtain ⟨v,hv,win⟩ := positive_share hz d
  obtain ⟨a,ha,ua,bound⟩ := exponential_error hz d
  have pos := sub_pos.mpr ua
  obtain ⟨D,hD,limit⟩ := pay_for_suffix (C:=5/(1-a)^5) ha ua
    (show 0<1+z by positivity) (by positivity) (show 0<v/2 by positivity)
  refine ⟨D,hD,v/2,by positivity,?_⟩
  filter_upwards [limit] with n h
  have e : wins z n - mass z (AllTails Live (n/D)) n ≤ v/2 := by
    apply (tails_mass live_closed hz lo.le n (n/D)).trans
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have u := (bound (n+n/D)).1
    have g := (bound n).2
    change wins z n-wins z (n+n/D)≤_
    linarith only [u,g]
  linarith only [win n,e]

end
end CollatzAnalysis.Survival
