import CollatzAnalysis.StreamBlockRate
import Collatz.StreamSoloGrowth

namespace CollatzAnalysis.Survival

open Collatz Collatz.ResidueProduct Table Finset Filter Topology Real
open scoped Classical
noncomputable section
open Obdd DropScan Multiplier

/-!
# All odd strides and a height guarantee

We bound counts on any odd progression with $2^n$ terms
starting at or above $2^n$. No restriction on how large
the stride may be is required. The same exponentially
many starts in the lower bound also grow by a factor
of at least $2^{\lfloor n/D\rfloor}$ by step $n$.
-/

def climbRows (n m a c : ℕ) :=
  (range (2^n)).filter fun i => Solo (n+m) (a*i+c) ∧ 2^m*(a*i+c)≤walk n (a*i+c)

def waitRows (n a c : ℕ) :=
  (range (2^n)).filter fun i => ¬Coverage.Drops n (a*i+c)

variable {n m a c x : ℕ}

theorem forced_height (e : x∈forced n m) (A : ℕ) :
    2^m*(x+2^n*A)≤walk n (x+2^n*A) := by
  obtain ⟨w,h,rfl⟩ := mem_image.mp e
  obtain ⟨l,q⟩ := mem_pool.mp h
  rw [← l]
  exact charged q (matches_lift w A)

theorem stride_lower (g : 1024≤n) (l : m≤n) (odd : a%2=1) (big : 2^n≤c) :
    (forced n m).card≤(climbRows n m a c).card := by
  apply card_le_card_of_injOn (position n a c)
  · intro x hx
    obtain ⟨u,h⟩ := all_blocks g l hx
    obtain ⟨size,A,p,e⟩ := bit_lift odd big u
    apply mem_filter.mpr
    refine ⟨mem_range.mpr size,?_⟩
    rw [e]
    exact ⟨h A p,forced_height hx A⟩
  intro x hx y hy e
  exact position_inj odd (all_blocks g l hx).1 (all_blocks g l hy).1 e

theorem stride_upper (odd : a%2=1) (big : 2^n≤c) :
    (waitRows n a c).card≤(pool heavy n).card := by
  apply card_le_card_of_injOn (fun i => OrderWalk.digits n (a*i+c))
  · intro i hi
    obtain ⟨l,h⟩ := supplied n (a*i+c)
    exact mem_pool.mpr ⟨l,match_lower l h (big.trans (Nat.le_add_left ..))
      power_gap (mem_filter.mp hi).2⟩
  intro i hi j hj e
  have d (k : ℕ) : address (OrderWalk.digits n (a*k+c))=(a*k+c)%2^n := by
    obtain ⟨p,q⟩ := supplied n (a*k+c)
    rw [position_mod q,p]
  have r := (d i).symm.trans ((congrArg address e).trans (d j))
  have u := Nat.mod_lt (a*j+c) (Nat.two_pow_pos n)
  exact ((OrderWalk.root odd (mem_range.mp (mem_filter.mp hi).1) u c).mpr r).symm.trans
    ((OrderWalk.root odd (mem_range.mp (mem_filter.mp hj).1) u c).mpr rfl)

theorem stride_rates {s : ℝ} (h : s<wordEntropy) :
    ∃ D : ℕ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ a c : ℕ, a%2=1 → 2^n≤c →
      exp s^n≤((climbRows n (n/D) a c).card:ℝ) ∧
      (climbRows n (n/D) a c).card ≤ (waitRows n a c).card ∧
      ((waitRows n a c).card:ℝ) ≤ exp wordEntropy^n := by
  obtain ⟨D,p,g⟩ := many_tails h
  refine ⟨D,p,?_⟩
  filter_upwards [eventually_ge_atTop 1024,g] with n large hn
  intro a c odd big
  rw [← forced_card] at hn
  refine ⟨hn.trans (Nat.cast_le.mpr (stride_lower large (Nat.div_le_self ..) odd big)),?_,
    (Nat.cast_le.mpr (stride_upper odd big)).trans (heavy_upper n)⟩
  apply card_le_card
  intro i hi
  obtain ⟨r,q,_⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨r,(q.earlier (Nat.le_add_right ..)).no_drop⟩

end
end CollatzAnalysis.Survival
