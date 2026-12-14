import CollatzAnalysis.VolumeLimit

/-!
# What fraction of the visited states is below a given height?

Use the same starting interval $[0,N)$, but only keep values
less than $\lfloor aN/b\rfloor$. At fixed time $t$ the
coefficient of this count is the average over $r\bmod 3^t$
of $\min(U_t(r),a/b)$. This is the exact formula for the
aligned blocks, after clearing the denominator $b$.

For instance, subtracting the limiting count below $2N$
from the unrestricted count gives the limiting number of
states per start at height at least $2N$. This statistic
will also matter for the fall clock. We see a large value
$y$ at a fall precisely by reaching $2y$ first.
-/

namespace CollatzAnalysis.Visits

open Collatz Collatz.FirstRows Filter Topology

def clipped (a b t : ℕ) :=
  ((List.range (3^t)).map (fun r => min (b*profile t r) (a*2^t))).sum

theorem clipped_blocks (a t q : ℕ) {b : ℕ} (pos : 0<b) :
    below (q*(b*6^t)) t (a*(q*(b*6^t))/b) = q*clipped a b t := by
  have e : a*(q*(b*6^t))/b=q*(a*2^t)*3^t := by
    rw [show a*(q*(b*6^t)) = (q*(a*2^t)*3^t)*b by
      rw [show (6:ℕ)=2*3 from rfl,Nat.mul_pow]; ac_rfl,Nat.mul_div_cancel _ pos]
  rw [e,← Nat.mul_assoc,aligned_below,clipped,← sum_scale]
  simp only [Nat.mul_assoc q b, Nat.mul_min_mul_left]

/-- Height cutoff as a multiple of the starting interval. -/
def height (a b : ℕ) (pos : 0<b) : Sample where
  count N t := below N t (a*N/b)
  block t := b*6^t
  amount := clipped a b
  pos _ := by positivity
  scale := fun t q => clipped_blocks a t q pos
  mono := fun h g => below_mono h g (Nat.div_le_div_right (Nat.mul_le_mul_left _ h))
  extra := fun h => below_extra h

theorem height_limit (a b : ℕ) (p : 0<b) {N h : ℕ → ℕ}
    (large : Tendsto N atTop atTop) (long : Tendsto h atTop atTop)
    (short : Tendsto (fun n => (h n : ℝ)^20 / N n) atTop (𝓝 0)) :
    Tendsto (fun n => (below (N n) (h n) (a*N n/b) : ℝ) / N n)
      atTop (𝓝 (height a b p).limit) :=
  (height a b p).converges large long short

end CollatzAnalysis.Visits
