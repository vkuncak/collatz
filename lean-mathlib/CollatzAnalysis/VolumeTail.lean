import Collatz.DiscoveryWidth
import CollatzAnalysis.Active

/-!
# A common tail estimate for all starting intervals

A row which keeps winning cannot drop below its start on that
prefix. The earlier comparison (`Comparison.active_iff`) then
forces every multiplier through the binary logarithm of the
start to exceed one. This avoids any assumption about the
length of the trajectory.

Write $V(N,t)$ for the number of distinct states reached from
$0\le x<N$ by time $t$. If $N$ is large compared with $h^{20}$,
the columns after a **fixed** time $20j$ add at most $82N/2^j$
states through time $h$. The dependence on $j$ is explicit
in `Visits.budget`.
-/

namespace CollatzAnalysis.Visits

open Collatz Collatz.FirstRows Collatz.BandRecord

theorem prefix_growth {N d x : ℕ} (big : 2^(d+1)≤N)
    (h : First T N d x) : Growing d x := by
  by_cases e : d=0
  · subst d; intro i le pos; omega
  have b := h.large (by omega)
  rw [Nat.pow_succ] at big
  exact (Comparison.active_iff (show 2^d≤x by omega) (Nat.le_refl d)).mpr h.stays

theorem width_estimate {N j : ℕ} (big : 2^(20*j+1)≤N) :
    2^j*width T N (20*j) ≤ 2*N :=
  width_twenty (by rw [Nat.pow_succ] at big; omega)
    (fun _ h => prefix_growth big h)

theorem tail_estimate {N j m t : ℕ} (le : j≤m) (limit : 2^j*t≤2^m)
    (big : 2^(20*m+1)≤N) :
    2^j*volume T N t ≤ 2^j*volume T N (20*j)+82*N :=
  tail_volume le limit (fun i a => width_estimate
    ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : 20*i+1 ≤ 20*m+1)).trans big))

def budget (j : ℕ) := 2*(2^(j+1))^20

theorem tail {N j t : ℕ} (pos : 0<t) (big : budget j*t^20 ≤ N) :
    2^j*volume T N t ≤ 2^j*volume T N (20*j)+82*N := by
  let z := 2^j*t
  let m := z.log2+1
  have p : 2^j ≤ z := Nat.le_mul_of_pos_right _ pos
  have lo : 0<z := lt_of_lt_of_le (Nat.two_pow_pos _) p
  have next : z < 2^m := Nat.lt_log2_self
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (p.trans_lt next)
  refine tail_estimate lt.le next.le ?_
  have b : 2^m ≤ 2^(j+1)*t := by
    have a : 2^z.log2 ≤ z := Nat.log2_self_le lo.ne'
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 a
  apply le_trans _ big
  rw [Nat.pow_succ',Nat.mul_comm 20 m,Nat.pow_mul,budget,Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)

end CollatzAnalysis.Visits
