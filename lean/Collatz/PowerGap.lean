import Collatz.Extremal

/-!
# Why perfect jumps cannot repeat

Suppose one jump ends at $y$ with $4y+1=3^{a+2}$.
If $y$ starts a perfect jump with $d+1$ falls and final
climb of length $b$, then
$$
 3^{d+1}(3^a-1)=4^{d+1}(2^b-1).
$$
Thus $2^P-3^K=4^{d+1}-3^{d+1}$ with
$P=b+2(d+1)$ and $K=a+d+1$. This positive difference
is tiny for powers so large because $b\ge4\cdot3^d$.

This elementary file takes the power gap (`PowerGap.Separation`) as
an argument. The [optional Mathlib proof](results.html#r-power-distance)
now supplies it unconditionally (`CollatzAnalysis.power_gap`). Its
proof uses two of the comparisons from Chapter 2, and the effective
estimate of Lee Marshall at large exponents. The older route via
Rhin’s estimate is still available separately.

In particular, one of two consecutive jumps from the section must
attain **strictly less** than two thirds of its bound in the rescaled
coordinates (`CollatzAnalysis.NoRepeat.consecutive`). This compares
the two jumps with their own upper bounds. The second landing can
still be much bigger than the first start.
-/

namespace Collatz.PowerGap

open Extremal

/-- A lower bound on the relative gap above $3^K$ to any larger power $2^P$ for $K\ge2$. -/
def Separation : Prop :=
  ∀ P K : Nat, 2 ≤ K → 3^K < 2^P → 3^K < 2^K*(2^P-3^K)

/-!
## The small exponents

For each $2\le K<128$ we need check just the first power
of two above $3^K$. We do this by reduction in the kernel.
-/

private theorem finite : ∀ i : Fin 126,
    let K := i.val+2
    let p := (3^K).log2+1
    3^K < 2^K*(2^p-3^K) := by decide +kernel

theorem small {P K : Nat} (h : 2 ≤ K) (lt : K < 128) (s : 3^K < 2^P) :
    3^K < 2^K*(2^P-3^K) := by
  have check := finite ⟨K-2,by omega⟩
  dsimp only at check
  rw [Nat.sub_add_cancel h] at check
  have p := (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3)))).mpr s
  exact Nat.lt_of_lt_of_le check (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) p) _))

/-!
## The large exponents

Past 128, the fourteenth power of $2K$ is strictly below $2^K$.
At the next step the former increases by a factor at most
$(129/128)^{14}<2$.
-/

theorem exponential {K : Nat} (h : 128 ≤ K) : (2*K)^14 < 2^K := by
  induction h with
  | refl => decide
  | @step k hk ih =>
    change 128 ≤ k at hk
    have grow := Nat.pow_le_pow_left
      (show 128*(2*(k+1)) ≤ 129*(2*k) by omega) 14
    rw [Nat.mul_pow 128,Nat.mul_pow 129] at grow
    have ratio := Nat.mul_lt_mul_of_pos_right
      (show 129^14 < 128^14*2 by decide)
      (Nat.pow_pos (show 0 < 2*k by omega) (n:=14))
    apply Nat.lt_of_mul_lt_mul_left (a:=128^14)
    calc
      128^14*(2*(k+1))^14 ≤ 129^14*(2*k)^14 := grow
      _ < 128^14*2*(2*k)^14 := ratio
      _ < 128^14*2*2^k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 128^14*2^(k+1) := by rw [Nat.pow_succ 2 k,Nat.mul_assoc,Nat.mul_comm 2]

theorem limits {P K : Nat} (h : 128 ≤ K) (s : 3^K < 2^P)
    (fail : 2^K*(2^P-3^K) ≤ 3^K) : K < P ∧ P ≤ 2*K := by
  have below : 2^K < 2^P := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_left (by decide) _) s
  refine ⟨(Nat.pow_lt_pow_iff_right (by decide)).mp below,?_⟩
  have p : 2^P-3^K ≤ 3^K := Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) fail
  have up : 2*3^K ≤ 4^K := by
    rw [show K=3+(K-3) by omega,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  rw [show 4=2^2 from rfl,← Nat.pow_mul] at up
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)

/-!
## Comparing the two differences

The critical step is to bound $K$ from below in terms of the
**second** jump's fall count. If $d\ge1$, then $P\ge8(d+1)$.
As $3^K>2^{P-1}$, we have $K\ge4(d+1)$. This suffices since
$(3/2)^4>4$. If $d=0$, the proposed difference is just 1.
-/

theorem length_low (d n : Nat) : 4*3^d ≤ length d n := by
  unfold length
  grind

private theorem cube (d : Nat) : 3*(d+1+1) ≤ 2*3^(d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ 3 (d+1)]
    omega

theorem distance {d K P n : Nat} (pe : P=length d n+2*(d+1))
    (eq : 2^P+3^(d+1) = 3^K+4^(d+1)) :
    3^K < 2^P ∧ 2^K*(2^P-3^K) ≤ 3^K := by
  have h := Nat.pow_lt_pow_left (show 3 < 4 by decide) (Nat.succ_ne_zero d)
  constructor
  · omega
  have diff : 2^P-3^K = 4^(d+1)-3^(d+1) := by omega
  rw [diff]
  cases d with
  | zero =>
    change 2^K*1 ≤ 3^K
    rw [Nat.mul_one]
    exact Nat.pow_le_pow_left (by decide) _
  | succ j =>
    let m := j+1+1
    have high : 8*m ≤ P := by
      have l := length_low (j+1) n
      have r := cube j
      unfold m
      omega
    have pb : 4^m ≤ 2^(P-1) := by
      rw [show 4=2^2 from rfl,← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold m at *; omega)
    have lt : 2^(P-1) < 2^(2*K) := by
      have twice : 2^P=2^(P-1)*2 := by
        rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by unfold m at *; omega)]
      rw [Nat.pow_mul]
      have r := Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) K
      unfold m at pb
      rw [twice] at eq
      have p := Nat.pow_pos (by decide : 0 < 3) (n:=j+1+1)
      omega
    have k : 4*m ≤ K := by
      have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp lt
      omega
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) ?_
    change 2^K*4^m ≤ 3^K
    rw [show K=4*m+(K-4*m) by omega,Nat.pow_add 2,Nat.pow_add 3,
      Nat.mul_right_comm, Nat.pow_mul 2 4,Nat.pow_mul 3 4,← Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)

theorem equation {a d n y w : Nat} (hit : 4*y+1=3^(a+2))
    (base : y = 2+9*4^d*w) (len : 2^length d n = 1+3^(d+1)*w) :
    2^(length d n + 2*(d+1))+3^(d+1) = 3^(a+d+1)+4^(d+1) := by
  rw [Nat.pow_add 3 a,base] at hit
  rw [Nat.pow_add 2,Nat.pow_mul,show 2^2=4 from rfl,len,
    Nat.add_assoc, Nat.pow_add 3 a,Nat.pow_succ 4 d,Nat.pow_succ 3 d]
  have e := congrArg (fun v => 3^d*v) hit
  grind

/-- A pure terminal power can never start a perfect jump.
The one external input here is the power separation inequality. -/
theorem incompatible (sep : Separation) {y a d : Nat} (low : 2 ≤ a)
    (hit : 4*y+1=3^(a+2)) : ¬ Family y d := by
  rintro ⟨n,w,b,l,_⟩
  obtain ⟨lt,le⟩ := distance rfl (equation hit b l)
  exact Nat.not_lt_of_ge le (sep _ _ (by omega) lt)

end Collatz.PowerGap
