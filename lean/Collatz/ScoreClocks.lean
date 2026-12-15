import Collatz.HighArc
import Collatz.ScoreTree

/-!
# Turning the count into an error bound

Here is the [potential argument](results.html#r-score-arc)
in the Mathlib proof. It adapts
[Nadir's inverse potential](related-work.html#lit-growth).
We want to bound $O$, the sum of $1/x_i$ over odd inputs.
Indeed,
$$
 \log\frac{2^t x_t}{3^h x}=\sum_{i<t,\ x_i\text{ odd}}
       \log(1+1/(3x_i))\le O/3 .
$$
We use natural logarithms. On a block starting at $x$
let $O_i$ be this reciprocal sum through the first $i$
inputs and set
$$
                      W_i=x_i(18/x+O_i).
$$
Initially $W_0=18$. If $W_i\le18$ at a later time,
then $O_i\le18(1/x_i-1/x)$. Such bounds add across
consecutive blocks because the intermediate terms cancel.

Until this happens, an even step halves $W_i$. On an
odd input the new value is
$(3/2+1/(2x_i))(W_i+1)$, at most $(3.17/2)W_i$
since $W_i\ge18$ and $x_i\ge2^{32}$. Now $3.17^3<2^5$.
So by the first time $5h_i\le3i$, the potential must
already have reached 18 or less. This is why we tested
every prefix (`Score.live`).

If $x$ is flagged (`Score.flagged`), take just one step.
The one-step reciprocal cost exceeds the change in
$18/x$ by at most $7.01/x$. We can add this over **all**
flagged inputs by the exercise. If the remaining path is
too short to test the next block, $T(y)\ge y/2$ controls
the unfinished piece. Including both ends, the proof gives
$$
                 O\le 5 A_n+1/300
$$
when all inputs are at least $2^{n+4}$, $n\ge28$.
This finishes the three calculations in the overview.
-/

/-!
# Finding the time of a record from a count of falls

Return to [Chapter 3](Chapter03.html). Fix all $k$-bit
starts, $k\ge64$, and write $M(k,t)$ for the largest
exact value after $t$ shortcut steps (`WordGrowth.M`).
Suppose it beats every earlier column (`BandRecord.Fresh`).
A winning path has no repeated input, and after its
initial step stays above the starting band until the
record (`BandRecord.outside`). Every input is at least
$2^{63}$. Thus `Score.FourThirds` bounds the correction
on this path.

**Every winner uses the minimum possible number of falls
at this time** (`Score.least_falls`). A competitor with
one fewer fall would gain at least a factor three in its
multiplier. The starting band can cost it a factor two,
and the winner's correction costs less than $4/3$.
Their product is less than three.

Write $S_b$ for the latest time possible with at most $b$
falls (`FallClock.latest`), and $P_b(k)$ for the greatest
height with exactly $b$ falls (`FallClock.peakMax`).
For a new peak record,
the first visit to the height $P_b(k)$ occurs at one
of the **last three times** through $S_b$ (`Score.within_two`).
Indeed the first visit uses exactly $b$ falls by
`Score.align`. Three more steps with the same number of
falls would gain a factor $(3/2)^3>2\cdot4/3$.
For $k\ge96$ the sharper factor restores the
[two-time conclusion](results.html#r-score-two).

There is no upper bound on $b$ here. Every statement
in this section concerns exact arithmetic on the
starting band, even when $k=64$.
-/

namespace Collatz.Score

open BandRecord WordGrowth FallClock

def FourThirds : Prop :=
  ∀ {x t : Nat}, 0 < x → (∀ i < t, 2^63 ≤ walk i x) → Simple t x →
    3*(2^t*walk t x) < 4*(3^oddCount t x*x)

theorem ceiling (cap : FourThirds) {k x t : Nat} (hk : 64 ≤ k)
    (record : Fresh k t) (size : bits k x) (win : walk t x = M k t) :
    3*(2^t*walk t x) < 4*(3^oddCount t x*x) := by
  have lo := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 63 ≤ k-1 by omega)) size.1
  refine cap (by omega) ?_ (fun i j l e => simple (by omega) record size win i j l (by omega))
  intro i e
  by_cases a : i=0
  · subst i; exact lo
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
    (outside (by omega) record size win i (by omega) (by omega))

theorem least_falls (cap : FourThirds) {k x z t : Nat} (size : 64 ≤ k)
    (record : Fresh k t) (sx : bits k x) (win : walk t x = M k t)
    (sz : bits k z) : falls t x ≤ falls t z := by
  apply Nat.le_of_not_gt
  intro bad
  have p : 0 < k := by omega
  have c := ceiling cap size record sx win
  have e := (maximum p t).2 _ sz
  rw [← win] at e
  have a := split_count t x
  have b := split_count t z
  have rise := Nat.pow_le_pow_right (by decide : 0<3)
    (show oddCount t x+1 ≤ oddCount t z by omega)
  have low := Nat.le_trans (Nat.mul_le_mul_right z rise)
    (Nat.le_trans (TwoSided.backward t z) (Nat.mul_le_mul_left (2^t) e))
  rw [Nat.pow_succ',Nat.mul_assoc] at low
  have half : 2^k = 2^(k-1)*2 := by
    conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
  have := sx.2
  have := sz.1
  have h := Nat.mul_lt_mul_of_pos_left (show x < 2*z by omega)
    (Nat.pow_pos (by decide : 0<3) (n:=oddCount t x))
  rw [Nat.mul_left_comm] at h
  omega

theorem align (cap : FourThirds) {k : Nat} (size : 64 ≤ k) (b : Nat) :
    Aligned k b := by
  intro t x record sx win
  rw [latest_iff (by omega)]
  constructor
  · exact fun h => ⟨x,sx,h⟩
  rintro ⟨z,sz,h⟩
  exact Nat.le_trans (least_falls cap size record sx win sz) h

theorem three_later {t u x z : Nat} (same : falls t x = falls u z)
    (extra : t+3 ≤ u) (beats : walk u z ≤ walk t x) :
    27*(3^oddCount t x*z) ≤ 8*(2^t*walk t x) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le extra
  have a := split_count t x
  have b := split_count (t+3+d) z
  have e := Nat.le_trans (TwoSided.backward (t+3+d) z) (Nat.mul_le_mul_left _ beats)
  rw [show oddCount (t+3+d) z = d+(3+oddCount t x) by omega,
      show 2^(t+3+d)=2^(d+(3+t)) by congr 1; omega, Nat.pow_add, Nat.pow_add 3 3,
      Nat.pow_add, Nat.pow_add 2 3, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_assoc (2^d), Nat.mul_assoc (2^3)] at e
  have g := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ g) e) (Nat.two_pow_pos _)

theorem within_two {k b : Nat} (cap : FourThirds) (size : 64 ≤ k)
    (high : ∀ j, j < b → peakMax k j < peakMax k b) :
    ∃ t, t ≤ latest k b ∧ latest k b ≤ t+2 ∧ M k t = peakMax k b ∧
      ∀ i, i < t → M k i < peakMax k b := by
  have hk : 0 < k := by omega
  have ok := align cap size b
  obtain ⟨t,le,hit,early,all⟩ := ok.simultaneous hk (Nat.le_refl _) high
  obtain ⟨x,sx,w⟩ := (maximum hk t).1
  have fx := all _ sx w.symm
  have val := (peak_spec hk b).2 x _ sx fx
  refine ⟨t,le,?_,by omega,early⟩
  obtain ⟨z,sz,u⟩ := (latest_spec hk b).1
  have fz := (at_peak z b).1
  by_cases d : t+3 ≤ lastTime z b
  · have v := (peak_spec hk _).2 _ _ sz fz
    have low := three_later (fx.trans fz.symm) d (by omega)
    have h := ceiling cap size (t:=t) (x:=x) (fun i l => Nat.lt_of_lt_of_le (early i l) hit) sx w.symm
    have half : 2^k = 2^(k-1)*2 := by
      conv => lhs; rw [show k = k-1+1 by omega, Nat.pow_succ]
    have := sx.2
    have := sz.1
    have g := Nat.mul_lt_mul_of_pos_left (show x < 2*z by omega)
      (Nat.pow_pos (by decide : 0<3) (n:=oddCount t x))
    rw [Nat.mul_left_comm] at g
    omega
  · omega

end Collatz.Score
