import Collatz.DigitGain
import Collatz.Prefix
import Collatz.Hit

/-!
# Counting the times the digit must be set

Suppose the machine estimate has $m=5$, $\ell=3$ and $B=104$.
The upper and lower demands on the odd count are
$$
       5h\le 3t+104(H+1),\qquad 253t\le401h+253k .
$$
Here $x\le 2^k y$ and $y>0$, with all inputs at least
$2^{15}$. Eliminating $h$ gives
$$
      62t\le41704(H+1)+1265k .
$$
Thus a fixed amount of height buys only a bounded amount
of time when the digit is absent (`Digit.dates`).

On a closed path use $k=0$ and omit the extra piece.
We obtain $31t\le20852H$ (`Digit.frequency`). It is a
constraint on the total number of visits during a lap.
It permits long gaps between successive visits.

## Why the lower bound on the inputs is available

The [small interval proof](Chapter04.html) (`Prefix.reaches20`)
proves convergence through $2^{20}$ in the Lean kernel.
If a positive start fails to reach 1 then every later
state exceeds that threshold (`Digit.counterexample`).
For $x<2^{k+20}$ this same $k$ works at **every** time
(`Digit.visits`). A nontrivial cycle is one such trajectory,
since after a visit to 1 it could only alternate between
1 and 2. This proves the cycle estimate (`Digit.on_cycle`)
once the machine hypothesis is supplied.
-/

namespace Collatz.Digit

theorem dates {b : Nat} {f : Nat → Nat}
    (hb : 0 < b) (agree : Matches b f) (cap : Cap b 5 3 104)
    (lim : ∀ z, f z ≤ T z) {t x k : Nat} (hi : High f t x)
    (size : x ≤ 2^k*orbit f t x) (pos : 0 < orbit f t x) :
    62*t ≤ 41704*(hits b f t x+1)+1265*k := by
  have a := allowance lim hi size pos
  have c := transfer hb agree cap t x
  omega

theorem frequency {b : Nat} {f : Nat → Nat}
    (hb : 0 < b) (agree : Matches b f) (cap : Cap b 5 3 104)
    (lim : ∀ z, f z ≤ T z) {t x : Nat} (hi : High f t x)
    (lap : orbit f t x = x) (pos : 0 < x) :
    31*t ≤ 20852*hits b f t x := by
  have a := allowance (k:=0) lim hi (by simp [lap]) (by rwa [lap])
  have c := close hb agree cap lap
  omega

theorem positive_hits {b : Nat} {f : Nat → Nat} {t x : Nat} :
    0 < hits b f t x ↔ ∃ i < t, bit b (orbit f i x) = 1 := by
  induction t generalizing x with
  | zero => simp [hits,total]
  | succ t ih =>
    change 0 < bit b x + hits b f t (f x) ↔ _
    constructor
    · intro p
      by_cases z : bit b x = 0
      · obtain ⟨i,r,a⟩ := (ih (x:=f x)).mp (by omega)
        exact ⟨i+1,by omega,a⟩
      · exact ⟨0,by omega,show bit b x = 1 by unfold bit at *;omega⟩
    · rintro ⟨i,r,a⟩
      cases i with
      | zero => change bit b x = 1 at a; omega
      | succ i =>
        have := (ih (x:=f x)).mpr ⟨i,by omega,a⟩
        omega

theorem counterexample {x : Nat} (pos : 0 < x) (bad : ¬ Reaches T x 1) (i : Nat) :
    2^20 < walk i x := by
  apply Nat.lt_of_not_ge
  intro l
  exact bad (Reaches.trans ⟨i,rfl⟩ (Prefix.reaches20 _ (walk_pos pos i) l))

theorem visits {b : Nat} (hb : 0 < b) (cap : Cap b 5 3 104)
    {x k : Nat} (pos : 0 < x) (size : x < 2^(k+20)) (bad : ¬ Reaches T x 1) (t : Nat) :
    62*t ≤ 41704*(hits b T t x+1)+1265*k := by
  have big := counterexample pos bad
  refine dates hb (exact_match b) cap (fun _ => Nat.le_refl _) ?_ ?_ (walk_pos pos t)
  · intro i _
    specialize big i
    change 2^15 ≤ walk i x
    omega
  · rw [Nat.pow_add] at size
    exact Nat.le_trans (Nat.le_of_lt size) (Nat.mul_le_mul_left _ (Nat.le_of_lt (big t)))

theorem on_cycle {b : Nat} (hb : 0 < b) (cap : Cap b 5 3 104)
    {x t : Nat} (c : NontrivialCycle x) (lap : walk t x = x) :
    31*t ≤ 20852*hits b T t x := by
  refine frequency hb (exact_match b) cap (fun _ => Nat.le_refl _) ?_ lap c.1
  intro i _
  have big := counterexample c.1 c.avoids_one i
  change 2^15 ≤ walk i x
  omega

end Collatz.Digit