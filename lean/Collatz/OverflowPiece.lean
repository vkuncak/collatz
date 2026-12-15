import Collatz.OverflowArc

/-!
# The price of losing one high bit

At an overflow in the lower half the input $z$ is odd and
the machine output $y$ satisfies
$$
                    2y=3z+1-2^{b+1}<z .
$$
Thus the last multiplier is less than $1/2$, while its
parity predicts $3/2$ (`Overflow.split`). The ratio of
prediction to actual gain on this step exceeds three.
It exceeds the earlier correction, which is below $30/11$.

Consequently a piece of $t$ steps with $h$ odd inputs
ending at its first overflow sends $x$ to a value
strictly below
$$
                 (10/11)(3^h/2^t)x .
$$
The Lean statement `Overflow.one` clears denominators.
We count overflows using `Overflow.count`.
-/

namespace Collatz.Overflow

open Wrap

def lost (b x : Nat) := if T x < 2^b then 0 else 1

def count (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => lost b x + count b n (machine b x)

theorem count_add (b i j x : Nat) :
    count b (i+j) x = count b i x + count b j (orbit (machine b) i x) := by
  induction i generalizing x with
  | zero => simp [count,orbit]
  | succ i ih => rw [Nat.succ_add,count,ih,count,Nat.add_assoc,orbit]

theorem split {b x : Nat} (lo : x < 2^b) (wrap : 2^b ≤ T x) :
    x%2 = 1 ∧ 2*machine b x < x := by
  have r : T x < 2^b * 2 := by unfold T; split <;> omega
  have v : x%2=1 := by unfold T at wrap; split at wrap <;> omega
  have s : T x % 2^b = T x - 2^b := by
    rw [Nat.mod_eq_sub_mod wrap,Nat.mod_eq_of_lt (by omega)]
  change x%2=1 ∧ 2*(T x%2^b) < x
  rw [s]
  unfold T at *
  split <;> omega

theorem inside {b n x : Nat}
    (h : ∀ i < n, T (orbit (machine b) i x) < 2^b) :
    orbit (machine b) n x = walk n x ∧ odds (b+1) n x = oddCount n x ∧ count b n x = 0 := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have s : T x < 2^b := h 0 (by omega)
    have e : machine b x = T x := Nat.mod_eq_of_lt s
    obtain ⟨a,c,d⟩ := ih (x:=machine b x) (fun i l => h (i+1) (by omega))
    rw [orbit,odds_succ,count,d,lost,ite_eq_left s,a,c,e,oddCount]
    exact ⟨rfl,rfl,rfl⟩

theorem lifting {b x n : Nat} (size : x<2^b)
    (clean : ∀ i < n, T (orbit (machine b) i x) < 2^b)
    (wrap : 2^b ≤ T (orbit (machine b) n x)) :
    Cross b n x := by
  constructor
  · intro i l
    rw [← (inside (b:=b) (n:=i) (x:=x) (fun j a => clean j (by omega))).1]
    cases i with
    | zero => exact size
    | succ i => rw [orbit_succ];exact lower
  rw [walk,orbit_succ]
  rwa [(inside clean).1] at wrap

def Gain (b n x : Nat) :=
  (11^count b n x*2^n)*orbit (machine b) n x < (10^count b n x*3^odds (b+1) n x)*x

theorem one (b : Nat) (small : SmallError b) {x n : Nat} (size : x < 2^b)
    (clean : ∀ i < n, T (orbit (machine b) i x) < 2^b)
    (wrap : 2^b ≤ T (orbit (machine b) n x)) :
    Gain b (n+1) x := by
  obtain ⟨e,c,d⟩ := inside clean
  have a := small (lifting size clean wrap)
  have z := (lifting size clean wrap).1 n (Nat.le_refl _)
  rw [← e] at z
  obtain ⟨od,g⟩ := split z wrap
  have h : count b (n+1) x = 1 := by
    rw [count_add,d,count,lost,ite_eq_right (by omega),count]
  have q : odds (b+1) (n+1) x = oddCount n x + 1 := by
    rw [odds_add,c,odds_succ,od]
    rfl
  unfold Gain
  rw [h,Nat.pow_one,Nat.pow_one,q,orbit_succ,Nat.pow_succ 2,Nat.pow_succ']
  rw [← e] at a
  calc
    _ = 11*(2^n*(2*machine b (orbit (machine b) n x))) := by ac_rfl
    _ < 11*(2^n*orbit (machine b) n x) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos _)) (by decide)
    _ < 30*(3^oddCount n x*x) := a
    _ = _ := by rw [show 30=10*3 by decide];ac_rfl

end Collatz.Overflow
