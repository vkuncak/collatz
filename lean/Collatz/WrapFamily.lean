import Collatz.Wrapped

/-!
# Seven steps in infinitely many word widths

A loop at nine bits tells us little about larger widths.
Can the effect persist with arbitrarily many bits? Try six
odd steps in a row and then one even step. An odd shortcut
multiplies $x+1$ by $3/2$ until a wrap subtracts $L$.

Choose $x=64a-1$ so the first six inputs are odd. Without a
wrap those steps would end at $729a-1$. We want the **last**
of the six to wrap, landing at $2x=128a-2$. Thus
$$
          729a-1-L=128a-2,\qquad L=601a+1 .
$$
The largest input before wrapping is $486a-1<L$, so this
choice works (`Wrap.six_odd`). Here is the full list
(`Wrap.seven`) in execution order.

$$
\begin{aligned}
64a-1&\to 96a-1\to 144a-1\to 216a-1\\
     &\to 324a-1\to 486a-1\to 128a-2\to 64a-1 .
\end{aligned}
$$
-/

namespace Collatz.Wrap

theorem odd_step {w x : Nat} (parity : x%2=1) (lo : (3*x+1)/2 < 2^(w-1)) :
    step w x = (3*x+1)/2 := by
  rw [step, T, ite_eq_right (by omega), Nat.mod_eq_of_lt lo]

theorem one_wrap {w x : Nat} (parity : x%2=1)
    (high : 2^(w-1) ≤ (3*x+1)/2) (low : (3*x+1)/2 < 2*2^(w-1)) :
    step w x = (3*x+1)/2 - 2^(w-1) := by
  rw [step, T, ite_eq_right (by omega), Nat.mod_eq_sub_mod high, Nat.mod_eq_of_lt (by omega)]

def seven (a : Nat) : List Nat :=
  [64*a-1,96*a-1,144*a-1,216*a-1,324*a-1,486*a-1,128*a-2]

theorem six_odd {w a : Nat} (pos : 0<a) (width : 2^(w-1)=601*a+1) :
    orbit (step w) 7 (64*a-1) = 64*a-1 ∧ ¬ Stops w (64*a-1) := by
  have s1 : step w (64*a-1) = 96*a-1 := by rw [odd_step (by omega) (by omega)]; omega
  have s2 : step w (96*a-1) = 144*a-1 := by rw [odd_step (by omega) (by omega)]; omega
  have s3 : step w (144*a-1) = 216*a-1 := by rw [odd_step (by omega) (by omega)]; omega
  have s4 : step w (216*a-1) = 324*a-1 := by rw [odd_step (by omega) (by omega)]; omega
  have s5 : step w (324*a-1) = 486*a-1 := by rw [odd_step (by omega) (by omega)]; omega
  have s6 : step w (486*a-1) = 128*a-2 := by
    rw [one_wrap (by omega) (by omega) (by omega)]
    omega
  have s7 : step w (128*a-2) = 64*a-1 := by
    rw [step,T, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  constructor
  · simp only [orbit, s1,s2,s3,s4,s5,s6,s7]
  have mem (n : Nat) : orbit (step w) n (64*a-1) ∈ seven a := by
    induction n with
    | zero => exact List.Mem.head _
    | succ n ih =>
      rw [orbit_succ]
      simp [seven] at *
      rcases ih with h|h|h|h|h|h|h <;> rw [h] <;> simp [s1,s2,s3,s4,s5,s6,s7]
  rintro ⟨n,h⟩
  have := mem n
  simp [seven] at this
  omega

/-!
## When is the required number a power of two?

The identity $2^{25}=601\cdot55\,831+1$ gives one example.
Taking powers preserves remainder 1 modulo 601. Thus every
width $w=25j+1$ with $j\ge1$ works (`Wrap.family`).
The first example has width 26 and starts at $3\,573\,183$.
The next widths in this construction are 51 and 76.
[Chapter 61](Chapter61.html) finds every width for
this pattern (`Width.widths`). From width two on, the
answer is $w\equiv1$ or $13\bmod25$. Equivalently
$R_k$ admits this word exactly at positive positions
$k\equiv0$ or $12\bmod25$. Width 64 is excluded for
this particular word.
-/

theorem widths (k : Nat) :
    ∃ a > 0, 2^(25*(k+1)) = 601*a+1 := by
  induction k with
  | zero => exact ⟨55831,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨a,p,e⟩ := ih
    refine ⟨33554432*a+55831,by omega,?_⟩
    rw [Nat.mul_succ 25 (k+1), Nat.pow_add, e]
    omega

theorem family (k : Nat) :
    ∃ x < 2^(25*(k+1)+1), orbit (step (25*(k+1)+1)) 7 x = x ∧ ¬ Stops (25*(k+1)+1) x := by
  obtain ⟨a,p,e⟩ := widths k
  exact ⟨64*a-1, by rw [Nat.pow_succ,e]; omega,six_odd p e⟩

end Collatz.Wrap
