import Collatz.TwoSided
import Collatz.Adjacent

/-!
# Can several climbs beat the one-climb exponent?

The first climb from $2^r-1$ ends at $3^r-1$. Its exponent in the
**size of the start** tends to $\log_2 3=1.58496\ldots$. We now ask for
a larger fixed exponent along an unbounded sequence of starts. Time
still counts applications of the original shortcut $T$.

## A test using just three integers

Let the initial number $x>0$ have at most $k$ bits. Among the first
$t$ inputs, let $h$ be odd. Discarding the added ones gives a lower bound

$$
T^t(x) \ge x\,3^h/2^t.
$$

To beat $x^{1+q/p}$, it suffices to have $3^{ph}>2^{pt+qk}$.
Lean uses $3^{53}>2^{84}$ so that one linear inequality suffices.
The conclusion is expressed with integer powers. The argument works
for any ordering of the odd and even steps.
-/

namespace Collatz.Coordinated

theorem score {x t k p q : Nat} (pos : 0 < x) (size : x ≤ 2^k)
    (win : 53*(p*t+q*k) < 84*(p*oddCount t x)) :
    x^(p+q) < (walk t x)^p := by
  have big : 2^(p*t+q*k) < 3^(p*oddCount t x) := by
    apply Nat.lt_of_not_ge
    intro bad
    have b := Nat.pow_le_pow_left bad 53
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ 53, Nat.mul_comm (p*t+q*k) 53] at b
    have c := Nat.pow_le_pow_left (show 2^84 ≤ 3^53 by decide) (p*oddCount t x)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at c
    exact Nat.not_lt_of_ge (Nat.le_trans c b) (Nat.pow_lt_pow_right (by decide) win)
  have g := Nat.pow_le_pow_left (TwoSided.backward t x) p
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm (oddCount t x), Nat.mul_comm t] at g
  have size' := Nat.pow_le_pow_left size q
  rw [← Nat.pow_mul, Nat.mul_comm k] at size'
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(p*t))
  calc
    _ = 2^(p*t) * x^q * x^p := by rw [Nat.add_comm p q, Nat.pow_add, Nat.mul_assoc]
    _ ≤ 2^(p*t) * 2^(q*k) * x^p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size')
    _ < 3^(p*oddCount t x) * x^p := by
      rw [← Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos pos)
    _ ≤ _ := g

/-!
## One fall in twenty

In each block of 20 inputs require one even input, in any of positions
2 through 17, numbered from zero. There are 16 choices. Two successive
falls are separated by at least four rises. Even four rises more than
repay a halving, since $(3/2)^4>2$.

A word with $n$ blocks determines a residue of the start modulo
$2^{20n}$. If its positive representative fits in $17n$ bits, then
after $20n$ steps it exceeds $x^{51/32}$. We can even allow $m$ initial
odd inputs, budget $m$ extra bits and still beat $x^{46/29}$ when
$m\le100n$. Both exponents are strictly above 1.585.
-/

theorem blocks {x n : Nat} (pos : 0 < x) (hn : 0 < n)
    (size : x ≤ 2^(17*n)) (ones : 19*n ≤ oddCount (20*n) x) :
    x^51 < (walk (20*n) x)^32 := by
  exact score (p := 32) (q := 19) pos size (by omega)

theorem with_initial {x n m : Nat} (pos : 0 < x) (hn : 0 < n) (cap : m ≤ 100*n)
    (size : x ≤ 2^(m+17*n)) (ones : m+19*n ≤ oddCount (m+20*n) x) :
    x^46 < (walk (m+20*n) x)^29 := by
  exact score (p := 29) (q := 17) pos size (by omega)

/-- Test the prescribed positions directly on the shortcut walk. -/
def follows (x : Nat) : List Nat → Bool
  | [] => true
  | i :: rest => decide (2 ≤ i ∧ i ≤ 17 ∧ walk i x % 2 = 0 ∧ oddCount 20 x = 19)
      && follows (walk 20 x) rest

theorem follows_count {x : Nat} {w : List Nat} (h : follows x w = true) :
    oddCount (20*w.length) x = 19*w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons i tail ih =>
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ 20, oddCount_add,
        h.1.2.2.2, ih h.2, Nat.mul_succ, Nat.add_comm]

/-!
## Attaching a leading climb

Suppose the first $m$ steps are odd. Write $x+1=2^m z$.
Then $T^m(x)+1=3^m z$. This lets us search for $z$ directly.
If $2^{17n-1}<z<2^{17n}$ then the start has $m+17n$ bits.

There is a useful guarantee even without a cap on $m$. With exactly
$n$ falls in the $m+20n$ steps, the endpoint exceeds
$x^{\log_2 3}\,(9/8)^n$. The statement `gain` below uses the
equivalent sufficient integer comparison. Indeed $x<2^{m+17n}$
implies $x^{\log_2 3-1}<(3/2)^{m+17n}$.
-/

theorem initial_count {x m z : Nat} (h : x+1 = 2^m*z) :
    oddCount m x = m := by
  induction m generalizing x z with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    have par : x % 2 = 1 := by omega
    rw [oddCount, par, Nat.add_comm]
    apply congrArg (· + 1)
    apply ih (z := 3*z)
    rw [Nat.mul_left_comm]
    unfold T
    split <;> omega

theorem attach {x m z : Nat} {w : List Nat} (h : x+1 = 2^m*z)
    (ok : follows (3^m*z-1) w = true) :
    oddCount (m+20*w.length) x = m+19*w.length := by
  have endpt := odd_run_shift h
  rw [oddCount_add, initial_count h, show walk m x = 3^m*z-1 by omega, follows_count ok]

theorem gain {x m n : Nat} (ones : oddCount (m+20*n) x = m+19*n) :
    3^(m+17*n) * 9^n * x ≤ 2^(m+17*n) * 8^n * walk (m+20*n) x := by
  have b := TwoSided.backward (m+20*n) x
  rw [ones] at b
  rw [show 9 = 3^2 by decide, show 8 = 2^3 by decide,
      ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add,
      show m+17*n+2*n = m+19*n by omega, show m+17*n+3*n = m+20*n by omega]
  exact b

/-!
## A reproducible example

A search found this 238-bit start. Its 14 blocks give a 380-bit value
at time 280. The list records only the position of each even input.
`follows_count` proves that a successful test counts exactly 19 odd
inputs per block. The certificate uses only forward computation, so
it can be checked independently of the search.

The theorem `unbounded_of_hits` isolates what is missing. It would
suffice to find a sufficiently short start at arbitrarily large block
counts, with a lower bound to ensure that the starts themselves grow.
The finite example alone cannot do this.
-/

def seed := 394071981061160176502396635572488461072534024194876561084989397864441855
def offsets := [11,7,10,16,12,4,12,10,6,16,6,6,14,12]

theorem replay : follows seed offsets = true := by decide +kernel

theorem example_peak :
    2^237 ≤ seed ∧ seed < 2^238 ∧ 2^379 ≤ walk 280 seed ∧ walk 280 seed < 2^380 ∧
    seed^51 < (walk 280 seed)^32 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have h := follows_count replay
    rw [show offsets.length = 14 from rfl] at h
    have win := blocks (x := seed) (n := 14) (by decide) (by decide) (by decide)
      (Nat.le_of_eq h.symm)
    rw [show 20 * 14 = 280 from rfl] at win
    exact win

theorem unbounded_of_hits
    (hits : ∀ b : Nat, ∃ n m x : Nat, b < n ∧ m ≤ 100*n ∧
      2^(m+17*n-1) ≤ x ∧ x < 2^(m+17*n) ∧ m+19*n ≤ oddCount (m+20*n) x) :
    ∀ B : Nat, ∃ x t : Nat, B < x ∧ x^46 < (walk t x)^29 := by
  intro B
  obtain ⟨n,m,x,hn,cap,lo,hi,h⟩ := hits B
  have lt : B < x := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : B ≤ m+17*n-1)) lo)
  exact ⟨x,m+20*n,lt,with_initial (by omega) (by omega) cap (Nat.le_of_lt hi) h⟩

/-!
## How often do the required words occur?

The accompanying written argument fixes the first offset at 2. It
counts the possible shifted residues $R$ for the remaining blocks.
For most $m$ in a full period modulo $2^{20n-2}$, many of the residues
$3^{-m}R$ modulo $2^{20n}$ fit in the desired interval for $z$.
Here division by three means multiplying by its modular inverse.

For almost every bit length $k$ one can take
$n=\lfloor(\log_2 k)/20\rfloor$ and $m=k-17n$. This gives an
unbounded number of successive climbs and a gain of $(9/8)^n$ over
$x^{\log_2 3}$. The proportion concerns bit lengths, so there is
no prediction that a random start of that length will do this.

The counting theorem is a paper proof. Its exception bound may
include every $m\le100n$. For a fixed improvement in the exponent
we still need to find successes in that short initial interval or
another construction with comparable growth.
-/

end Collatz.Coordinated
