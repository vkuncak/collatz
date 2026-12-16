import Collatz.TwoSided
import Collatz.Adjacent
import Collatz.PowerLift

/-!
# Can several climbs beat the one-climb exponent?

The first climb from $2^r-1$ ends at $3^r-1$. Its exponent in the
**size of the start** tends to $\log_2 3=1.58496\ldots$. Time
still counts applications of the original shortcut $T$.

**Open question** Is there a fixed $\epsilon>0$ and an unbounded
sequence of starts $x$ for which some iterate of $T$ exceeds
$x^{1.585+\epsilon}$? We allow a different time for each $x$. The Lean statement is (`Coordinated.BeyondOneClimb`).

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

/-- Some rational exponent strictly above 317/200 is exceeded along orbits
from arbitrarily large starts. Integer powers avoid real arithmetic. -/
def BeyondOneClimb : Prop :=
  ∃ a b : Nat, 0 < b ∧ 317 * b < 200 * a ∧
    ∀ N : Nat, ∃ x t : Nat, 0 < x ∧ N ≤ x ∧ x^a < (walk t x)^b

theorem score_base {a b x t k p q : Nat} (base : 2^a ≤ 3^b)
    (pos : 0 < x) (size : x ≤ 2^k)
    (win : b*(p*t+q*k) < a*(p*oddCount t x)) :
    x^(p+q) < (walk t x)^p := by
  have big : 2^(p*t+q*k) < 3^(p*oddCount t x) := by
    apply Nat.lt_of_not_ge
    intro bad
    have large := Nat.pow_le_pow_left bad b
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ b, Nat.mul_comm (p*t+q*k) b] at large
    have c := Nat.pow_le_pow_left base (p*oddCount t x)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at c
    exact Nat.not_lt_of_ge (Nat.le_trans c large) (Nat.pow_lt_pow_right (by decide) win)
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

theorem score {x t k p q : Nat} (pos : 0 < x) (size : x ≤ 2^k)
    (win : 53*(p*t+q*k) < 84*(p*oddCount t x)) :
    x^(p+q) < (walk t x)^p := by
  exact score_base (by decide : 2^84 ≤ 3^53) pos size win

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
$x^{\log_2 3}\,(9/8)^n$. The statement `Coordinated.gain` below uses the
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

**What the proof checks.** The example gives one success. The
separate implication (`Coordinated.unbounded_of_hits`) says what
would follow from successes at arbitrarily large block counts.
The lower bound on the starting size ensures that the starts
themselves grow.
-/

/-- The explicit starting integer used to test fourteen consecutive blocks. -/
def seed := 394071981061160176502396635572488461072534024194876561084989397864441855
/-- The position of the single even input in each block of twenty, counting from zero. -/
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
## [NoLean] How often do the required words occur?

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

This particular Fourier argument is a paper proof. Chapter 11
gives a stronger count using a different family, checked through
the density and real powers in the companion Mathlib project.
Both exception bounds may still include every $m\le100n$.

**Open question** For arbitrarily large $n$, does even one choice
of $m\le100n$ work? A single success at each such $n$ would
give the desired fixed improvement in the exponent.
-/

/-!
## Moving the first climb in large steps

Take $L=2^{10n}$, so the full parity modulus is $L^2$. Shifting an
exponent by $B=2^{10n-2}$ multiplies the residue by $1+Lu$ for an
odd $u$. After $a$ shifts the factor is simply $1+aLu$ modulo $L^2$.
For the inverse multiplier replace the plus sign by a minus sign,
since the product of these two expressions is 1 modulo $L^2$.

This arithmetic explains the choice of stride in the window argument.
The written proof averages over possible shifts. Here we verify the
linearity that makes the averaging possible.
-/

private theorem lift_linear (L u a : Nat) :
    ∃ v, (1+L*u)^a = 1+L*(a*u)+L^2*v := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨v+(a*u)*u + L*v*u,?_⟩
    rw [Nat.pow_succ,h]
    grind

theorem window_step (n : Nat) (pos : 0 < n) :
    ∃ u : Nat, u%2 = 1 ∧ ∀ a : Nat,
      3^(2^(10*n-2)*a) % 2^(20*n) = (1+2^(10*n)*(a*u)) % 2^(20*n) := by
  obtain ⟨u,odd,h⟩ := PowerLift.period (10*n-3)
  rw [show 10*n-3+1 = 10*n-2 by omega, show 10*n-3+3 = 10*n by omega] at h
  refine ⟨u,odd,?_⟩
  intro a
  obtain ⟨v,hv⟩ := lift_linear (2^(10*n)) u a
  rw [Nat.pow_mul 3,h,hv,show (2^(10*n))^2 = 2^(20*n) by
    rw [← Nat.pow_mul,show 10*n*2 = 20*n by omega],Nat.add_mul_mod_self_left]

/-!
## Why asking for every word costs too much

Keep the first $n-\lfloor3n/20\rfloor$ blocks fixed and vary the rest.
For a given $m$ these words agree for at least $m+17n$ steps. But a
parity prefix of that length identifies at most one start of at most
$m+17n$ bits. Different endings must therefore use different values
of $m$. To cover all the endings takes at least
$16^{\lfloor3n/20\rfloor}$ exponents, already exponential.

Here is the counting principle in a reusable form. Label the $R$
words by $i<R$. Each chooses an exponent $a(i)$ in a window of width
$W$ and a start $x(i)$. We assume that words using the same exponent
have the common prefix, and that an exponent and a start together
determine the label. The lower bound concerns covering **every**
ending. A single successful word would suffice at a given size.
-/

theorem window_lower {R M W n : Nat} {a x : Nat → Nat}
    (inside : ∀ i < R, M ≤ a i ∧ a i < M+W)
    (small : ∀ i < R, x i < 2^(a i+17*n))
    (prefixes : ∀ i < R, ∀ j < R, a i = a j →
      TwoSided.Agree (a i+17*n) (x i) (x j))
    (unique : ∀ i < R, ∀ j < R, a i = a j → x i = x j → i = j) :
    R ≤ W := by
  let f := fun i => a i - M
  have inj : ((List.range R).map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i j hi hj ne eq
    replace hi := List.mem_range.mp hi
    replace hj := List.mem_range.mp hj
    have ai := inside i hi
    have aj := inside j hj
    have same : a i = a j := by unfold f at eq; omega
    apply ne
    apply unique i hi j hj same
    apply TwoSided.interval (prefixes i hi j hj same) (Nat.zero_le _) _ (Nat.zero_le _)
    · simpa [same] using small j hj
    · simpa using small i hi
  have sub : (List.range R).map f ⊆ List.range W := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    have := inside i (List.mem_range.mp hi)
    apply List.mem_range.mpr
    unfold f
    omega
  simpa using inj.length_le_of_subset sub

/-!
## Giving a fall more possible positions

The short initial climb is still the goal. One way to get more freedom
is to make each block 516 steps long. A fall at any offset from 2
through 513 leaves 515 odd inputs and gives 512 choices. Allow 513
bits per block in the start. We still save three bits per fall.

The extra three saved bits give the same factor $9/8$ as before, but
we now spread this gain over more bits. Even allowing $100n$ preliminary
steps, the exponent $149/94$ works. It exceeds $1.585$ by $1/9400$.

### [NoLean] The finite coverage test

The [written argument](results.html#r-phase-test) tests all the choices together through short
sums of complex phases. For one through six blocks with no preliminary
steps, every interval of the required width contains a representative.

**Open question** Does this coverage of every interval continue
for arbitrarily many blocks?

### The conditional gain in Lean

The size and odd-count inequalities in `Coordinated.wide` are explicit
hypotheses. It applies to any word satisfying both of them.
-/

theorem wide {x n m : Nat} (pos : 0 < x) (hn : 0 < n) (cap : m ≤ 100*n)
    (size : x ≤ 2^(m+513*n)) (ones : m+515*n ≤ oddCount (m+516*n) x) :
    x^149 < (walk (m+516*n) x)^94 := by
  exact score (p := 94) (q := 55) pos size (by omega)

/-!
## Checking a whole parity word by one congruence

Instead of guessing $x$ and running the walk, prescribe a list $w$
of input parities, with true for odd. Let $h$ be the number of true
entries. A single test characterizes all starts that follow the list.

$$
 2^{|w|}\ \mid\ 3^h(x+1)+C(w).
$$

To compute $C$, read the list from right to left starting at zero.
Double the running value for each entry. At each even entry also add
three to the power of the number of odd entries already seen.

Why does the test work? The shifted value $x+1$ becomes $3(x+1)/2$
at an odd step and $(x+2)/2$ at an even step. The lowest bit of the
test forces the correct first parity. Once that holds, cancel a
factor of two to obtain the test for the tail starting at $T(x)$.
For example, two odd inputs followed by an even input require
$8\mid9(x+1)+4$, or $x\equiv3\bmod8$. Our example $116507$
satisfies this and lands at $131071$ after those three steps.

The formula also explains why the search splits into separate rows.
Divide by $3^h$ modulo $2^{|w|}$. An even input at time $t$ contributes
$2^t/3^s$ to the divided correction when $s$ earlier inputs were odd.
In the twenty-step construction, $s=19j+i$ for offset $i$ in block
$j$. Earlier choices of the fall positions have disappeared.
-/

/-- Starting at $x$, the successive inputs have the prescribed parities. True
means odd and false means even. -/
def matchesWord : Nat → List Bool → Prop
  | _, [] => True
  | x, b :: w => x % 2 = b.toNat ∧ matchesWord (T x) w

/-- Count the odd inputs in a parity word, independently of its starting integer. -/
def rises : List Bool → Nat
  | [] => 0
  | b :: w => b.toNat + rises w

/-- The additive term in the numerator when we follow $x+1$. Only even steps
introduce a new term. -/
def correction : List Bool → Nat
  | [] => 0
  | true :: w => 2 * correction w
  | false :: w => 2 * correction w + 3 ^ rises w

/-- Divide this integer by $2^{|w|}$ to obtain the endpoint plus one for a matching word $w$. -/
def numerator (x : Nat) (w : List Bool) : Nat :=
  3 ^ rises w * (x+1) + correction w

private theorem first_bit {x : Nat} {b : Bool} {w : List Bool}
    (h : 2 ∣ numerator x (b :: w)) : x % 2 = b.toNat := by
  have odd (a : Nat) : 3^a % 2 = 1 := by
    rw [Nat.pow_mod, show 3%2 = 1 from rfl, Nat.one_pow]
  rw [Nat.dvd_iff_mod_eq_zero, numerator, Nat.add_mod, Nat.mul_mod, odd] at h
  specialize odd (rises w)
  cases b <;> simp [correction] at h ⊢ <;> omega

private theorem cancel_first {x : Nat} {b : Bool} (w : List Bool)
    (p : x % 2 = b.toNat) :
    numerator x (b :: w) = 2 * numerator (T x) w := by
  cases b with
  | false =>
    have e : x+2 = 2*(T x+1) := by
      simp at p
      unfold T
      split <;> omega
    simp [numerator, correction, rises]
    grind
  | true =>
    have e : 3*(x+1) = 2*(T x+1) := by
      simp at p
      unfold T
      split <;> omega
    simp [numerator, correction, rises, Nat.pow_add]
    grind

theorem word_iff (x : Nat) (w : List Bool) :
    matchesWord x w ↔ 2^w.length ∣ numerator x w := by
  induction w generalizing x with
  | nil => simp [matchesWord]
  | cons b w ih =>
    rw [matchesWord, List.length_cons, Nat.pow_succ']
    constructor
    · rintro ⟨p,h⟩
      rw [cancel_first w p]
      exact Nat.mul_dvd_mul_left 2 ((ih _).mp h)
    · intro h
      have p := first_bit (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)
      rw [cancel_first w p] at h
      exact ⟨p,(ih _).mpr ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h)⟩

theorem word_count {x : Nat} {w : List Bool} (h : 2^w.length ∣ numerator x w) :
    oddCount w.length x = rises w := by
  replace h := (word_iff x w).mpr h
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [matchesWord] at h
    rw [List.length_cons, oddCount, h.1, ih h.2, rises]

/-!
## Joining two lists

Appending a suffix with $r$ odd inputs multiplies the earlier correction
by $3^r$. The contribution of the suffix is shifted left by the entire
length of the prefix. This is why we can precompute the two halves of
a search separately when the number of odd inputs in the suffix is fixed.
-/

theorem rises_append (u v : List Bool) :
    rises (u ++ v) = rises u + rises v := by
  induction u with
  | nil => simp [rises]
  | cons b u ih => simp [rises, ih, Nat.add_assoc]

theorem correction_append (u v : List Bool) :
    correction (u ++ v) = 3^rises v * correction u + 2^u.length * correction v := by
  induction u with
  | nil => simp [correction]
  | cons b u ih =>
    cases b <;> simp [correction, ih, rises_append, Nat.pow_add, Nat.pow_succ] <;> grind

/-!
We can now check the same 280 steps a second way. Turn each offset
into a block of twenty Booleans with false at the indicated position.
This time the proof computes the numerator from the word and tests
divisibility. It never needs to step through the trajectory.
-/

/-- Fourteen blocks, each of length twenty, with a single fall at its listed offset. -/
def exampleWord : List Bool :=
  offsets.flatMap fun i => (List.range 20).map fun j => j != i

theorem divisibility_replay : matchesWord seed exampleWord := by
  apply (word_iff seed exampleWord).mpr
  rw [Nat.dvd_iff_mod_eq_zero]
  decide +kernel

end Collatz.Coordinated
