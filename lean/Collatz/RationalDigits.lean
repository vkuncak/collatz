import Collatz.Lift

/-!
# Can we recognize a visit by reading digits?

A visit to $S$ (`InS`) means that $n$ leaves remainder $20$ modulo $27$.
Here is a different way to see it. In **base $3/2$** write $2n=3p+a$,
where $a$ is $0$, $1$ or $2$. Put $a$ on the right and repeat with the
smaller number $p$ until reaching zero. For instance,

$$
20 \to 13 \to 8 \to 5 \to 3 \to 2 \to 1 \to 0.
$$

The remainders, read backwards, give $2101121$. These arrows compute
digits. The first shortcut arrow is $20\to10$. We will see that the
suffix $121$ recognizes *every* visit to $S$ and learn to compute that
shortcut arrow directly on digits.

This is the rational base studied by [Eliahou and Verger-Gaugry](related-work.html#lit-coordinates).
The least significant digit contributes $a/2$ to the value and each place
to its left weighs $3/2$ times as much. In Lean `RationalDigits.digits`
takes a width and a number, lists the **least significant digit first**,
and pads with zeros. Thus we can ask for the last three digits without
building a complete numeral.
-/

namespace Collatz.RationalDigits

def digit (n : Nat) : Nat := (2*n) % 3
def parent (n : Nat) : Nat := (2*n) / 3

def digits : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n => digit n :: digits k (parent n)

theorem parent_lt {n : Nat} (h : 0 < n) : parent n < n := by
  unfold parent
  omega

theorem section_iff (n : Nat) : InS n ↔ digits 3 n = [1,2,1] := by
  simp [InS, digits, digit, parent]
  omega

/-!
## How much does a suffix remember?

Two inputs differing by $d$ have the same final digit precisely when
$3$ divides $d$. Write $d=3s$. The difference between their parents
is then $2s$. Since $2$ has no factor of $3$, asking for another $k$
matching digits amounts to asking for $3^k$ to divide $s$.
-/

theorem digits_add_iff (k x d : Nat) :
    digits k (x+d) = digits k x ↔ 3^k ∣ d := by
  induction k generalizing x d with
  | zero => simp [digits]
  | succ k ih =>
    simp only [digits, List.cons.injEq]
    by_cases h : 3 ∣ d
    · obtain ⟨s, rfl⟩ := h
      have a : digit (x + 3*s) = digit x := by unfold digit; omega
      have p : parent (x + 3*s) = parent x + 2*s := by unfold parent; omega
      rw [a, p, ih, Nat.pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]
      simp only [true_and]
      exact ⟨((by decide : Nat.Coprime 3 2).pow_left k).dvd_of_dvd_mul_left,
        fun hs => Nat.dvd_trans hs (Nat.dvd_mul_left _ _)⟩
    · have a : digit (x+d) ≠ digit x := by unfold digit; omega
      have b : ¬3^(k+1) ∣ d :=
        fun hd => h <| Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hd
      simp [a, b]

theorem digits_mod (k x : Nat) : digits k x = digits k (x % 3^k) := by
  have h := (digits_add_iff k (x % 3^k) (3^k * (x / 3^k))).mpr (Nat.dvd_mul_right _ _)
  rwa [Nat.mod_add_div] at h

theorem digits_iff (k x y : Nat) : digits k x = digits k y ↔ x % 3^k = y % 3^k := by
  have f : ∀ a b, a ≤ b → digits k a = digits k b → a % 3^k = b % 3^k := by
    intro a b h eq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨u, rfl⟩ := (digits_add_iff k a d).mp eq.symm
    rw [Nat.add_mul_mod_self_left]
  constructor
  · intro eq
    rcases Nat.le_total x y with h | h
    · exact f x y h eq
    · exact (f y x h eq.symm).symm
  · intro eq
    rw [digits_mod k x, digits_mod k y, eq]

/-!
## Computing the next numeral

At an odd input the new number has parent $n$ and final digit $1$,
so just append $1$. At an even input, how do we halve? This is the
computational part of Question 20 of Eliahou and Verger-Gaugry.
Take the carry rule for adding a numeral to itself from [Marsault and
Sakarovitch](related-work.html#ref-marsault2013) and solve it backwards.

At each position let $n$ and $m$ be the unread parts of the input and
the desired output. Keep $n=2m+c$, initially $c=0$. If $a$ and $b$ are
their next digits, the next carry $c'$ must satisfy

$$
2(c+b)=a+3c'.
$$

Reducing modulo $3$ determines $b$ uniquely in $\{0,1,2\}$. Division
then gives $c'$. Only three carries occur. Each entry below gives
**output digit / next carry**. Read from right to left in the written
numeral, or from the head of the Lean list.

| Carry | Input 0 | Input 1 | Input 2 |
| --- | --- | --- | --- |
| 0 | 0 / 0 | 2 / 1 | 1 / 0 |
| 1 | 2 / 2 | 1 / 1 | 0 / 0 |
| 2 | 1 / 2 | 0 / 1 | 2 / 2 |

For example $2101121$ becomes $0021202$, which spells $10$ after
removing leading zeros. If the input fits in the width, then so does
the output. Indeed when the unread input reaches zero, $0=2m+c$
forces both $m$ and $c$ to be zero.
-/

theorem odd_step {n : Nat} (ho : n % 2 = 1) (k : Nat) :
    digits (k+1) (T n) = 1 :: digits k n := by
  have a : digit (T n) = 1 := by unfold digit T; split <;> omega
  have p : parent (T n) = n := by unfold parent T; split <;> omega
  rw [digits, a, p]

def emit (c a : Nat) : Nat := (2*a + 3 - c) % 3
def carry (c a : Nat) : Nat := (2*(c + emit c a) - a) / 3

theorem column {n m c : Nat} (h : n = 2*m + c) (hc : c < 3) :
    emit c (digit n) = digit m ∧ carry c (digit n) < 3 ∧
    parent n = 2*parent m + carry c (digit n) := by
  unfold carry emit digit parent
  omega

def halve (c : Nat) : List Nat → List Nat
  | [] => []
  | a :: w => emit c a :: halve (carry c a) w

theorem halve_spec (k n m c : Nat) (h : n = 2*m+c) (hc : c < 3) :
    halve c (digits k n) = digits k m := by
  induction k generalizing n m c with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a, b, p⟩ := column h hc
    rw [digits, digits, halve, a, ih _ _ _ p b]

theorem even_step {n : Nat} (he : n % 2 = 0) (k : Nat) :
    halve 0 (digits k n) = digits k (T n) := by
  apply halve_spec
  · unfold T
    rw [ite_eq_left he]
    omega
  · decide

theorem twenty : digits 7 20 = [1,2,1,1,0,1,2] ∧
    halve 0 (digits 7 20) = [2,0,2,1,2,0,0] ∧ T 20 = 10 := by decide

/-!
## Could two states suffice?

Suppose a machine reads from the right, writing one output digit
immediately at each step. After reading two digits it sees the same
third digit, zero, in these three cases.

| Even input | Last three digits | Half | Last three digits of half |
| --- | --- | --- | --- |
| $16$ | $022$ | $8$ | $011$ |
| $14$ | $001$ | $7$ | $122$ |
| $22$ | $012$ | $11$ | $221$ |

Three different answers are required at that column. So the machine
must have three distinguishable states before reading it. The proof
even allows an arbitrary way of forming a state from the first two
digits (`RationalDigits.three_states`). It assumes immediate output
on even inputs. Other reading orders or a delay could change the
question.
-/

theorem three_states {S : Type} (state : Nat → Nat → S) (output : S → Nat → Nat)
    (correct : ∀ n : Nat, n % 2 = 0 →
      output (state (digit n) (digit (parent n))) (digit (parent (parent n))) =
        digit (parent (parent (T n)))) :
    state 2 2 ≠ state 1 0 ∧ state 2 2 ≠ state 2 1 ∧ state 1 0 ≠ state 2 1 := by
  have a : output (state 2 2) 0 = 0 := correct 16 (by decide)
  have b : output (state 1 0) 0 = 1 := correct 14 (by decide)
  have c : output (state 2 1) 0 = 2 := correct 22 (by decide)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e, b] at a
    contradiction
  · rw [e, c] at a
    contradiction
  · rw [e, c] at b
    contradiction

/-!
## What do we learn about a landing?

Knowing the parity, we can tell if the next step reaches $S$. An odd
input must end in $12$, as $13$ does. An even one must end in $112$,
as $40$ does. Both examples go straight to $20$.

The branch still needs the parity. Even an arbitrarily long fixed
suffix cannot supply it. Adding $3^k$ keeps $k$ digits and changes
parity. For instance $20$ and $47$ both end in $121$.
-/

theorem enters (n : Nat) :
    InS (T n) ↔ if n % 2 = 0 then digits 3 n = [2,1,1] else digits 2 n = [2,1] := by
  unfold T
  split <;> simp [InS, digits, digit, parent] <;> omega

theorem opposite (k n : Nat) :
    digits k (n + 3^k) = digits k n ∧ (n + 3^k) % 2 ≠ n % 2 := by
  refine ⟨(digits_add_iff _ _ _).mpr (Nat.dvd_refl _), ?_⟩
  have h : 3^k % 2 = 1 := by rw [Nat.pow_mod]; simp
  omega

/-!
There is an exact rule for a whole path. As in `walk_lift`, add
$2^t m$ to the start to keep the next $t$ parity choices. If there
are $h$ odd steps, the endpoints agree in their last $h$ digits.
**Each extra matching digit costs exactly one matching input digit.**
Indeed the new difference is $3^h m$ and $2^t$ has no factor of $3$.

In particular three odd steps suffice to fix the final membership in
$S$ from the parity word alone. We still have to inspect earlier
prefixes to decide whether this is the *first* visit.
-/

theorem extra_digits (t x m k : Nat) :
    digits (oddCount t x + k) (walk t (x + 2^t*m)) =
        digits (oddCount t x + k) (walk t x) ↔
      digits k (x + 2^t*m) = digits k x := by
  rw [(walk_lift t x m).1, digits_add_iff, digits_add_iff, Nat.pow_add,
    Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0 < 3))]
  have cop : Nat.Coprime (3^k) (2^t) :=
    ((by decide : Nat.Coprime 3 2).pow_left k).pow_right t
  exact ⟨fun h => Nat.dvd_trans h (Nat.dvd_mul_left _ _), cop.dvd_of_dvd_mul_left⟩

theorem three_rises {t x : Nat} (h : 3 ≤ oddCount t x) (m : Nat) :
    InS (walk t (x + 2^t*m)) ↔ InS (walk t x) := by
  rw [section_iff, section_iff, (walk_lift t x m).1]
  have d : 3^3 ∣ 3^(oddCount t x) * m :=
    Nat.dvd_trans (Nat.pow_dvd_pow 3 h) (Nat.dvd_mul_right _ _)
  rw [(digits_add_iff _ _ _).mpr d]

end Collatz.RationalDigits
