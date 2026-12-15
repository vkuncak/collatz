import Collatz.DigitReading
import Collatz.WrapSign

/-!
# Which exact starts follow a machine trace?

Take $w=b+1$ and a starting word $r<2^w$.
Say that $x$ follows the machine for $t$ steps if the
low **$w$ bits** of $T^i(x)$ equal $W_w^i(r)$ for every
$i=0,\ldots,t$ (`Digit.shadow`). This compares remainders.
The exact values may be far larger.

Each machine step predicts the next $b$ low bits. It
also clears bit $b$. Hence we only have to prescribe
the initial word and then $t$ zeros in the chosen
column (`Digit.shadow_iff`). The previous theorem gives
$$
               x\equiv\operatorname{seed}(b,r,t)
                  \pmod{2^{w+t}}.
$$
The equivalence (`Digit.class_iff`) includes what happens
when the machine wraps. A positive start always exists,
since we can add any multiple of the modulus
(`Digit.realize`). We trace the machine map even past
a program exit.

This is a concrete binary form of
[Nashida's path lifting lemma](related-work.html#lit-machine).
Notice the order of the quantifiers. For each length there
is a positive start. The positive start may change with
the length.
-/

namespace Collatz.Digit

def shadow (w t r x : Nat) := ∀ i ≤ t, walk i x % 2^w = orbit (Wrap.step w) i r

def trail (b r i : Nat) := if i=0 then bit b r else 0

def seed (b r t : Nat) := encode b r (trail b r) (t+1)

theorem erase {b x : Nat} (z : bit b x = 0) : x%2^(b+1) = x%2^b := by
  rw [part,z,Nat.mul_zero,Nat.add_zero]

theorem next_low (b x : Nat) : T x % 2^b = Wrap.step (b+1) (x%2^(b+1)) := by
  change Wrap.step (b+1) x = _
  rw [Wrap.numerator _ _ (by omega),Wrap.numerator _ _ (by omega),parity (by omega)]
  split
  · rw [Nat.mod_mod]
  · rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (3*(x%2^(b+1))),
      Nat.mul_mod 3 (x%2^(b+1)),Nat.mod_mod]

theorem shadow_iff {b r : Nat} (t x : Nat) :
    shadow (b+1) t r x ↔
      x%2^(b+1) = r ∧ ∀ i, 0 < i → i ≤ t → bit b (walk i x) = 0 := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    rintro (_|i) p le
    · omega
    have a := h (i+1) le
    rw [orbit_succ] at a
    have s : walk (i+1) x%2^(b+1)<2^b := by rw [a]; exact Wrap.lower
    have e := Nat.div_eq_of_lt s
    rw [Nat.pow_succ,Nat.mod_mul_right_div_self] at e
    exact e
  · rintro ⟨a,z⟩ i l
    induction i with
    | zero => exact a
    | succ i ih =>
      rw [erase (z _ (by omega) l),walk,orbit_succ,orbit_succ,next_low]
      rw [← ih (by omega)]


theorem class_iff {b r : Nat} (size : r < 2^(b+1)) (t x : Nat) :
    x%2^((b+1)+t) = seed b r t ↔ shadow (b+1) t r x := by
  rw [show b+1+t=b+(t+1) by omega,seed,encode_iff,shadow_iff]
  have eq : x%2^(b+1)=r ↔ x%2^b=r%2^b ∧ bit b x = bit b r := by
    have q : r%2^b + 2^b*bit b r = r := (part b r).symm.trans (Nat.mod_eq_of_lt size)
    have v := extend (c:=bit b r) (Nat.mod_lt r (Nat.two_pow_pos b)) x
    rw [q] at v
    exact v
  rw [eq]
  constructor
  · rintro ⟨low,h⟩
    refine ⟨⟨low,?_⟩,fun i p l => ?_⟩
    · simpa [trail,bit,walk,orbit] using h 0 (by omega)
    · simpa [trail,show i≠0 by omega] using h i (by omega)
  · rintro ⟨⟨a,p⟩,h⟩
    refine ⟨a,fun i u => ?_⟩
    cases i with
    | zero => simpa [trail,walk,orbit,bit] using p
    | succ i => simpa [trail] using h (i+1) (by omega) (by omega)

theorem seed_lt (b r t : Nat) : seed b r t < 2^((b+1)+t) := by
  rw [show b+1+t=b+(t+1) by omega]
  exact encode_lt ..

theorem realize {b r : Nat} (size : r < 2^(b+1)) (t m : Nat) :
    shadow (b+1) t r (seed b r t + 2^((b+1)+t) * m) := by
  rw [← class_iff size, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (seed_lt ..)]

theorem shadow_count {b t r x : Nat} (a : shadow (b+1) t r x) :
    oddCount t x = Wrap.odds (b+1) t r := by
  induction t generalizing x r with
  | zero => rfl
  | succ t ih =>
    have e : x%2^(b+1)=r := a 0 (by omega)
    have p : x%2 = r%2 := by rw [← e,parity (by omega)]
    have more : shadow (b+1) t (Wrap.step (b+1) r) (T x) :=
      fun i l => a (i+1) (by omega)
    rw [oddCount,Wrap.odds_succ,p,ih more]

end Collatz.Digit
