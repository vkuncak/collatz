import Collatz.DigitLedger
import Collatz.Lift

/-!
# Chapter overview

Read one fixed binary digit of the **exact** shortcut
trajectory (`Digit.bit`). Can watching one bit tell us
anything about the whole orbit? Yes. If this column
eventually repeats with a period, the numbers eventually
repeat as well (`Digit.eventually_periodic`). Yet every
finite string can be observed in this column. We will
construct the starts that produce it (`Digit.encode`).

A second result uses the 64-bit machine only as a tool.
**Every exact start at least $2^{63}$ eventually has bit 63
set.** For example $2^{90}$ already exceeds the threshold,
but has to wait 27 halvings for this digit. The issue is
whether an orbit could stay high and keep skipping the digit
forever. The [sign theorem](Chapter01A.html) for the 64-bit
machine rules that out. The proof of this last step uses
the optional Mathlib development. We first do this
for bit 63. The [general proof](Chapter55.html)
works for every column.

A third question looks at three neighboring bits. Can
positions 63, 62 and 61 keep showing only 001, 010 or
011? We obtain a **sharp** limit of 95 values and an
explicit class of all the starting integers attaining
it (`Band.longest`). If the entire number has to lie
between the same bounds, the limit is 82.

Read this chapter independently of the visit frequency in
[Chapter 52](Chapter52.html). Here we study the information
in a digit over time, without needing a uniform estimate on
the number of odd inputs.
-/

/-!
# Specifying the next digit chooses one more bit of the start

Fix a bit position $b$, numbered from zero. First prescribe
the lower $b$ bits of the start. Next prescribe the readings
of bit $b$ at times $0,\ldots,t-1$ (`Digit.reads`). These
conditions select exactly one class modulo $2^{b+t}$
(`Digit.encode_iff`).

Why? Suppose the first $t$ readings have been fixed by
a representative $x$. Every candidate has the form
$x+2^{b+t}m$. Write $h$ for the number of odd inputs
among those $t$ steps. The [lift identity](Chapter04.html)
(`walk_lift`) gives
$$
 T^t(x+2^{b+t}m)=T^t(x)+2^b3^h m .
$$
The extra multiple of $2^b$ flips bit $b$ exactly when
$m$ is odd, since $3^h$ is odd. So the next reading fixes
one more bit of the start. The rule works even at $b=0$,
when we simply prescribe parities.

This also explains why equal readings forever, together
with equal low $b$ bits, imply equal positive integers
(`Digit.equal_future`). The two numbers agree modulo
arbitrarily high powers of two.
-/

namespace Collatz.Digit

theorem part (b x : Nat) : x%2^(b+1) = x%2^b + 2^b * bit b x := by
  rw [Nat.pow_succ]
  have h := Nat.mod_add_div (x%(2^b*2)) (2^b)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
  exact h.symm

theorem lift_bit (b t x m : Nat) :
    bit b (walk t (x+2^(b+t)*m)) = (bit b (walk t x)+m)%2 := by
  have u : 3^oddCount t x%2 = 1 := by rw [Nat.pow_mod];simp
  rw [Nat.add_comm b t,Nat.pow_add,Nat.mul_assoc,(walk_lift ..).1,
    Nat.mul_left_comm (3^oddCount t x)]
  unfold bit
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mod,
    Nat.mul_mod,u,Nat.one_mul,Nat.mod_mod,Nat.add_mod _ m,Nat.mod_mod]

theorem extend {d y c : Nat} (lo : y < 2^d) (x : Nat) :
    x%2^(d+1) = y+2^d*c ↔ x%2^d=y ∧ bit d x=c := by
  constructor
  · intro e
    have m := congrArg (·%2^d) e
    rw [Nat.pow_succ,Nat.mod_mul_right_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo] at m
    rw [part,m] at e
    exact ⟨m,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel e)⟩
  · rintro ⟨h,k⟩
    rw [part,h,k]

def encode (b r : Nat) (u : Nat → Nat) : Nat → Nat
  | 0 => r%2^b
  | t+1 =>
    let x := encode b r u t
    x + 2^(b+t) * ((u t + bit b (walk t x))%2)

def reads (b r : Nat) (u : Nat → Nat) (t x : Nat) :=
  x%2^b = r%2^b ∧ ∀ i < t, bit b (walk i x) = u i%2

theorem encode_lt (b r : Nat) (u : Nat → Nat) (t : Nat) :
    encode b r u t < 2^(b+t) := by
  induction t with
  | zero => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | succ t ih =>
    rw [← Nat.add_assoc,Nat.pow_succ,encode]
    have a := Nat.mul_le_mul_left (2^(b+t))
      (show (u t + bit b (walk t (encode b r u t)))%2 ≤ 1 by omega)
    dsimp
    rw [Nat.mul_one] at a
    omega

theorem reads_more (b r : Nat) (u : Nat → Nat) (t x : Nat) :
    reads b r u (t+1) x ↔ reads b r u t x ∧ bit b (walk t x)=u t%2 := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨⟨a,fun i p => h i (by omega)⟩,h _ (by omega)⟩
  · rintro ⟨⟨a,h⟩,l⟩
    refine ⟨a,fun i p => ?_⟩
    by_cases e : i=t
    · exact e ▸ l
    exact h i (by omega)

theorem encode_iff (b r : Nat) (u : Nat → Nat) (t x : Nat) :
    x%2^(b+t) = encode b r u t ↔ reads b r u t x := by
  induction t with
  | zero => simp [reads,encode]
  | succ t ih =>
    rw [← Nat.add_assoc,encode,reads_more,← ih]
    dsimp only
    rw [extend (encode_lt ..)]
    refine and_congr_right fun a => ?_
    have q := lift_bit b t (x%2^(b+t)) (x/2^(b+t))
    rw [Nat.mod_add_div,a] at q
    rw [q]
    unfold bit
    omega

theorem same_digits {b n x y : Nat} (base : x%2^b = y%2^b)
    (same : ∀ i < n, bit b (walk i x) = bit b (walk i y)) :
    x%2^(b+n) = y%2^(b+n) := by
  let u := fun i => bit b (walk i y)
  have a (i : Nat) : bit b (walk i y) = u i%2 := by
    unfold u bit
    rw [Nat.mod_mod]
  exact ((encode_iff b y u n x).mpr ⟨base,fun i h => (same i h).trans (a i)⟩).trans
    ((encode_iff b y u n y).mpr ⟨rfl,fun i _ => a i⟩).symm

theorem equal_future {b x y : Nat} (lo : x%2^b=y%2^b)
    (same : ∀ i, bit b (walk i x)=bit b (walk i y)) :
    x = y := by
  have h := same_digits (n:=x+y+1) lo (fun i _ => same i)
  have d : x+y+1 < 2^(b+(x+y+1)) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
  exact h

end Collatz.Digit
