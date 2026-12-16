import Collatz.Basic

/-!
# Chapter overview

**Optional detour.** What happens if a program runs the shortcut
loop from [Chapter 1](Chapter01.html) in a fixed number of bits?
We compare three rules. The ordinary shortcut (`T`)
has no size bound. The unsigned machine (`Wrap.step`)
wraps the numerator before division. The modular
variant (`Wrap.reduced`) keeps a specified number
of bits after division. One extra bit in the
numerator makes the last two rules agree.

The program exits at **zero or one** (`Wrap.Stops`).
Finiteness guarantees repetition if execution continues.
A repeated cycle can lie entirely above 1.

* **At 32 bits** every unsigned word exits
  (`Wrap.terminates32`). Four words exit at zero.
* **At 64 bits** exactly 52 inputs reach zero.
  Every word visits a value below $2^{61}$ within
  96 steps (`Band.sharp96`). It can rise again.
* **For exact integers** a finite machine cycle can
  explain large gains without a particular binary
  digit ever appearing during the climb. We will
  return to this connection in the last section.

**Open question.** Does every unsigned 64-bit
word exit? The Lean statement is (`Wrap.AllExit64`).

For a short route read through the first seven-step
example, then the 32-bit answer and the last section.
[Related work](related-work.html#lit-machine) compares
other conventions. The ordinary results in the book
use exact $T$ unless a machine is explicitly named.
You can continue to [Chapter 2](Chapter02.html)
independently.
-/

/-!
# What the division sees

We study this pseudocode with an unsigned $w$-bit variable $x$
and $w\ge 2$. The odd numerator uses the **same width** as $x$.
There is no widening operation before division.

```
while x > 1:
    if x is even: x = x / 2
    else:         x = (3*x + 1) / 2
```

Let $L=2^{w-1}$. The numerator is first reduced modulo
$2^w=2L$. Since it is even, halving then gives
$$
      W_w(x)=T(x)\bmod L.
$$
That identity (`Wrap.numerator`) explains the exponent $w-1$.
It also means that every value **after** a step lies in
$[0,L)$ (`Wrap.lower`). Reducing the final quotient modulo $2^w$
would give a different loop.

We use `Nat` to describe this finite arithmetic and also link
it to actual unsigned Lean operations (`Wrap.step64_eq`).
As in Chapter 1 we can keep tracing a map past an exit.
The program stops as soon as some entry is at most 1.
That is precisely the statement `Wrap.Stops`.
-/

namespace Collatz.Wrap

def step (w x : Nat) : Nat := T x % 2^(w-1)

def Stops (w x : Nat) : Prop := ∃ t, orbit (step w) t x ≤ 1

theorem lower {w x : Nat} : step w x < 2^(w-1) :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem numerator (w x : Nat) (pos : 0 < w) :
    step w x = (if x%2=0 then x else 3*x+1) % 2^w / 2 := by
  have eq : 2^w = 2 * 2^(w-1) := by
    cases w with
    | zero => omega
    | succ n => exact Nat.pow_succ'
  rw [eq, Nat.mod_mul_right_div_self]
  unfold step T
  split <;> rfl

/-- Every input to the unsigned 64-bit loop eventually reaches zero or one. -/
def AllExit64 : Prop := ∀ x < 2^64, Stops 64 x

theorem step64_eq (x : UInt64) :
    (if x % 2 == 0 then x / 2 else (3*x+1) / 2 : UInt64).toNat = step 64 x.toNat := by
  rw [numerator _ _ (by decide)]
  have parity : (x % 2 == 0) = true ↔ x.toNat % 2 = 0 := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod]
    rfl
  simp only [parity]
  split
  · rw [UInt64.toNat_div, Nat.mod_eq_of_lt (UInt64.toNat_lt x)]
    rfl
  · rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_add_mod]
    rfl

theorem safe {w x : Nat} (bound : ∀ t, walk t x < 2^(w-1)) (i : Nat) :
    orbit (step w) i x = walk i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [orbit_succ, ih]
    change T (walk i x) % _ = _
    rw [← orbit_succ T i x, Nat.mod_eq_of_lt (bound (i+1))]

/-!
## A loop that never exits

With nine bits the numerator wraps modulo 512. At 233 the exact
numerator 700 becomes 188, giving 94. That is the one changed
arrow in the following 14-step return (`Wrap.loop9`).

$$
\begin{aligned}
47&\to71\to107\to161\to242\to121\to182\\
  &\to91\to137\to206\to103\to155\to233\to94\to47 .
\end{aligned}
$$

Every entry is above 1. Proving that the list is closed under
the step proves that the loop can never stop.
-/

def ring9 : List Nat := [47,71,107,161,242,121,182,91,137,206,103,155,233,94]

theorem loop9 : orbit (step 9) 14 47 = 47 ∧ ¬ Stops 9 47 := by
  refine ⟨by decide, ?_⟩
  have closed : ∀ x ∈ ring9, 1 < x ∧ step 9 x ∈ ring9 := by decide
  have mem (n : Nat) : orbit (step 9) n 47 ∈ ring9 := by
    induction n with
    | zero => exact List.Mem.head _
    | succ n ih =>
      rw [orbit_succ]
      exact (closed _ ih).2
  rintro ⟨n,h⟩
  exact Nat.not_lt_of_ge h (closed _ (mem n)).1

end Collatz.Wrap
