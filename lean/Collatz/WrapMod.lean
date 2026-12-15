import Collatz.DigitShadow
import Collatz.WrapZero

/-!
# The shortcut modulo a power of two

Another natural program keeps the least nonnegative
representative $0\le r<2^k$ and replaces it by
$$
                R_k(r)=T(r)\bmod 2^k
$$
(`Wrap.reduced`). Here we evaluate $T$ exactly, including
the division, before keeping $k$ bits. Lean defines the
formula on all natural numbers so we can also use it for
the first step from a larger input.

| Calculation | Map after one step |
|---|---|
| Wrap the numerator at 32 bits, then halve | $W_{32}=R_{31}$ |
| Wrap the numerator at 64 bits, then halve | $W_{64}=R_{63}$ |
| Halve exactly and keep 64 bits | $R_{64}=W_{65}$ |

Why the extra bit? The division discards the low bit.
The top bit of the answer came from one place higher
in the numerator. For example, at $x=6148914691236517205$
the numerator is $2^{64}$. Unsigned 64-bit execution
returns **zero** immediately. With exact division
followed by reduction modulo $2^{64}$ we obtain
$2^{63}$ and then reach **one** at step 64
(`Wrap.two_widths`).

**Theorem.** The formula for $R_k$ is precisely $W_{k+1}$
(`Wrap.reduced_eq`). The two domains can differ, since
the machine may start anywhere below $2^{k+1}$. After
one step it is below $2^k$. Thus termination on every
$k$-bit residue (`Wrap.AllExit`) is equivalent to
termination on every $(k+1)$-bit machine input
(`Wrap.all_exit`). The number of starts reaching each
exit still depends on which domain we count.

-/

/-!
## Why the representative matters

Ordinary $T$ does not define a function on residue
classes modulo $2^k$ alone. For $k\ge1$ the numbers
0 and $2^k$ have the same residue. Their next values
are 0 and $2^{k-1}$ (`Wrap.representatives`).
We choose the representative afresh at every step.

For example $5\to8\to4$ under exact $T$. Under $R_3$
we instead get $5\to0\to0$ (`Wrap.two_steps`).
In particular, iterating the reduced map can give
a different result from reducing the exact endpoint.

**What still agrees?** A single division can cost just
one bit of precision. Starting from the same integer,
after $i$ steps the two results agree in the low $j$
bits whenever $i+j\le k+1$ (`Wrap.low_agreement`).
In the example at $i=2$ the answers 4 and 0 still
have the same two low bits. The same reasoning lets
[Chapter 4](Chapter04.html) treat many exact starting
values at once.
-/

namespace Collatz.Wrap

def reduced (k x : Nat) : Nat := T x % 2^k

def AllExit (k : Nat) : Prop :=
  ∀ x<2^k, ∃ i, orbit (reduced k) i x≤1

theorem reduced_eq (k : Nat) : reduced k = step (k+1) := rfl

theorem all_exit (k : Nat) : AllExit k ↔ ∀ x<2^(k+1), Stops (k+1) x := by
  constructor
  · intro h x _
    obtain ⟨i,v⟩ := h (step (k+1) x) lower
    exact ⟨i+1,v⟩
  intro h x s
  exact h _ (Nat.lt_of_lt_of_le s (Nat.pow_le_pow_right (by decide) (by omega)))

theorem representatives (k : Nat) :
    2^(k+1)%2^(k+1)=0 ∧ reduced (k+1) 0=0 ∧ reduced (k+1) (2^(k+1))=2^k := by
  have p := Nat.two_pow_pos k
  refine ⟨Nat.mod_self _,by simp [reduced,T],?_⟩
  rw [reduced,T,Nat.pow_succ,ite_eq_left (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem low_agreement (k i j x : Nat) (room : i+j≤k+1) :
    orbit (reduced k) i x%2^j=walk i x%2^j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [orbit_succ,walk,orbit_succ T,reduced,Nat.mod_mod_of_dvd _
      (Nat.pow_dvd_pow 2 (by omega : j≤k)),Digit.next_low,Digit.next_low j (orbit T i x),
      ih _ (by omega)]

theorem two_steps :
    reduced 3 5=0 ∧ orbit (reduced 3) 2 5=0 ∧ walk 2 5%2^3=4 := by
  decide +kernel

theorem two_widths :
    let x := 6148914691236517205
    step 64 x=0 ∧ reduced 64 x=2^63 ∧ orbit (reduced 64) 64 x=1 := by
  decide +kernel

/-!
## Can a positive representative reach zero?

The answer depends only on whether $k$ is odd.
From $0<x<2^k$ the positive value $T(x)$ is
strictly below $2\cdot 2^k$. To reach zero in
one step, it must be exactly $2^k$. An even
input is too small. An odd one must satisfy
$$
                   3x+1=2^{k+1}
$$
(`Wrap.direct_zero`). Powers of two alternate
between 1 and 2 modulo 3.

* For even $k$, the right hand side is 2 modulo 3.
  No positive representative can reach zero in
  **any** number of steps (`Wrap.even_positive`).
* For odd $k$, the unique direct input is
  $(2^{k+1}-1)/3$ (`Wrap.odd_zero`). For $k=1$
  this is 1, already an exit of the guarded loop.
  The statement concerns the map itself.

For $R_{64}$ the only start reaching zero is 0.
For $R_{63}$ there are **26** such starts, including
0 (`Wrap.representatives63`). The later calculation
of all predecessors of zero (`Wrap.zeros64`)
gives 52 inputs for the unsigned 64-bit program.
Exactly half are below $2^{63}$.
-/

variable {k x : Nat}

theorem direct_zero (s : 0 < x) (l : x < 2^k) :
    reduced k x = 0 ↔ 3*x+1 = 2*2^k := by
  have pos : 0 < T x := by unfold T; split <;> omega
  have bound : T x < 2^k + 2^k := by unfold T; split <;> omega
  unfold reduced
  by_cases h : T x < 2^k
  · rw [Nat.mod_eq_of_lt h]
    unfold T at h
    split at h <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : 2^k ≤ T x),Nat.mod_eq_of_lt (by omega)]
  unfold T at *
  split at h <;> split <;> omega

theorem even_positive (s : 0<x) (l : x<2^(2*k)) (t : Nat) :
    0 < orbit (reduced (2*k)) t x := by
  have residue : 2^(2*k)%3=1 := by
    clear l
    rw [Nat.pow_mul]
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  induction t generalizing x with
  | zero => exact s
  | succ t ih =>
    apply ih _ (Nat.mod_lt _ (Nat.two_pow_pos _))
    apply Nat.pos_of_ne_zero
    intro eq
    have h := (direct_zero s l).mp eq
    omega

theorem odd_zero (k : Nat) :
    let x := (2*2^(2*k+1)-1)/3
    0<x ∧ x<2^(2*k+1) ∧ reduced (2*k+1) x=0 := by
  have residue : 2^(2*k+1)%3=2 := by
    rw [Nat.pow_succ,Nat.pow_mul]
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_right_comm,Nat.mul_mod,ih]
  dsimp
  exact ⟨by omega,by omega,(direct_zero (by omega) (by omega)).mpr (by omega)⟩

theorem representatives63 :
    let zs := (basin 64 16).filter (· < 2^63)
    zs.length = 26 ∧ zs.Nodup ∧
      ∀ x, x ∈ zs ↔ x < 2^63 ∧ Reaches (reduced 63) x 0 := by
  refine ⟨by decide +kernel, by decide +kernel, fun x => ?_⟩
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨a,b⟩ => ⟨b,(zeros64 (by omega : x<2^64)).mpr a⟩,
    fun ⟨b,a⟩ => ⟨(zeros64 (by omega : x<2^64)).mp a,b⟩⟩

/-!
## What happens to the mark at 20 modulo 27?

[Chapter 2](Chapter02.html) marks the numbers congruent to
20 modulo 27 (`InS`). Every positive **exact** trajectory
reaches 1 or a mark. Can we use the same stopping test here?

Start at 703. The first four steps agree. At 3563 the
exact shortcut gives 5345, while $R_{12}$ keeps only
$5345-4096=1249$. From here the two paths separate.

| Rule | Values at steps 5 through 9 |
|---|---|
| Exact $T$ | $5345,8018,4009,6014,3007$ |
| $R_{12}$ | $1249,1874,937,1406,703$ |

At step 8 the exact value $6014=27\cdot222+20$ is marked.
The modular path returns to 703 in nine steps and **never**
visits a mark or either exit (`Wrap.skips_section`).
Consequently a search for the next mark could run forever
if we changed the arithmetic. Chapter 2 uses exact division
and keeps the full result.
-/

theorem skips_section :
    walk 8 703 = 6014 ∧ InS 6014 ∧
    orbit (reduced 12) 9 703 = 703 ∧
    ∀ i, 1 < orbit (reduced 12) i 703 ∧ ¬ InS (orbit (reduced 12) i 703) := by
  have lap : orbit (reduced 12) 9 703 = 703 := by decide +kernel
  refine ⟨by decide, by decide, lap, ?_⟩
  have first : ∀ i : Fin 9,
      1 < orbit (reduced 12) i.val 703 ∧ ¬ InS (orbit (reduced 12) i.val 703) := by
    unfold InS
    decide +kernel
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i < 9
    · exact first ⟨i,l⟩
    rw [show i=9+(i-9) by omega, orbit_add, lap]
    exact ih (i-9) (by omega)

end Collatz.Wrap
