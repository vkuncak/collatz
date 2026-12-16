import Std

/-!
# Chapter overview

**Open question** Does every positive integer eventually reach 1?
The Lean statement is (`CollatzConjecture`).

**What we prove.** Two ways of counting steps lead to equivalent
statements of the conjecture. Starting with 7, the usual rule gives $7\to22\to11$. Since the step from 22 is
forced, we can count those two arrows as a single step from 7
to 11. This shortcut (`T`) is the map we use throughout the book.

This choice of clock matters. The question of reaching 1
(`Reaches`) has the same answer under either convention, but
the value after exactly $t$ steps (`walk`) can change. Later
we will count whole trips between selected numbers as single
steps. Each time we do that we must explain what the new clock
preserves.

For a different question, give every start with $k$ binary
digits the same time $t$. The largest endpoint is $M(k,t)$
(`WordGrowth.M`). It lets us study large climbs without assuming
that the trajectories ever come back down. In Chapter 3 we
compute this maximum for $t\le k$ and investigate what happens
when the clock runs longer.
-/

/-!
# Positive Collatz orbits

Write down a positive integer. If it is even, divide it by two. If it is
odd, multiply by three and add one. Repeat. The **Collatz conjecture**
says that every positive start eventually visits 1. We keep applying the
rule even at 1, so a visit to 1 begins the familiar loop
$1\to4\to2\to1$. No general proof is known.

An odd input always gives an even output. The shortcut map $T$ does the
forced division immediately. Compare the two clocks starting at 7.

| Map | Successive values | Steps to 26 |
| --- | --- | --- |
| ordinary | 7, 22, 11, 34, 17, 52, 26 | 6 |
| shortcut | 7, 11, 17, 26 | 3 |

$$
T(x)=\begin{cases}
x/2 & x\text{ even},\\
(3x+1)/2 & x\text{ odd}.
\end{cases}
$$

In Lean, `Nat` includes 0, `%` computes a remainder,
and division of natural numbers rounds down. Both divisions here are
exact. `def` introduces a definition. `theorem` gives a statement and,
after `:= by`, instructions that build a proof checked by Lean.

We use natural numbers for executable arithmetic. All orbit theorems about
the Collatz problem require positive starts. The value at zero is harmless.
-/

namespace Collatz

/-- The ordinary map, with no division on an odd step. -/
def ordinary (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The shortcut map includes the obligatory halving following an odd step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-!
## From a computation to a conjecture

The notation $f^t(x)$ means “apply $f$ exactly $t$ times to $x$.”
`orbit f t x` implements that instruction. Time zero leaves $x$ alone.
We abbreviate `orbit T` to `walk` throughout the book.

Read `Reaches f x y` as “some time takes $x$ to $y$.” In Lean `∃` means
“there exists” and `∀` means “for every.” In the conjecture the time is
chosen **after** the start. There is no requirement that one time work
for all starts. `Prop` is the type of statements, and `↔` means that
each side implies the other.
-/

/-- Iteration counted in applications of the supplied map. -/
def orbit (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => orbit f t (f x)

/-- The value after exactly $t$ shortcut steps from $x$. For example, `walk 2 7` is 17. -/
abbrev walk := orbit T

/-- Some finite number of applications of $f$ takes $x$ to $y$. Zero steps are allowed. -/
def Reaches (f : Nat → Nat) (x y : Nat) : Prop := ∃ t, orbit f t x = y

/-- Every positive start eventually visits 1 under the chosen map. The time may
depend on the start. -/
def Conjecture (f : Nat → Nat) : Prop := ∀ x, 0 < x → Reaches f x 1

/-- Every positive start reaches 1 under the ordinary rule, where $3x+1$ is one step and halving its result takes another. -/
def CollatzConjecture : Prop := Conjecture ordinary

/-- Every positive start reaches 1 with the forced division included in each odd step. -/
def ShortcutConjecture : Prop := Conjecture T

/-!
A point is periodic if it comes back to itself after a **positive**
number of steps. One return suffices, since the same deterministic rule
then repeats. The shortcut's familiar loop contains just 1 and 2.
A positive periodic point outside that loop would refute the conjecture.
An orbit growing beyond every bound would also refute it.

We will pay particular attention to $S=\{20,47,74,101,\ldots\}$, the
numbers leaving remainder 20 on division by 27. In Lean `InS` expresses
membership. The next chapter explains why it is useful.
-/

/-- A period need not be minimal. Time zero alone does not witness a cycle. -/
def Periodic (f : Nat → Nat) (x : Nat) : Prop :=
  ∃ p, 0 < p ∧ orbit f p x = x

/-- A positive point returning to itself under the shortcut, outside the loop through 1 and 2. -/
def NontrivialCycle (x : Nat) : Prop :=
  0 < x ∧ Periodic T x ∧ x ≠ 1 ∧ x ≠ 2

/-!
**Open question** Does the shortcut have only the positive cycle through 1 and 2?
The Lean statement is (`NoNontrivialCycle`).
-/

/-- The shortcut has no nontrivial positive cycle. -/
def NoNontrivialCycle : Prop := ∀ x, ¬ NontrivialCycle x

/-- A positive point returning to itself under the ordinary rule, outside the loop
through 1, 4 and 2. -/
def NontrivialOrdinaryCycle (x : Nat) : Prop :=
  0 < x ∧ Periodic ordinary x ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4

/-- The full residue class, including its even members. -/
def InS (x : Nat) : Prop := x % 27 = 20

instance (x : Nat) : Decidable (InS x) := inferInstanceAs (Decidable (x % 27 = 20))

theorem T_pos {x : Nat} (hx : 0 < x) : 0 < T x := by
  unfold T
  split <;> omega

/-!
## Cutting a walk in two

The key identity is $f^{i+j}(x)=f^j(f^i(x))$. For example, starting
at 7 we can take three steps to 26, then two to 20, or take all five
at once. The intermediate point makes a witness for `Reaches.trans`.

<details class="proof" markdown="1">
<summary>Proof</summary>

Induct on $i$. If it is zero, both sides are $f^j(x)$. Otherwise take
one step and use the shorter identity at $f(x)$. This explains
`generalizing x` in `orbit_add`. Since adding the times commutes, the
two blocks of steps also commute. In particular, moving forward along a
cycle preserves its period.

</details>
-/

theorem orbit_add (f : Nat → Nat) (i j x : Nat) :
    orbit f (i+j) x = orbit f j (orbit f i x) := by
  induction i generalizing x with
  | zero => simp [orbit]
  | succ i ih => rw [Nat.succ_add, orbit, orbit, ih]

theorem orbit_succ (f : Nat → Nat) (i x : Nat) :
    orbit f (i+1) x = f (orbit f i x) := orbit_add f i 1 x

theorem orbit_comm (f : Nat → Nat) (i j x : Nat) :
    orbit f i (orbit f j x) = orbit f j (orbit f i x) := by
  rw [← orbit_add, Nat.add_comm, orbit_add]

theorem walk_pos {x : Nat} (hx : 0 < x) (i : Nat) : 0 < walk i x := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih => exact ih (T_pos hx)

theorem Periodic.forward {f : Nat → Nat} {x : Nat} (h : Periodic f x) (t : Nat) :
    Periodic f (orbit f t x) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp,by rw [orbit_comm, e]⟩

/-- Every forward point of a periodic orbit leads back to the start. -/
theorem Periodic.back {f : Nat → Nat} {x : Nat} (h : Periodic f x) (t : Nat) :
    Reaches f (orbit f t x) x := by
  obtain ⟨p,hp,e⟩ := h
  have many : orbit f (p*t) x = x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, orbit_add, ih, e]
  refine ⟨p*t-t, ?_⟩
  rw [← orbit_add, Nat.add_sub_of_le (Nat.le_mul_of_pos_left t hp), many]

theorem Reaches.trans {f : Nat → Nat} {x y z : Nat}
    (h : Reaches f x y) (g : Reaches f y z) : Reaches f x z := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i+j,by rw [orbit_add,hi,hj]⟩

/-!
## Does the shortcut change the question?

`reaches_one_iff` says that either clock reaches 1 exactly when the other
one does. We will therefore work in shortcut time unless specified.

<details class="proof" markdown="1">
<summary>Proof</summary>

Expand each shortcut arrow into one or two ordinary arrows. Conversely,
in a finite ordinary walk ending at 1, pair each odd step with the
following division. Its intermediate even value cannot be the final 1.
Every remaining arrow is already a shortcut arrow. This pairing need
not preserve visits to an arbitrary target, as 22 in our table shows.

</details>
-/

theorem shortcut_step (x : Nat) : Reaches ordinary x (T x) := by
  by_cases h : x % 2 = 0
  · exact ⟨1,by simp [orbit, ordinary, T, h]⟩
  · have h' : (3*x+1) % 2 = 0 := by omega
    exact ⟨2,by simp [orbit, ordinary, T, h, h']⟩

theorem shortcut_simulation (x t : Nat) : Reaches ordinary x (walk t x) := by
  induction t generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ t ih => exact (shortcut_step x).trans (ih (T x))

/-- Only the forced halving can be skipped. Its input is even, hence not 1. -/
theorem reaches_one_iff (x : Nat) : Reaches ordinary x 1 ↔ Reaches T x 1 := by
  constructor
  · rintro ⟨t,h⟩
    induction t using Nat.strongRecOn generalizing x with
    | ind t ih =>
      cases t with
      | zero => exact ⟨0,h⟩
      | succ t =>
        have next : Reaches T (T x) 1 := by
          by_cases he : x % 2 = 0
          · have eq : ordinary x = T x := by simp [ordinary,T,he]
            rw [orbit,eq] at h
            exact ih t (by omega) (T x) h
          · have ho : ordinary x = 3*x+1 := by simp [ordinary,he]
            have he' : (3*x+1) % 2 = 0 := by omega
            cases t with
            | zero =>
              rw [orbit,orbit,ho] at h
              omega
            | succ t =>
              have eq : ordinary (ordinary x) = T x := by simp [ordinary,T,he,he']
              rw [orbit,orbit,eq] at h
              exact ih t (by omega) (T x) h
        obtain ⟨j,hj⟩ := next
        exact ⟨j+1,hj⟩
  · rintro ⟨t,h⟩
    have sim := shortcut_simulation x t
    rw [show walk t x = 1 from h] at sim
    exact sim

theorem conjecture_iff : CollatzConjecture ↔ ShortcutConjecture := by
  exact ⟨fun h x hx => (reaches_one_iff x).mp (h x hx),
    fun h x hx => (reaches_one_iff x).mpr (h x hx)⟩

end Collatz
