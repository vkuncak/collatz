import Collatz.Dynamics
import Collatz.Trace

/-!
# Chapter overview

If every $x>1$ eventually reaches a smaller positive number,
strong induction proves convergence. The first such time is
called the **stopping time** here. For 7 the first drop is
to 5 after seven shortcut steps. A bounded search
(`Lesson.dropTime?`) run for six steps correctly reports no
answer. The meaning of that report is limited to those six steps.

To check a whole interval we want to avoid repeating the same
argument for every start. A **certificate** is information that
lets Lean verify a claim. For example, on a progression with the
same first few parities, the endpoint is an affine function of
the start. A single comparison of slopes and one endpoint check
can then prove a drop for every member. The branching search
(`Prefix.tree`) subdivides a progression when this test fails.

A second way to save work is to join a path from a smaller
start whose convergence is already known. We will use that
idea again in Chapter 6. At the end we run a different search,
for the starts that can maximize the height in Chapter 3.

Here is the scale of that change. There are $2^{63}$
positive integers with exactly 64 bits. To find the highest
point any of them reaches through step 73, the
[prefix tests](results.html#r-record-tree) leave 37,694
candidates. A [short certificate](results.html#r-maximum-64)
checks the maximum (`BandRecord.maximum64`). The proof
separates the single winning trajectory from the native
computation that checks the upper bound. In
[Chapter 47](Chapter47.html) we revisit the same
example using two fall positions. The new proof
(`FallResidue.maximum64_kernel`) uses kernel reduction
for both bounds.

**How far have we verified convergence?**

The [kernel calculation](results.html#r-verify) below covers
all positive starts through $2^{22}$. In
[Chapter 44](Chapter44.html) a separate compiled calculation
reaches $2^{32}$ (`DropScan.reaches32`). It also proves the
**all-time** peak for this interval. The 64-bit calculation
above bounds a height over 73 steps. It leaves convergence
for that band open in our Lean development. We use the
reported [external computation](related-work.html#lit-computation)
below $2^{71}$ only with its assumption explicit.
-/

/-!
# What can a finite search tell us?

Suppose we want the first time $i$ at which $T^i(x)<x$. A program that
keeps stepping until it finds a decrease needs a termination argument.
Instead, let the caller supply an upper limit $B$. We can then specify
**both** possible answers.

* `some i` means that $i$ is the least successful test and $i \le B$.
* `none` rules out every $i$ from 0 through $B$, inclusive. A later
  success remains possible.

We separate the search from the test. `P : Nat → Bool` is any executable
yes-or-no question about a natural number. The algorithm checks the
shorter interval first. Only if that fails does it test the new endpoint.
Even the interval with bound 0 contains one candidate.
-/

namespace Collatz.Lesson

/-- Search $0$ through $b$, including both ends. Return the first number passing
the test, or `none`. -/
def first? (P : Nat → Bool) : Nat → Option Nat
  | 0 => if P 0 then some 0 else none
  | b+1 => match first? P b with
    | some i => some i
    | none => if P (b+1) then some (b+1) else none

/-- The test succeeds at $i$ within the budget $b$ and fails at every smaller index. -/
def LeastThrough (P : Nat → Bool) (b i : Nat) : Prop :=
  i ≤ b ∧ P i = true ∧ ∀ j, j < i → P j = false

/-!
## One induction for success and failure

The statement `Lesson.first_spec` follows the shape of the result. This way the
inductive hypothesis tells us exactly what we need in either branch.

<details class="proof" markdown="1">
<summary>Proof</summary>

Check 0 directly. If the smaller interval already contains a first hit,
enlarging it preserves that hit and its minimality. Otherwise every
earlier test failed. A successful last test is therefore minimal. If the
last test also fails, split any candidate into the last point or a member
of the smaller interval.

</details>
-/

/-- Either report the least witness or rule out the entire finite interval. -/
theorem first_spec (P : Nat → Bool) (b : Nat) :
    match first? P b with
    | some i => LeastThrough P b i
    | none => ∀ i, i ≤ b → P i = false := by
  induction b with
  | zero =>
    cases h : P 0 <;> simp [first?, LeastThrough, h]
  | succ b ih =>
    rw [first?]
    cases e : first? P b with
    | some i =>
      rw [e] at ih
      change LeastThrough P b i at ih
      exact ⟨Nat.le.step ih.1, ih.2⟩
    | none =>
      rw [e] at ih
      change ∀ i, i ≤ b → P i = false at ih
      cases h : P (b+1) with
      | true =>
        simp only [ite_true]
        exact ⟨Nat.le_refl _, h, fun j hj => ih j (by omega)⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        intro i hi
        by_cases e : i = b+1
        · exact e.symm ▸ h
        · exact ih i (by omega)

/-!
## Two uses of the same algorithm

For a forward search, give `first?` the test “is the value at this step
below its start?” For an inverse search, enumerate
**indices** $k$ and test $F(k)=j$, where $F$ is `indexStep`. The bound in
the second problem measures source size. It has no units of time.

The two searches below are deliberately small. `by decide` evaluates a
decidable proposition, so a wrong numeral prevents the file from building.
To run the two experiments in a fresh Lean file in this project, use
the following commands after building the lesson.

```lean
import Collatz.SearchLab
open Collatz.Lesson

#eval trajectory 7 7   -- [7, 11, 17, 26, 13, 20, 10, 5]
#eval dropTime? 7 6    -- none
#eval dropTime? 7 7    -- some 7
#eval source? 6 1      -- some 1
```

For 7 the least time is seven. For the inverse problem the least
index is one, because $F(0)=0$ and $F(1)=6$.
-/

/-- The earliest time up to $b$ at which the shortcut trajectory is strictly below its own start. -/
def dropTime? (x b : Nat) : Option Nat :=
  first? (fun i => decide (walk i x < x)) b

/-- The least index $k$ through $b$ whose next index is $j$, if such a $k$ exists. -/
def source? (j b : Nat) : Option Nat :=
  first? (fun k => decide (indexStep k = j)) b

theorem one_more_test : dropTime? 7 6 = none ∧ dropTime? 7 7 = some 7 := by decide

theorem forty_seven :
    trajectory 47 6 = [47,71,107,161,242,121,182] ∧ gap 47 = 6 ∧ landing 47 = 182 := by
  decide

/-- One computed branch gives infinitely many inputs to the inverse search. -/
theorem forty_seven_branch (m : Nat) : indexStep (1+64*m) = 6+243*m := by
  have h := (index_branch 1 m (by decide) (by decide)).2
  rw [show gap (point 1) = 6 by decide, show oddCount 6 (point 1) = 5 by decide,
    show indexStep 1 = 6 by decide] at h
  exact h

theorem six_source : source? 6 1 = some 1 := by decide

theorem first_drop {x b i : Nat} (h : dropTime? x b = some i) :
    i ≤ b ∧ walk i x < x ∧ ∀ j, j < i → x ≤ walk j x := by
  have s := first_spec (fun j => decide (walk j x < x)) b
  unfold dropTime? at h
  rw [h] at s
  simpa [LeastThrough] using s

/-!
## Reading a negative answer

To decide if an incoming edge was missed, test the entire finite
interval. The theorem `no_source_iff` justifies both directions of
this test. For instance, $F(0)=0$ and $F(1)=6$. Running
`#eval source? 6 0` gives `none`. With bound 1 the answer becomes
`some 1`. This is also a useful way to debug the order of arguments.

The implementation recomputes $T^i(x)$ for each candidate time $i$.
For a forward search, carrying the current value from step to step
as in `search` avoids that repeated work. For an inverse search the
candidates are different starting values. Later we will exploit the
affine branches to treat many of them at once.
-/

/-- Failure excludes exactly the indices up to and including the search bound. -/
theorem no_source_iff (j b : Nat) :
    source? j b = none ↔ ∀ k, k ≤ b → indexStep k ≠ j := by
  have s := first_spec (fun k => decide (indexStep k = j)) b
  unfold source?
  cases e : first? (fun k => decide (indexStep k = j)) b with
  | none =>
    rw [e] at s
    simp_all
  | some i =>
    rw [e] at s
    change LeastThrough _ b i at s
    have yes : indexStep i = j := of_decide_eq_true s.2.1
    exact ⟨by simp, fun h => False.elim (h i s.1 yes)⟩

/-!
## Exercise 4.1

**Statement.** Suppose that for every $x>1$ there is some time, possibly
depending on $x$, when its orbit goes below $x$. Does that suffice to
prove the conjecture? What about the converse?

<details class="proof" markdown="1">
<summary>Solution</summary>

Use strong induction on the **starting value**. The orbit from 1 has
already succeeded. Otherwise the first smaller value is still positive,
so the induction hypothesis supplies a path from there to 1. Concatenate
the two paths. In the other direction, reaching 1 gives a smaller value
for every $x>1$.

The theorem below proves this equivalence. The hard part is still to
supply a witness time for every start. No finite table in this chapter
does that.

</details>
-/

/-- Universal eventual strict descent above one is equivalent to convergence. -/
theorem descent_iff :
    ShortcutConjecture ↔ ∀ x, 1 < x → ∃ i, walk i x < x := by
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := h x (by omega)
    exact ⟨i, by change walk i x = 1 at hi; omega⟩
  · intro h x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases e : x = 1
      · exact ⟨0, e⟩
      obtain ⟨i, hi⟩ := h x (by omega)
      exact Reaches.trans ⟨i, rfl⟩ (ih _ hi (walk_pos hx i))

end Collatz.Lesson
