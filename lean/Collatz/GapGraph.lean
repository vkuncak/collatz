import Collatz.BitViews

/-!
# Chapter overview

**Theorem about exact arithmetic.** Pick two
binary positions $b$ and $b+j$ in the iterates of
the shortcut (`T`). Suppose that both positions stay
zero (`Digit.ZeroRun`), including at the last value.

* For $1\le j\le11$ **except six**, after 34 values
  every digit between the two is also zero in
  the last value.
* At distance six, $b+7$ values suffice. The time
  really must grow with the position.
* At distance twelve there are fixed positions
  for which even an arbitrarily long wait fails.
  The very same pair allows unbounded multiplicative
  growth during the wait.

For example, if bits 20 and 29 have been clear in
the last 34 values, then the last one is a multiple
of $2^{30}$ plus a remainder below $2^{20}$
(`Gap.closes`). There is no restriction on higher
digits. Number bits from zero, starting with parity.

We use a small calculation on **unsigned** words
to prove this statement for **all** starting sizes.
It also tells us what to look for just before
overflow in a 64-bit computation (`Gap.window64`).
[Chapter 1A](Chapter01A.html) defines that different
map. The last section returns to growth for exact $T$.

-/

/-!
# Keeping the remainder

Write $L=2^b$, $K=2^{b+j}$. As long as the upper
bit stays zero, the low $b+j+1$ bits of the exact
path follow the unsigned map $T\bmod K$
(`Digit.ZeroRun.trace`). Call the low part $y$.
The two zero bits mean $y<K$ and bit $b$ is clear.

Our goal is $y<L$. For as long as it fails, we
must have $2L\le y<K$. For $b\ge3$ keep three
bits below position $b$, using the row
$u=\lfloor y/2^{b-3}\rfloor$. The possible rows
satisfy
$$
16\le u<2^{j+3},\qquad \lfloor u/8\rfloor\bmod2=0.
$$
We use the same graph as in
[Chapter 59](Chapter59.html), with one change.
Reduce both odd successors modulo $2^{j+3}$
(`Gap.wrappedView`). The largest table has
16,384 entries, even when the two positions are
millions of places to the left of the units digit.
-/

namespace Collatz.Gap

def wrappedView (j : Nat) : View :=
  ⟨2^(3+j),fun u => 16≤u && u/8%2==0,fun u => u%2^(3+j)⟩

abbrev active (j : Nat) := (wrappedView j).valid
abbrev live (j : Nat) := (wrappedView j).reaches

def bound (j : Nat) : Nat := match j with
  | 1 => 0
  | 2 => 1
  | 3 => 4
  | 4 => 6
  | 5 => 10
  | 6 => 5
  | 7 => 20
  | 8 => 15
  | 9 => 22
  | 10 => 20
  | _ => 33

def passes (j : Nat) : Bool :=
  let A := (wrappedView j).table (bound j)
  (List.range (2^(3+j))).all fun u =>
    !look A u || (j==6 && !look A (u/2))

def good : Bool := (List.range 11).all fun i => passes (i+1)

variable {b j u v n : Nat}

theorem active_iff : active j u=true ↔ 16≤u ∧ u<2^(3+j) ∧ u/8%2=0 := by
  simp only [active,View.valid,wrappedView,Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,of_decide_eq_true a,c⟩,
    fun ⟨b,a,c⟩ => ⟨decide_eq_true a,b,c⟩⟩

theorem restriction (ok : good=true) (gap : 0<j) (limit : j≤11)
    (h : live j (bound j) u=true) :
    j=6 ∧ live j 5 (u/2)=false := by
  have size := (active_iff.mp (View.valid_of h)).2.1
  have a := List.all_eq_true.mp ok (j-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel gap] at a
  have p := List.all_eq_true.mp a u (List.mem_range.mpr size)
  simp only [View.correct] at p
  unfold live at h
  simp [h] at p
  obtain ⟨rfl,t⟩ := p
  exact ⟨rfl,t⟩

end Collatz.Gap
