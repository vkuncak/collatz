import Collatz.WidthExact

/-!
# Many zero columns at once

For $k\ge1$ take the positive integer (`Width.start`)
$$
             x_k=64\frac{2^{25k}-1}{601}-1.
$$
Then $601x_k+665=2^{25k+6}$. We can use
$N=25k+6$ in the preceding section.

For $b>0$ with $b+t<N$, positions
$12,25,37,50,62,\ldots$ stay zero through time
$t$. For $t\ge6$ **only** these positions stay
zero in the indicated range, since all seven
phases have been seen (`Width.exactly`).

We can prescribe a duration and a finite upper
limit on the positions, then choose **one** start
showing the gain at every prefix while missing all
the indicated positions (`Width.many`). Each such
start is an ordinary integer.

## Exercise 61.1

**Statement.** How many steps with all five
of the positions $12,25,37,50,62$ clear does
the formula guarantee for $k=4$?

<details class="proof" markdown="1">
<summary>Solution</summary>

We have $N=106$. The tightest condition is
$62+t<106$, hence $t=43$ steps or 44 values.
There is no assertion about the next step.

</details>
-/

namespace Collatz.Width

open Digit Wrap

variable {b n t x : Nat}

theorem all_seven (p : 0<b) :
    special b ↔ ∀ c∈costs seven, digit 601 c b=0 := by
  rw [← accepted p,works (by decide),test]
  dsimp only
  rw [ite_eq_left (by decide),data.1]
  simp only [List.all_eq_true,beq_iff_eq]

theorem clear (h : 2^n∣601*x+665) (p : 0<b) (s : special b) (l : b+t<n) :
    ZeroRun b t x := by
  intro i u
  rw [record h (by omega)]
  exact (all_seven p).mp s _ (phase_mem i)

theorem exactly (h : 2^n∣601*x+665) (p : 0<b) (u : 6≤t) (l : b+t<n) :
    ZeroRun b t x ↔ special b := by
  refine ⟨?_,fun s => clear h p s l⟩
  intro a
  apply (all_seven p).mpr
  rw [show costs seven=(List.range 7).map phase by decide +kernel]
  intro c e
  obtain ⟨i,v,rfl⟩ := List.mem_map.mp e
  have := List.mem_range.mp v
  rw [← record (b:=b) (i:=i) h (by omega)]
  exact a _ (by omega)

def start (k : Nat) := 64*((2^(25*k)-1)/601)-1

theorem formula {k : Nat} (p : 0<k) :
    0<start k ∧ 601*start k+665=2^(25*k+6) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  obtain ⟨a,p,e⟩ := Wrap.widths j
  rw [start,Nat.pow_add,e]
  omega

theorem family {k : Nat} (p : 0<k) :
    let x := start k
    let n := 25*k+6
    0<x ∧ (∀ i≤n, 729^i*x^7 ≤ 128^i*(walk i x)^7) ∧
    (∀ b>0, special b → ∀ t, b+t<n → ZeroRun b t x) := by
  have d : 2^(25*k+6)∣601*start k+665 := ⟨1,by rw [Nat.mul_one,(formula p).2]⟩
  exact ⟨(formula p).1,fun _ l => gain d l,fun _ l m _ k => clear d l m k⟩

theorem many (B t : Nat) :
    ∃ x>0, (∀ b, 0<b → b≤B → special b → ZeroRun b t x) ∧
      (∀ i≤t, 729^i*x^7 ≤ 128^i*(walk i x)^7) := by
  obtain ⟨p,a,v⟩ := family (Nat.succ_pos (B+t))
  exact ⟨_,p,fun b q g r => v b q r t (by omega),fun i l => a i (by omega)⟩

end Collatz.Width
