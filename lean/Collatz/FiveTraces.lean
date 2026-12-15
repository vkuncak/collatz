import Collatz.GapGain
import Collatz.OverflowBits
import Collatz.WidthMany

/-!
# Chapter overview

Write a trajectory of the **exact** shortcut (`T`)
in binary. Take the bitwise OR (`Overflow.joined`)
of all values, from $x>0$ through $T^t(x)$. How
many of the low 64 positions can still be zero if
the trajectory has climbed very far?

**Theorem.** If $T^t(x)>2^{128}x$, at least **59**
of those positions are set. There is only one
possibility for five missing positions (`Five.holes`)
$$
                  12,\quad25,\quad37,\quad50,\quad62 .
$$
For arbitrarily large gains, we can keep **exactly
these five** zero (`Five.unbounded`). The number 59
is sharp. The threshold $2^{128}$ is just sufficient.

Now take the **unsigned** loop of
[Chapter 1A](Chapter01A.html). The last sections
show that a 64-bit lap with an overflow has at least
**60** of its 63 usable positions set somewhere
(`Five.sixty`). One more result explains how to reuse
cycle computations at smaller widths. No bound on an
unknown period is assumed.

-/

/-!
# One column can determine many others

By [Chapter 60](Chapter60.html), missing positions
under large gain are spaced at least twelve apart.
Five such positions below 64 require a first one
$b\le15$. This is the reason to examine only small
machines.

Set $r=x\bmod 2^{b+1}$. While position $b$ is zero,
this remainder follows a machine of width $b+1$.
In five particular cases (`Five.listed`) it tells
us a great deal about the **higher** bits of the
exact trajectory.

| $b$ | $r$ | Positions that can still be absent below 64 |
|---:|---:|---|
| 8 | 47 | 8 |
| 10 | 47 | 10 |
| 11 | 91 | 11 |
| 12 | 703 | 12 |
| 12 | 1471 | 12, 25, 37, 50, 62 |

Why does one exact example suffice for each row?
Check that example through step 90 with bit $b$
clear, and take the OR through step 31
(`Five.samples`). Suppose another start has the same
$r$ and also keeps bit $b$ clear through step 90.
At any time $i\le31$ the two low parts agree.
The next 56 readings starting there also agree.
Together they determine at least $b+56\ge64$ bits
of that value (`Digit.same_digits`). Thus all
low 64 bits in the first 32 rows agree with the
example (`Five.transfer`).
-/

namespace Collatz.Five

open Digit Wrap Overflow

def selected (b : Nat) : Prop := b=12 ∨ b=25 ∨ b=37 ∨ b=50 ∨ b=62

instance (b : Nat) : Decidable (selected b) := by unfold selected; infer_instance

def listed (b r : Nat) : Prop :=
  (b=8 ∧ r=47) ∨ (b=10 ∧ r=47) ∨ (b=11 ∧ r=91) ∨
  (b=12 ∧ r=703) ∨ (b=12 ∧ r=1471)

instance (b r : Nat) : Decidable (listed b r) := by unfold listed; infer_instance

def Example (b r y : Nat) : Prop :=
  y%2^(b+1)=r ∧ (joined y 90).testBit b=false ∧
    ∀ c<64, (joined y 31).testBit c=false → c=b ∨ (b=12 ∧ selected c)

instance (b r y : Nat) : Decidable (Example b r y) := by unfold Example;infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem samples {b r : Nat} (h : listed b r) : ∃ y, Example b r y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨283422251175912262824187498856495,by decide +kernel⟩
  · exact ⟨2460705750183496739013178215628847,by decide +kernel⟩
  · exact ⟨4984060980546203876705237509079131,by decide +kernel⟩
  · exact ⟨9107443683806163326938864606118591,by decide +kernel⟩
  exact ⟨1866116674614846535378680877057471,by decide +kernel⟩

variable {b c t x y : Nat}

theorem absent : (joined x t).testBit b=false ↔ ZeroRun b t x := by
  rw [← Bool.not_eq_true,column_spec]
  unfold ZeroRun bit
  exact ⟨fun a i l => by
    have h : walk i x/2^b%2≠1 := fun e => a ⟨i,l,e⟩
    omega,fun a ⟨i,l,e⟩ => by have := a i l;omega⟩

theorem transfer (m : 8≤b) (p : x%2^(b+1)=y%2^(b+1)) (z : ZeroRun b 90 x)
    (v : ZeroRun b 90 y) (w : ZeroRun c 90 x) (l : c<64) : ZeroRun c 31 y := by
  intro i g
  have base : walk i x%2^b=walk i y%2^b := by
    rw [← erase (x:=walk i x) (z i (by omega)),← erase (x:=walk i y) (v i (by omega)),
        z.trace _ (by omega),v.trace _ (by omega),p]
  have e : walk i x%2^(b+56)=walk i y%2^(b+56) := by
    apply same_digits base
    intro j u
    rw [walk,← orbit_add,← orbit_add]
    exact (z _ (by omega)).trans (v _ (by omega)).symm
  rw [← Gap.bit_mod (a:=b+56) (by omega),← e,Gap.bit_mod (by omega)]
  exact w i (by omega)

theorem hit (h : listed b (x%2^(b+1))) (z : ZeroRun b 90 x)
    (w : ZeroRun c 90 x) (l : c<64) : c=b ∨ (b=12 ∧ selected c) := by
  obtain ⟨y,p,a,g⟩ := samples h
  exact g c l (absent.mpr (transfer (by unfold listed at h; omega) p.symm z (absent.mp a) w l))

end Collatz.Five
