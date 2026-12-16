import Collatz.StreamMinimum

/-!
# Chapter overview

A machine with a million states need not have a million gates.
[Chapter 64](Chapter64.html) gives the minimum number of abstract
states. What does it cost to implement their transition rule as
a sequential circuit? We count the binary memory cells separately
from the gates of the Boolean circuit feeding them. Wires,
fan-out, constants and inversion are free. A gate has one Boolean
output, which can be used many times. The upper construction uses
only two-input AND gates and inversion.

Give each state a fixed bit string. In the biggest multiplication
component the multiplier is $q=3^m$, with $m=k$ or $m=\lceil k/2\rceil$.
Every carry $0\le c<q$ occurs. The successor on bit $b$ is
$\lfloor(c+qb)/2\rfloor$ (`Hardware.next`). Consider any one
register. Its stored bit is a function of $c$. Its **new** bit
is a function of $c$ and $b$. Could we just wire it to an old
register or to the incoming bit?

We prove a lower bound for **any** injective state code
(`Hardware.Separates`), then explain a nearly storage-optimal
design with linear gate count. The lower bound assumes one code
per state. Machines that keep several encodings of the same carry
can use different tricks.
-/

/-!
# Why copying old bits cannot work

Let $q=2p+1$. For each carry write down its two possible successors.
For an even carry $2t$ we get $t,t+p$. For an odd carry $2t+1$
we get $t,t+p+1$. These pairs connect the whole interval.
A bit that ignores the input must agree on each pair and is
therefore constant. A bit that ignores the carry must also be
constant, since both input bits can lead to $p$.
-/

namespace Collatz.Hardware

abbrev Register := Nat → Bool
abbrev Signal := Nat → Nat → Bool

def next (q c b : Nat) := (c+q*b)/2

def Separates (q : Nat) (code : List Register) :=
  ∀ x, x<q → ∀ y, y<q → (∀ f ∈ code, f x=f y) → x=y

def predecessor (q x : Nat) :=
  if 2*x<q then (2*x,0) else (2*x-q,1)

theorem onto {q x : Nat} (l : x<q) :
    let p := predecessor q x
    p.1<q ∧ p.2<2 ∧ next q p.1 p.2=x := by
  simp only [predecessor,next]
  split <;> simp <;> omega

variable {q : Nat} {f : Register}

theorem ignores_input (odd : q%2=1) (same : ∀ c, c<q →
    f (next q c 0) = f (next q c 1)) {x : Nat} (l : x<q) : f x=f 0 := by
  let p := q/2
  have eq : q=2*p+1 := by unfold p; omega
  have ev : ∀ t, t≤p → f t=f (t+p) := by
    intro t lt
    have a := same (2*t) (by omega)
    rwa [show next q (2*t) 0=t by simp [next],
      show next q (2*t) 1=t+p by simp [next]; omega] at a
  have low : ∀ t, t≤p → f t=f 0 := by
    intro t lt
    induction t with
    | zero => rfl
    | succ t ih =>
      have a := same (2*t+1) (by omega)
      rw [show next q (2*t+1) 0=t by simp [next]; omega,
        show next q (2*t+1) 1=t+1+p by simp [next]; omega] at a
      exact (ev _ lt).trans (a.symm.trans (ih (by omega)))
  by_cases b : x≤p
  · exact low _ b
  · have m : x-p≤p := by omega
    have h := ev _ m
    rw [Nat.sub_add_cancel (by omega : p≤x)] at h
    exact h.symm.trans (low _ m)

theorem ignores_carry (odd : q%2=1)
    (a : Bool → Bool)
    (same : ∀ c, c<q → ∀ b, b<2 → f (next q c b) = a (b==1))
    {x : Nat} (l : x<q) : f x=f 0 := by
  have m := same (q-1) (by omega) 0 (by decide)
  have n := same 0 (by omega) 1 (by decide)
  have p := same 0 (by omega) 0 (by decide)
  have e : next q (q-1) 0=next q 0 1 := by simp [next]; omega
  rw [e,n] at m
  obtain ⟨s,t,u⟩ := onto l
  rw [← u,same _ s _ t,← show next q 0 0=0 by simp [next],p]
  rcases show (predecessor q x).2=0 ∨ (predecessor q x).2=1 by omega with eq|eq
  · rw [eq]
  · rw [eq]; exact m

end Collatz.Hardware
