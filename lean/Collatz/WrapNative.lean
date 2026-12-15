import Collatz.WrapDrop

/-!
# The 32-bit answer

**Theorem for the unsigned loop.** Every 32-bit input
terminates (`Wrap.terminates32`). The least common deadline
for a strict drop from each input above 1 is **214**
(`Wrap.deadline32`). Several drops can be needed to exit.

We use one compiled computation (`Wrap.checked32`).
Lean checks the reduction to the Boolean test in the preceding
sections. This final equality uses `native_decide` and hence
trusts the compiled evaluation. The zero counts and the
infinite family of loops were proved without this assumption.

## Exercise 1A.1

**Statement.** Suppose the starting value is the largest unsigned 32-bit
integer. Does it exit at 0 or 1? Try to answer without
following the trajectory.

<details class="proof" markdown="1">
<summary>Solution</summary>

It must exit, and $2^{32}-1$ is absent from the complete
list (`Wrap.zeros32`) of starts that reach zero. The only
remaining exit is 1.

</details>
-/

namespace Collatz.Wrap

theorem checked32 : scan 3 (2^29) = true := by native_decide

theorem terminates32 (x : Nat) (_size : x < 2^32) : Stops 32 x :=
  terminates32_of checked32 x

theorem deadline32 (D : Nat) :
    (∀ x < 2^32, 1 < x → ∃ t ≤ D, orbit (step 32) t x < x) ↔ 214 ≤ D := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨t,l,d⟩ := h 1394431 (by decide) (by decide)
    have : 214 ≤ t := Nat.le_of_not_gt fun a => Nat.not_lt_of_ge (late32.2 _ a) d
    omega
  · intro b x _ p
    obtain ⟨i,l,d⟩ := descent32 checked32 p
    exact ⟨i,by omega,d⟩

end Collatz.Wrap
