import Collatz.Adjacent
import Collatz.Index

/-!
# Chapter overview

Read an arrow backwards. We know that 47 lands at 182.
Which other numbers in the section $S=27\mathbb N+20$ (`InS`)
have the same first landing (`landing`)? Such a starting number
is a **source** for 182. The prescribed destination is the
**target**. The inverse is a set of choices, even though the
forward rule is a function.

Why care about smaller sources? Suppose $x$ were the smallest
member of $S$ that failed to reach 1. If its trajectory ever
met the trajectory of a smaller positive member of $S$
(`HasSmallerMeeting`), both would then follow the same path,
so $x$ would reach 1 too. The two arrival times may differ.
Sharing a first landing is stronger. Neither path can have
passed an earlier stop.

We start with simple ways to find a smaller source. Later
sections give a finite list of formulas (`MinimumRules.rules`).
Check three questions separately. Does the formula give a
positive integer? Does it give the required **first** landing?
Has every smaller possibility been ruled out?

The last section reverses the question. Start from one
class of indices, $83\bmod128$. Can we predict the index
after two landings (`indexStep`)? [Every target is possible](results.html#r-two-landings)
(`ClassImage.two`). Chapter 7 explains why proving convergence
on this class would still suffice. Restricting the initial
size makes all the difference when asking for a maximum.
-/

/-!
# Adjacent runs agree at the first landing

Imagine picking the smallest member of $S$ that fails to converge.
If another positive member of $S$ is smaller and the two paths meet,
the supposed counterexample disappears by induction. There is a second,
different use for a merger. Two starts sharing the **next landing**
can represent the same outgoing edge. For that purpose we must also
check that neither path passed a stop on the way to the meeting.

The first stop allowing time zero (`entry`) differs from the next landing
(`landing`) by one preliminary step. In symbols, $\mathrm{entry}(T(x))=L(x)$.

For odd $u\equiv8\bmod9$, the first stop from $u$ agrees with that from at
least one of $(u-1)/2$ and $2u+1$ (`adjacent_entry_mod9`). These two
alternatives shorten or lengthen the initial odd run. The residue 8 modulo 9
persists on odd steps, and the first halving from that residue leads to 4
modulo 9. Neither can be a stop. This is why the meeting is early enough to
preserve the first stop.
-/

namespace Collatz

/-- First encounter with 1 or the section, allowing time zero. -/
def entry (x : Nat) : Nat := walk (hitTime x) x

theorem entry_T (x : Nat) : entry (T x) = landing x := rfl

theorem entry_step {x : Nat} (hx : 1 < x) (hs : ¬ InS x) :
    entry x = entry (T x) := by
  obtain ⟨_,hit,first⟩ := first_hit (x := x) (by omega)
  obtain ⟨_,_,stop,least⟩ := gap_spec (x := x) (by omega)
  have pos : 0 < hitTime x := by
    by_cases e : hitTime x = 0
    · rw [e] at hit
      have no : ¬ Stop x := fun h => hs (h.resolve_left (by omega))
      exact (no hit).elim
    · omega
  have left : hitTime x ≤ gap x := Nat.le_of_not_lt (fun lt => first _ lt stop)
  have right : gap x ≤ hitTime x := Nat.le_of_not_lt (fun lt => least _ pos lt hit)
  rw [entry_T,entry,Nat.le_antisymm left right]
  rfl

theorem entry_inS {x : Nat} (hs : InS x) : entry x = x := by
  have hx : 0 < x := by unfold InS at hs; omega
  have zero : hitTime x = 0 := by
    have h : ¬ 0 < hitTime x := fun lt => (first_hit hx).2.2 0 lt (.inr hs)
    omega
  rw [entry,zero]
  rfl

/-- The first r steps are odd. The following step is also safe whether
or not the given run was maximal. -/
theorem entry_run {x r w : Nat} (hx : x%9 = 8) (e : x+1 = 2^r*w) :
    entry x = entry (walk (r+2) x) := by
  induction r generalizing x w with
  | zero =>
    have h : T x%9 = 4 ∨ T x%9 = 8 := by unfold T; split <;> omega
    exact (entry_step (x := x) (by omega) (by unfold InS; omega)).trans
      (entry_step (x := T x) (by omega) (by unfold InS; omega))
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    have next : T x%9 = 8 := by unfold T; split <;> omega
    have tail : T x+1 = 2^r*(3*w) := by
      rw [Nat.mul_left_comm]
      unfold T
      split <;> omega
    exact (entry_step (x := x) (by omega) (by unfold InS; omega)).trans (ih next tail)

/-- All three possible starting residues 8, 17 and 26 modulo 27 work. -/
theorem adjacent_entry_mod9 {u : Nat} (hu : u%9 = 8) (odd : u%2 = 1) :
    entry u = entry ((u-1)/2) ∨ entry u = entry (2*u+1) := by
  obtain ⟨r,w,e,hw⟩ := split_twos_odd (x := (u+1)/2) (by omega)
  have mid : u+1 = 2^(r+1)*w := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have start := entry_run hu mid
  rcases adjacent_merger mid hw (Nat.succ_pos _) with eq | eq
  · have lo : (u-1)/2+1 = 2^r*w := by omega
    rw [eq] at start
    exact .inl (start.trans (entry_run (by omega) lo).symm)
  · have hi : 2*u+1+1 = 2^(r+1+1)*w := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
    rw [eq] at start
    exact .inr (start.trans (entry_run (by omega) hi).symm)

theorem adjacent_entry {u : Nat} (hu : u%27 = 8) (odd : u%2 = 1) :
    entry u = entry ((u-1)/2) ∨ entry u = entry (2*u+1) :=
  adjacent_entry_mod9 (by omega) odd

end Collatz
