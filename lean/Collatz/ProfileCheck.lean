import Collatz.RecoveryRows

/-!
# The last four rows can all miss

At five bits the last row supplied the missing record.
At larger bit lengths, could the last row alone correct
every error? Or perhaps the last few rows?

Let $N=2^{46}$. At step 57 the start $N-5$ reaches
$y=659595565270016$. It has 38 rises. We will check that
the best profile is $P=3^{38}$. The comparison with
the inverse prediction then comes down to
$$
                         2^{11}y=P+679 .
$$
So the prediction misses, and its estimate for the least
start is exactly $N$. The [per-rise bound](results.html#r-last-rows)
confines **all** possible visits by time 57 to the last
19 rows. On checking them we find exactly one visit, the
one we started with. The true least start is five smaller
than the estimate.

## How to bound a profile without computing it

To test $P_n(y)\le b$ (`Multiplier.profileLe`), return
true immediately when $3^n\le b$. Otherwise check the
empty path, then test both possible last steps.

* For an even input check $P_{n-1}(2y)\le b$.
* An odd input is possible only for $y\equiv2\bmod3$.
  Check the profile at $(2y-1)/3$ against $\lfloor b/3\rfloor$.

The second test uses a lower cap since the last rise
multiplies the profile contribution by three. Each large
cap can cut off a whole subtree. For the stated example
we already have a path attaining the proposed cap. One
successful upper check thus proves equality.
-/

namespace Collatz.Multiplier

open FirstRows

def profileLe : Nat → Nat → Nat → Bool
  | 0, _, b => decide (1≤b)
  | n+1, y, b =>
      if 3^(n+1)≤b then true
      else decide (2^(n+1)≤b) && profileLe n (2*y) b &&
           (if y%3=2 then profileLe n (prior y) (b/3) else true)

theorem profileLe_iff (n y b : Nat) : profileLe n y b=true ↔ profile n y≤b := by
  induction n generalizing y b with
  | zero => simp [profileLe,profile]
  | succ n ih =>
    rw [profileLe]
    split
    · rename_i h
      exact iff_of_true rfl (Nat.le_trans (profile_bounds ..).2 h)
    simp only [Bool.and_eq_true, decide_eq_true_eq, ih, profile, Nat.max_le]
    split
    · rw [ih];omega
    simp

theorem cap46 :
    profileLe 57 659595565270016 (3^38)=true := by
  decide +kernel

/-!
## A discrepancy of five

The Lean names `Multiplier.source46` and `Multiplier.target46`
denote the actual start and target. Once the profile bound
is known the remaining check inspects only $19\cdot58$
candidate visits. The kernel verifies both checks.

This example concerns the **first arrival** at a specific
height. We make no assertion that this height is a record.
It rules out a general correction using only the last
four rows.

[Chapter 31](Chapter31.html) returns to the size of
this difference as the deadline grows. Its [written
argument](results.html#r-bounded-winners) **[NoLean]**
gives examples with error proportional to the deadline
at suitably chosen table sizes.
The restriction to powers of two is a separate issue.
-/

def source46 := 2^46-5
def target46 := 659595565270016

theorem check46 : walk 57 source46=target46 ∧ oddCount 57 source46=38 := by
  decide +kernel

theorem profile46 : profile 57 target46=3^38 := by
  have q := profile_ge source46 57
  rw [check46.1,check46.2] at q
  exact Nat.le_antisymm ((profileLe_iff ..).mp cap46) q

theorem estimate46 : profileStart 57 target46=2^46 ∧ ¬Predicted (2^46) 57 target46 := by
  rw [predicted_start,profileStart,profile46]
  decide +kernel

theorem strip46 :
    ∀ a : Fin 19, ∀ s : Fin 58, walk s.val (2^46-19+a.val)=target46 →
      2^46-19+a.val=source46 ∧ s.val=57 := by
  decide +kernel

theorem only46 {v s : Nat} (l : v<2^46) (p : s≤57) (e : walk s v=target46) :
    v=source46 ∧ s=57 := by
  have h := (missed_sources estimate46.2 p e).2
  have u : 2^46-19≤v := h
  let a : Fin 19 := ⟨v-(2^46-19),by omega⟩
  have f : 2^46-19+a.val=v := Nat.add_sub_of_le u
  have g := strip46 a ⟨s,Nat.lt_succ_of_le p⟩
  rw [f] at g
  exact g e

theorem least46 : LeastBy 57 target46 source46 ∧ First T (2^46) 57 source46 ∧
    profileStart 57 target46=source46+5 := by
  have d : source46<2^46 := by decide
  refine ⟨⟨⟨57,Nat.le_refl _,check46.1⟩,?_⟩,⟨d,?_⟩,estimate46.1.trans (by decide)⟩
  · intro v s p e
    exact Nat.le_of_not_gt fun b => Nat.ne_of_lt b (only46 (Nat.lt_trans b d) p e).1
  intro s p v l e
  have h := only46 l p (e.trans check46.1)
  exact ⟨h.2,Nat.le_of_eq h.1.symm⟩

end Collatz.Multiplier
