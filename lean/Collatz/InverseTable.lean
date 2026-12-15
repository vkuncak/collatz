import Collatz.ExactCosts
import Collatz.GapContest
import Collatz.SharpFarey
import Collatz.ModScreen

/-!
# Chapter overview

We want to prove that every positive start through
a given bound reaches 1 under exact `T`. The
[first-drop sieve](Chapter49.html) can discard an
input once it falls below its start. But what if
the trajectory is still growing and a **smaller start**
can already reach one of its states?

For example, start at 81691. It stays above its start
for 20 steps, arriving at 124211. Starting at 77543
gets there in only 12 steps. By induction the smaller
start has already been settled. It takes just one
meeting to settle the larger one.

In this chapter we search for many possible shorter
routes simultaneously. We store the best score rather
than a list of routes (`Competitor.reward`). We will
see why this is a function of the destination modulo
a power of three, and how to include the search in a
table indexed by binary digits. The [machine application](Chapter01A.html)
has an additional size restriction. Here all numerators
are exact.
-/

/-!
# The last odd step

For a path with $h$ odd inputs in $t$ steps use the
[integer score](Chapter48.html) $75235h-47468t$.
An odd step earns 27767 and an even step costs 47468.
Fix the destination $y$ and allow up to $j$ odd
steps on a rival path. We seek the greatest score
$R_j(y)$, allowing the empty path with score zero.

Read a nonempty contender backwards. There must be
a last odd step to earn a positive score. Suppose
$e$ halvings followed it. Undoing them gives
$z=2^e y$. For the odd step to be possible we need
$z\equiv2\bmod3$. Its input is $(2z-1)/3$ (`FirstRows.prior`).
The best score using this choice is
$$
       27767-47468e+R_{j-1}((2z-1)/3).
$$
Take the maximum with zero over all such $e$
(`Competitor.branch`, `Competitor.top`). We have
$R_0=0$. At depth $j$ the answer cannot exceed $27767j$,
so $47468e\ge27767j$ cannot improve it.

Each odd inversion spends just one ternary digit.
Thus $R_j(y)$ depends only on $y\bmod 3^j$
(`Competitor.periodic`). This gives a finite table
even though the question did not limit the number
of even steps.
-/

namespace Collatz.Competitor

open FirstRows InverseTime

def top (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (top f n) (f (n+1))

theorem top_le {n b : Nat} {f : Nat → Nat} :
    top f n ≤ b ↔ ∀ e ≤ n, f e ≤ b := by
  induction n with
  | zero => simp [top]
  | succ n ih =>
    rw [top,Nat.max_le,ih]
    constructor
    · rintro ⟨p,q⟩ e l
      rcases Nat.eq_or_lt_of_le l with rfl|h
      · exact q
      exact p e (by omega)
    exact fun h => ⟨fun e l => h e (by omega),h _ (Nat.le_refl _)⟩

theorem at_top {n e : Nat} (f : Nat → Nat) (p : e ≤ n) : f e ≤ top f n :=
  top_le.mp (Nat.le_refl _) _ p

theorem attains (f : Nat → Nat) (n : Nat) : ∃ e ≤ n, f e=top f n := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨e,l,h⟩ := ih
    rw [top]
    by_cases p : top f n ≤ f (n+1)
    · exact ⟨_,Nat.le_refl _,(Nat.max_eq_right p).symm⟩
    exact ⟨e,by omega,h.trans (Nat.max_eq_left (by omega)).symm⟩

def branch (f : Nat → Nat) (y e : Nat) :=
  let z := 2^e*y
  if z%3=2 then f (prior z)+27767-47468*e else 0

def reward : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, y => top (branch (reward j) y) j

theorem ceiling (j y : Nat) : reward j y ≤ 27767*j := by
  induction j generalizing y with
  | zero => simp [reward]
  | succ j ih =>
    rw [reward,top_le]
    intro e _
    have := ih (prior (2^e*y))
    unfold branch
    dsimp only
    split <;> omega

theorem choice (j y e : Nat) : branch (reward j) y e ≤ reward (j+1) y := by
  rw [reward]
  by_cases a : e ≤ j
  · exact at_top _ a
  have := ceiling j (prior (2^e*y))
  have z : branch (reward j) y e = 0 := by
    unfold branch
    dsimp only
    split <;> omega
  rw [z]
  exact Nat.zero_le _

theorem periodic {x y j : Nat} (eq : x%3^j=y%3^j) :
    reward j x=reward j y := by
  induction j generalizing x y with
  | zero => rfl
  | succ j ih =>
    have h : branch (reward j) x=branch (reward j) y := by
      funext e
      have a : (2^e*x)%3^(j+1)=(2^e*y)%3^(j+1) := by
        rw [Nat.mul_mod,eq,← Nat.mul_mod]
      unfold branch
      dsimp only
      rw [same_trit a,ih (same_prior a)]
    rw [reward,h,← reward]

end Collatz.Competitor
