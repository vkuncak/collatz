import Collatz.WorstRow

/-!
# What would an efficient path look like?

Let $h_i$ be the number of rises in the first $i$ steps.
Imagine our path already wins the multiplier comparison.
Dividing the remaining multiplier at time $i$ by the
winning one gives the weight
$$
                       r_i=2^i/3^{h_i}.
$$
It is at most one. If it is greater than $1/3$, the
integer $h_i$ is forced. It has to be the least integer
with $3^{h_i}\ge2^i$. Any other permissible count lowers
the weight by at least a factor of three.

This gives us a second way to recognize the greedy
rule. Demand the largest permitted weight on all
**proper** prefixes of a ballot word (`Multiplier.Tight`).
Then the last bit is the only choice. The word must
be one of the two tested in [Chapter 28](Chapter28.html).
-/

namespace Collatz.Multiplier

open FirstRows ResidueProduct

variable {n : Nat} {w p u : Word} {b : Bool}

def Narrow (w : Word) := ∀ p u : Word, w=p++u → 3^ones p<3*2^p.length

def Tight (w : Word) :=
  Ballot w ∧ ∀ p u : Word, w=p++u → u≠[] → 3^ones p<3*2^p.length

theorem Narrow.prefix (h : Narrow (p++u)) : Narrow p := by
  rintro r s rfl
  exact h r (s++u) (List.append_assoc ..)

theorem Narrow.end_lt (h : Narrow w) : 3^ones w<3*2^w.length :=
  h w [] (List.append_nil w).symm

theorem tight_low (a : Ballot w) (h : Narrow w) : w=lowWord w.length := by
  revert a h
  rw [← List.reverse_reverse w]
  generalize w.reverse = z
  induction z with
  | nil => intro _ _;rfl
  | cons b p ih =>
    rw [List.reverse_cons]
    intro a h
    have e := ih a.prefix h.prefix
    have q := a.bound
    have m := h.end_lt
    rw [List.length_append,show [b].length=1 by rfl] at q m ⊢
    rw [lowWord]
    dsimp only
    rw [← e]
    rw [ones_append] at q m
    cases b
    · simp only [show ones [false]=0 by decide,Nat.add_zero] at q
      rw [decide_eq_false (Nat.not_lt.mpr q)]
    rw [show ones [true]=1 by decide,Nat.pow_succ] at m
    rw [decide_eq_true (show 3^ones p.reverse<2^(p.reverse.length+1) by omega)]

theorem low_narrow (n : Nat) : Narrow (lowWord n) := by
  intro p u e
  have h := (low_strip p.length).2.2
  rwa [← low_prefix e] at h

theorem any_low (n : Nat) : Ballot (lowWord n) := by
  intro p u e
  have h := (low_strip p.length).2.1
  rwa [← low_prefix e] at h

theorem tight_words (w : Word) :
    Tight w ↔ w=lowWord w.length ∨ w=errorWord w.length := by
  constructor
  · intro h
    by_cases a : Narrow w
    · exact Or.inl (tight_low h.1 a)
    have e : w≠[] := by rintro rfl;exact a (low_narrow 0)
    obtain ⟨p,b,rfl⟩ := unsnoc e
    have d : Narrow p := by
      rintro u v rfl
      exact h.2 u (v++[b]) (List.append_assoc ..) (by simp)
    have g := tight_low h.1.prefix d
    cases b
    · exfalso
      apply a
      intro r s k
      by_cases l : s=[]
      · subst s
        rw [List.append_nil] at k
        subst r
        rw [ones_append,show ones [false]=0 by decide,Nat.add_zero,List.length_append,
          show [false].length=1 by decide,Nat.pow_succ]
        have := d.end_lt
        omega
      exact h.2 r s k l
    exact Or.inr (by rw [List.length_append,show [true].length=1 by decide,last_low,← g])
  rintro (e|e)
  · exact e.symm ▸ (show Tight (lowWord w.length) from
      ⟨any_low _,fun p u h _ => low_narrow _ p u h⟩)
  have r (n : Nat) : Tight (errorWord n) := by
    refine ⟨(errorWord_spec n).2,?_⟩
    intro p u h ne
    cases n with
    | zero => simp [errorWord,lastRise] at h;exact (ne h.2).elim
    | succ n =>
      rw [last_low] at h
      have t := (low_strip p.length).2.2
      rwa [← low_before_end h ne] at t
  exact e.symm ▸ r w.length

/-!
# When the best path starts elsewhere

Take **any** visit from the minimum $x$ at time $s\le n$.
Divide its multiplier by the best multiplier at the target.
Call the result $q$ (`CollatzAnalysis.Survival.payRatio`).
The normalized contribution at time $i$ is now
$$
                 r_i=q2^i/3^{h_i}.
$$
Every suffix is another visit to the same target, so
$r_i\le1$ even though $2^i/3^{h_i}$ by itself could
exceed one. Put $\alpha=\log_3 2$ and $\theta=-\log_3 q$.
The smallest allowed integer count is
$\lceil i\alpha-\theta\rceil$. Substituting it gives
$$
           r_i\le3^{-\{\theta-i\alpha\}},
$$
where braces mean fractional part. Each extra rise
reduces this weight by a factor of three. When the
count is too high we lose at least $2/9$, since the
right side exceeds $1/3$. See [the comparison at one
time](results.html#r-turn-gap).

# Why the same constant appears

Picture a circle of circumference one. Move backwards
by $\alpha$ at each step. Score the point $t$ on the
circle by $3^{-t}$ for $0\le t<1$. Its mean over the
circle is $2/(3\ln 3)$. Our [Mathlib proof](results.html#r-turn-mean)
works for every initial phase, even if it changes
with the target and the deadline.

Here is a way to see the mean. Compare two shifts of
the same list, with a small positive phase difference
$\delta$. The number of times that adding $\delta$
wraps past one is $n\delta$ up to a bounded end effect.
Indeed, the fractional parts of the two shifted lists
cancel in the sum except for a few terms near either end.
On a point that does not wrap, multiplying the new score
by $3^\delta$ recovers the old one. On a wrap it gives
three times the old score, which was close to $1/3$.
Thus $(3^\delta-1)$ times the score sum is close to
$2n\delta/3$. Take the long list limit first, then
let $\delta$ decrease to zero.

The [actual error](results.html#r-error-slope) in starting
rows has an upper rate one quarter as large,
$$
                 c=\frac{1}{6\ln 3}\approx0.1517 .
$$
The factor four comes from the coordinate $4x+1$.
This works without assuming any first-drop comparison.
For both greedy choices the [word cost](results.html#r-cost-limit)
really does grow at rate $c$. Turning that into an error
at a target still requires a winning word.

# What near equality means

Suppose we see examples with error divided by deadline
tending to $c$. Then three costs must all be small
compared with $n$.

* The unused steps $n-s$.
* The loss $(1-q)x$ from starting on a weaker path.
* The number of positions $i<s$ where $h_i$ differs
  from $\lceil i\alpha-\theta\rceil$.

Conversely these three conditions suffice. See
[the two-sided characterization](results.html#r-error-shape).
Throughout, $x$ must be the least start for this target
and deadline. This theorem gives a way of measuring
efficiency on an actual trajectory.

**Open question** Does $F_n/n$ tend to $c$?
An affirmative answer about the winning words of
Chapter 28 would suffice. There may be other orders
with only a small number of inefficient prefixes.

## Exercise 29.2

**Statement.** Explain the distinction between one
winning prefix with a large error and one fixed ordinary
integer winning for all time. Could the latter give
errors proportional to the growing deadline?

<details class="proof" markdown="1">
<summary>Solution</summary>

A finite winning word gives its full tag on every
sufficiently large binary copy. We can choose a new
copy for each deadline. On a fixed row, even if it
wins forever, `Multiplier.cap_error` bounds the
error by a constant depending on the starting value.
Its error divided by the deadline tends to zero.
</details>
-/

end Collatz.Multiplier
