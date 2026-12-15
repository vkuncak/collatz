import Collatz.WrapWord
import Collatz.GridCut

/-!
# How to search without storing a graph

A table with just **one bit** per state in the lower half of
the 64-bit range would occupy $2^{60}$ bytes. Instead we search
by period. This section explains two ways to cut the work.

**Choose where to begin.** The same cycle can be read starting
at any of its states. If a cycle has $h$ odd inputs in $n$ steps,
choose a rotation so that the first $i$ steps have at most
$ih/n$ odd inputs for every $i$. Equivalently, any final $i$
steps have at least $ih/n$ odd inputs. To find such a rotation,
write $h_i$ for the odd count by time $i$ and cut at a maximum
of $nh_i-ih$ (`Wrap.rotate`).

This argument about finite lists is also useful for ordinary
cycles. The arithmetic of the next test is specific to
the wrapping loop.
-/

namespace Collatz.Wrap

open ResidueProduct

theorem parities_add (w a b x : Nat) : parities w (a+b) x =
    parities w a x ++ parities w b (orbit (step w) a x) := by
  induction a generalizing x with
  | zero => simp [orbit,parities]
  | succ a ih => rw [Nat.succ_add,parities,parities,orbit,ih,List.cons_append]

def odds (w t x : Nat) := ones (parities w t x)

theorem odds_add (w a b x : Nat) :
    odds w (a+b) x = odds w a x + odds w b (orbit (step w) a x) := by
  simp only [odds,parities_add,ones_append]

theorem rotate {w n x : Nat} (lap : orbit (step w) n x = x) :
    ∃ i ≤ n, let y := orbit (step w) i x
             orbit (step w) n y = y ∧ odds w n y = odds w n x ∧
             ∀ t ≤ n, n * odds w t y ≤ odds w n x * t := by
  let f (i : Nat) := (↑(n*odds w i x) : Int)-↑(odds w n x*i)
  have per (i : Nat) : f (n+i) = f i := by
    unfold f
    rw [odds_add,lap,Nat.mul_add,Nat.mul_add,Nat.mul_comm n]
    omega
  obtain ⟨i,hi,h⟩ := GridCut.peak f n per
  refine ⟨i,hi,?_,?_,fun t ht => ?_⟩
  · rw [orbit_comm,lap]
  · have a := odds_add w n i x
    rw [lap,Nat.add_comm n i,odds_add] at a
    omega
  · have a := h t ht
    unfold f at a
    rw [odds_add,Nat.mul_add,Nat.mul_add] at a
    omega

/-!
## Matching the two pieces

Split the word after $a$ steps into $u,v$, with lengths
$a,b$ and odd counts $j,g$. Write the equation of the first
part as $2^a y+2^w q=3^j x+C(u)$. Here $q$ records the
losses from wrapping, including their multipliers. An odd
step triples the old loss, and a wrap at position $i$ adds
$2^i$. An even step leaves the loss alone.

Solve $3^j d+q\equiv0\pmod{2^a}$. Both $j$ and $q$ are
known from the first part once its wrap positions are fixed.
Then $X=x+2^w d$ satisfies the cycle congruence to **$w+a$
bits** (`Wrap.lift_at_cut`). This lets us reject many
second parts at once. Store a key for each $v$ and look
up the short interval compatible with the first part.
The [report](results.html#r-wrap-search) explains the costs
and the tests that still require replaying a trajectory.
-/

theorem join {w a b x y q z : Nat} {u v : Word} (len : u.length = a)
    (left : 2^a*y + 2^w*q = 3^ones u*x + C u)
    (right : 2^b*x + 2^w*z = 3^ones v*y + C v) :
    2^(a+b)*x + 2^w*(3^ones v*q) + 2^(w+a)*z =
      3^ones (u++v)*x + C (u++v) := by
  rw [C_append,ones_append,len,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  have l := congrArg (3^ones v * ·) left
  have r := congrArg (2^a * ·) right
  grind

theorem extra_bits {w a b x q z t k : Nat} {u v : Word}
    (whole : 2^(a+b)*x + 2^w*(3^ones v*q) + 2^(w+a)*z =
      3^ones (u++v)*x + C (u++v))
    (correction : q + 3^ones u*t = 2^a*k) :
    (2^(a+b)*(x+2^w*t))%2^(w+a) =
      (3^ones (u++v)*(x+2^w*t) + C (u++v))%2^(w+a) := by
  have l := congrArg (2^w * 3^ones v * ·) correction
  have e : 2^(a+b)*(x+2^w*t) + 2^(w+a)*(3^ones v*k + z) =
           3^ones (u++v)*(x+2^w*t) + C (u++v) + 2^(w+a)*(2^b*t) := by
    rw [ones_append,Nat.pow_add,Nat.pow_add,Nat.pow_add] at whole ⊢
    grind
  have m := congrArg (·%2^(w+a)) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at m
  exact m

theorem lift_at_cut {w a b x : Nat} (pos : 0 < w) (lap : orbit (step w) (a+b) x = x) :
    let u := parities w a x
    let y := orbit (step w) a x
    let v := parities w b y
    ∃ q, 2^a*y + 2^w*q = 3^ones u*x + C u ∧
      ∀ t, 2^a ∣ 3^ones u*t + q →
        (2^(a+b)*(x+2^w*t))%2^(w+a) =
        (3^ones (u++v)*(x+2^w*t) + C (u++v))%2^(w+a) := by
  obtain ⟨q,l⟩ := affine pos a x
  obtain ⟨z,r⟩ := affine pos b (orbit (step w) a x)
  rw [orbit_add] at lap
  rw [lap] at r
  refine ⟨q,l,fun t d => ?_⟩
  rw [Nat.add_comm] at d
  obtain ⟨k,e⟩ := d
  exact extra_bits (join (letters _ _ _) l r) e

/-!
## The finite search [NoLean]

We checked for a cycle avoiding 0 and 1 at every period
from **1 through 64** in unsigned 64-bit arithmetic. None
exists in this range according to the
[C++ search](https://github.com/vkuncak/collatz/blob/main/research_directions/inverse-error-2026-12-15/cyclic.cpp).
The numerical enumeration is separate from the Lean
proofs of the restrictions. The number 64 here counts
**loop iterations**. A finite loop can run through many
more states than the number of bits in its variables.

**Open question.** Does the unsigned 64-bit program terminate
for every input? The exact zero count answers one part.
A cycle of greater period is the remaining possibility.

## Back to exact arithmetic

The loops, their periods and the 214-step deadline here
concern only fixed-width arithmetic. For ordinary positive
integers $T$ never sends a positive input to zero.
[Chapter 2](Chapter02.html) uses a remainder to *select*
states on the exact trajectory. The next value is still
computed with all the digits.
-/

end Collatz.Wrap
