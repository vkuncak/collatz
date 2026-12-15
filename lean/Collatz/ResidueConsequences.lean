import Collatz.ResidueBase
import Collatz.OverflowBits

/-!
# One residue class is missing

For the initial part above $2^{32}$, recall the
[flagged inputs](Chapter54.html) (`Score.flagged`).
Every flag starts with an odd step. From then on no
multiple of three can occur. Indeed an odd step gives
$2T(y)=3y+1\equiv1\bmod 3$ and halving a nonmultiple
of three cannot produce a multiple of three. At most
one flag is lost if we discard all multiples of three.

Write a flagged input as $j2^m+r$ with $16\le j<32$
and $0\le r<2^m$. For each fixed lower part $r$ the
discarded multiples form one class of $j$ modulo three.
Even in the most expensive case the remaining sum of
$1/j$ is below $1/2$. Thus in place of $0.71 A_{28}$
we can charge at most
$$
                \tfrac12 A_{28}+2^{-32}
$$
for the sum of reciprocals of the flags on the path.
Here $A_{28}<0.553$ is the [score weight](results.html#r-score-tree),
and the last term restores the one possible exception.

By the [payment estimate](results.html#r-score-arc),
the odd reciprocal sum on this high part is less than
$7.01(0.553/2+2^{-32})+18/2^{31}+1/400<2$.
The rest costs at most one by the exercise. Hence
$$
 \log R_t=\sum_{i<t,\ x_i\text{ odd}}\log(1+1/(3x_i))
          \le C_t/3 < 1 .
$$

**Open question.** Can we bring the bound below $4/3$
on the full path using only individually checked finite
computations? See the [conditional comparison](statements.html#note-N101)
using a reported delay record.
-/

/-!
# From a uniform bound to every binary column

Suppose that the correction $R_t$ on distinct inputs
above 1 is less than $30/11$ (`ResidueBound.Limit`).
This is the integer form we need. The Mathlib [proof](results.html#r-global-correction) gives the
slightly stronger bound $e$.

On a segment just before a first crossing of $2^b$ both
conditions hold automatically (`Overflow.Cross.simple`
and `Overflow.Cross.large`). The bound therefore supplies
`Overflow.SmallError` for **every** $b$, with no lower
threshold (`ResidueBound.every`).

Take a positive start $x$, write its exact trajectory in
binary, and OR the rows through time $n\ge x$
(`Overflow.joined`). Let $H$ be the largest value through
this time (`WordShape.height`). Then
$$
 \bigvee_{i=0}^n T^i x = 2^{1+\lfloor\log_2 H\rfloor}-1.
$$
Every position through the top has been set on at least
one row (`ResidueBound.cover`). On a periodic orbit
**a single lap** suffices, even when its period is less
than the starting value (`ResidueBound.lap`).

For instance, start with 10. In binary the first three rows
are $1010$, $0101$ and $1000$. The first two already have
OR $1111$. The theorem gives a deadline, which can be far
from the first time with no gaps. It applies even to a
trajectory that never reaches 1.
-/

namespace Collatz.ResidueBound

open BandRecord WordShape Overflow

def Limit : Prop :=
  ∀ {x t : Nat}, 0 < x → Simple t x → Before t x →
    11*(2^t*walk t x) < 30*(3^oddCount t x*x)

theorem every (h : Limit) (b : Nat) : SmallError b :=
  fun {_ _} c => h c.pos (fun i j k l => c.simple i j k (by omega)) c.large

theorem cover (h : Limit) {x n : Nat} (pos : 0 < x) (long : x ≤ n) :
    joined x n = 2^((height x n).log2+1)-1 := by
  simpa only [Nat.shiftRight_zero] using solid (p:=0) (fun b _ => every h b) pos long

theorem lap_bit {x t b : Nat} (pos : 0 < t) (closed : walk t x=x)
    (read : ∃ i, Digit.bit b (walk i x)=1) :
    ∃ i < t, Digit.bit b (walk i x)=1 := by
  obtain ⟨i,a⟩ := read
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases u : i < t
    · exact ⟨i,u,a⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
    change orbit T t x=x at closed
    rw [walk,orbit_add,closed] at a
    exact ih k (by omega) a

theorem lap (h : Limit) {x t : Nat} (pos : 0 < x) (period : 0 < t) (closed : walk t x=x) :
    joined x (t-1) = 2^((height x (t-1)).log2+1)-1 := by
  have u : 0 < height x (t-1) := Nat.lt_of_lt_of_le pos ((peak_spec x (t-1)).2.1 0 (by omega))
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [column_spec,decide_eq_true_iff,Nat.lt_succ_iff,Nat.le_log2 (Nat.ne_of_gt u)]
  constructor
  · rintro ⟨i,l,a⟩
    refine Nat.le_trans ?_ ((peak_spec x (t-1)).2.1 i l)
    apply Nat.le_of_not_lt
    intro low
    rw [Digit.bit,Nat.div_eq_of_lt low] at a
    contradiction
  intro high
  obtain ⟨i,_,a⟩ := (Overflow.tail (every h b) x 0).mp
    ⟨peakTime x (t-1),Nat.zero_le _,high⟩
  obtain ⟨j,l,e⟩ := lap_bit period closed ⟨i,a⟩
  exact ⟨j,by omega,e⟩

end Collatz.ResidueBound
