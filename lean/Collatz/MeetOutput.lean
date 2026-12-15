import Collatz.OuterPiece
import Collatz.SmallCorrection

/-!
# Producing a start and its state together

A match of four pieces gives a start $x$ and its
current value. Carry along each contribution to the
ordinary constant $C$, in addition to the address.
For $H$ rises altogether, resume at
$$
                 T^t(x)=(3^H x+C)/2^t.
$$
Lean proves the formula (`DropScan.state_from_four`)
and exact membership and uniqueness for the four-piece
split (`DropScan.split_output`, `DropScan.one_output`).
The strict list also inherits the conditional output
bound (`DropScan.remaining_bound`).

## How the streams work [NoLean]

Sort the four lists within each group. For one choice
from the first list, the sums with the second are
already in circular order. Rotate each row at its wrap
and use a heap holding just the next element of each row.
This is the four-list method of
[Schroeppel and Shamir](https://doi.org/10.1137/0210033).
Produce the negatives of prefix contributions in this
way, and the suffix sums in increasing order on two
consecutive periods.

For each prefix key $q$, we want suffix keys $s$ in
$[q,q+N)$. Count by advancing two ranks, or report
$x=s-q$ for each match in a moving window.
Each boundary moves only forwards. Discard expired
keys and skip keys in a gap **before** adding new ones.
We never store the entire output.

These are the resulting bounds, suppressing polynomial
factors in $k$. The [derivation and tests](https://github.com/vkuncak/collatz/blob/main/research_report/stream_search.md)
include the correction for the strict test.

| Time cutoff, rounded down | Count | Working space |
|---|---|---|
| $1.5k$ | $N^{0.7162}$ | $N^{0.3581}$ |
| $1.5k$ with a leading word | $N^{0.925}$ | $N^{0.254}$ |
| $1.91k$ | $N^{0.912}$ | $N^{0.456}$ |

To list the survivors, add the size of the output to
the time, still suppressing polynomial factors. To test
a proposed polynomial deadline, continue the survivors.
Using Jha's estimate gives exponents $0.9288$ and
$0.9229$ for those checks. No guarantee on a sufficient
deadline follows. The more familiar depth-first search
uses less memory than these methods.

## Exercise 51.1

**Statement.** At $k=18$ and $t=27$, why can a moving
window never hold more than 16 matches? What if the
negative prefix keys jump by more than the interval length?

<details class="proof" markdown="1">
<summary>Solution</summary>

At least 14 low bits are fixed by the first two pieces,
so at most $2^4$ high parts are possible. The leading-word
version has the same guarantee. Across a large jump the
old window expires completely. Skip new keys below the
new lower endpoint and begin collecting the new window.

</details>

**Open question.** How can we share work on the later
paths of the reported starts, especially when only
convergence is needed?
-/

namespace Collatz.DropScan

open ResidueProduct WordGrowth Coordinated

variable {y u v w z : Word} {r c k t n a b x D : Nat}

theorem at_address (w : Word) :
    2^w.length*walk w.length (address w) = 3^ones w*address w+C w := by
  obtain ⟨v,l,g⟩ := path_word (address w) w.length
  have e := SharedPrefix.unique_word l g.matches (realizes_address w)
  rw [e] at g
  exact g

theorem state_from_four (e : joinFour u v w z=y) (h : address y=x) :
    walk y.length x=(3^ones y*x+fourSum 1 u v w z)/2^y.length := by
  subst x
  rw [four_exact,e,Nat.one_mul,← at_address,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem split_output (s : n≤2^(a+b)) :
    x∈joinedRows aboveLine a b n ↔ x<n ∧
    ∃ u v w z, let y := joinFour u v w z
               y.length=a+b ∧ SplitCost (quota (a+b)) u v w z ∧
               passesFour aboveLine u v w z ∧
               fourSum (factor (a+b) (ones y)) u v w z%2^(a+b)=x := by
  rw [joined_exact _ s,exactRows,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine and_congr_right fun h => ?_
  constructor
  · intro g
    obtain ⟨y,l,j⟩ := word_of_size (Nat.lt_of_lt_of_le h s)
    have p : passes aboveLine 0 0 y := (pass_iff ((address_iff (by rw [l];exact Nat.lt_of_lt_of_le h s)).mp j)).mpr (by rwa [l])
    have q : passes halfLine 0 0 y := fun i v e => above_half (p i v e)
    obtain ⟨u,v,w,z,e,d⟩ := cost_split (quota_pos _) (four_quota q)
    refine ⟨u,v,w,z,by rw [e,l],by rwa [← l],(pass_four _ ..).mp (by rwa [e]),?_⟩
    rw [four_exact,e,← l,← factor_eq]
    exact j
  rintro ⟨u,v,w,z,l,_,g,d⟩
  exact ((four_test l rfl (Nat.lt_of_lt_of_le h s)).mp ⟨g,d⟩).2

theorem one_output {u' v' w' z' : Word}
    (h : SplitCost n u v w z) (j : SplitCost n u' v' w' z')
    (d : (joinFour u v w z).length=(joinFour u' v' w' z').length)
    (g : address (joinFour u v w z)=address (joinFour u' v' w' z')) :
    u=u' ∧ v=v' ∧ w=w' ∧ z=z' :=
  split_unique h j (address_inj d g)

theorem remaining_bound (p : 100≤r) (e : HalfInput r c) :
    ∃ C : Nat, ∀ k : Nat, 1≤k → ∀ a b, a+b=horizon r k →
     (joinedRows aboveLine a b (2^k)).length^10000 ≤ C*2^(c*k) := by
  obtain ⟨C,g⟩ := e
  refine ⟨C,fun k h a b s => ?_⟩
  have z : k≤a+b := by
    have := Nat.mul_le_mul_right k p
    unfold horizon at s
    omega
  have u := (between_counts (Nat.pow_le_pow_right (by decide : 0<2) z)
    (by omega) (limit_cover (a+b))).2
  specialize g k h
  rw [← s] at g
  exact Nat.le_trans (Nat.pow_le_pow_left u 10000) g

end Collatz.DropScan
