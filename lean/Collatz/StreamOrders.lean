import Collatz.StreamImages

/-!
# Computing with a diagram of heights

A set $P$ of nonnegative integers has two children. The
$b$ child is the set of $q$ with $2q+b\in P$. The even
child maps directly to itself after stripping the bit,
and the odd child has to go through $q\mapsto3q+2$.
Take the union to get the image.

We can also take the image under $q\mapsto3q+c$ recursively
(`Obdd.triple_bit`). If the next bit is $b$, the output bit
is $(3b+c)\bmod 2$ and the new carry is $\lfloor(3b+c)/2\rfloor$.
The possible carries are 0, 1 and 2. Each node therefore has
at most three different multiplication requests. Union and
subtraction can still be expensive because they act on pairs.
-/

namespace Collatz.Obdd

def half (P : Predicate) (b q : Nat) := P (2*q+b)

def triple (P : Predicate) (c z : Nat) := ∃ q, P q ∧ 3*q+c=z

theorem one_image (P : Predicate) (y : Nat) :
    image P y ↔ half P 0 y ∨ triple (half P 1) 2 y := by
  constructor
  · rintro ⟨x,h,rfl⟩
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · left
      unfold half
      rwa [T,ite_eq_left e,show 2*(x/2)+0=x by omega]
    · right
      refine ⟨x/2,?_,?_⟩
      · unfold half
        rwa [show 2*(x/2)+1=x by omega]
      · rw [T,ite_eq_right (by omega)]
        omega
  rintro (e|⟨q,h,rfl⟩)
  · exact ⟨2*y+0,e,by unfold T; split <;> omega⟩
  · exact ⟨2*q+1,h,by unfold T; split <;> omega⟩

theorem triple_bit (P : Predicate) (c q : Nat) {b : Nat} (l : b<2) :
    half (triple P c) ((3*b+c)%2) q ↔ triple (half P b) ((3*b+c)/2) q := by
  constructor
  · rintro ⟨x,h,e⟩
    refine ⟨x/2,?_,by omega⟩
    unfold half
    rwa [show 2*(x/2)+b=x by omega]
  rintro ⟨x,h,e⟩
  exact ⟨2*x+b,h,by omega⟩

theorem carry {b c : Nat} (l : b<2) (u : c<3) : (3*b+c)/2<3 := by omega

/-!
# What worked in the experiments? [NoLean]

For the low-first order the two [counts](Chapter76.html)
give **2,411,472,684** internal nodes for no drop by step
64. We removed the rejection sink and 24 copies of guaranteed
success from the fixed-length machine. A much smaller ordinary
Boolean circuit for membership uses 54,181 two-input ANDs
and free inversion. It offers no comparably automatic way
of counting the satisfying assignments.

Through 16 bits we optimized the order by dynamic programming
on subsets. At 16 bits and 16 steps, testing the low bits first
took 315 nodes versus **309** for the best order. At 32 steps
the comparison was 514 against 502. These numbers exclude
complemented edges.

The symbolic image algorithm discharged the band
$[2^{21},2^{22})$ in 214 steps given convergence below it
and four steps of extra credit. Its peak for the pending set
alone was 107,197 internal nodes. At time 22 just 47,628
distinct heights remained, but their diagram still used 75,128
nodes. See the [report](https://github.com/vkuncak/collatz/blob/main/research_report/decision_diagrams.md)
for the implementation costs and other orders.

**Open question.** Does every order on the original $k$ bits
need exponentially many nodes for coefficient survival through
step $k$?

## Exercise 84.1

**Statement.** If the known set contains 99.99% of a band,
must representing only the unknowns reduce the number of nodes?

<details class="proof" markdown="1">
<summary>Solution</summary>

Encode the band using its free digits. The complement exchanges
the two terminal labels and preserves all the tests and all
the equalities between remaining questions (`Obdd.complement`).
On this same domain the two reduced diagrams have **equal**
size. Changing the evidence used to discharge a start can
change the size in either direction.

</details>
-/

end Collatz.Obdd
