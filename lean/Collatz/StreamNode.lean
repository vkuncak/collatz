import Collatz.StreamSquareDates
import Collatz.StreamWires
import Collatz.ShortRange

/-!
# Chapter overview

Can a compact circuit represent just the starts still needing
work? For a fixed width, a **binary decision diagram** tests
one input bit at a time. We use a single fixed order (OBDD).
Merge identical remaining questions (`Obdd.Same`), and skip a
test if its two branches always agree (`Obdd.Test` detects the
tests we keep). This is the usual reduced diagram. We count
internal nodes and allow two shared terminals.

Two distinctions matter.

* Replacing "known" with "unknown" for the **same** test just
  exchanges the terminals. Changing what counts as a certificate
  can have a much larger effect.
* Sharing one bit of information about two trajectories does
  not mean they have a common height. To continue the computation
  we either need more information or a reason we can forget it.

We first use ordinary low bits and the no-drop question
(`DropScan.Waiting`). Then we try a different iteration on
**sets of heights**, which can safely discard the identities
of starts that have met. The next chapter changes coordinates.
All iterates are over the natural numbers, even when the initial
range is called a 64-bit range.
-/

/-!
# What remains at a cut?

Read a prefix of $d$ bits with value $x$. The question on the
remaining $r$ bits $u$ is called a **cofactor**. For the ordinary
low-first order it asks about $x+2^d u$. For any other order
we can permute the input coordinates in the original question
before using this definition.

A distinct cofactor which depends on the next bit gives exactly
one node at this layer. Indeed two different functions disagree
on some suffix, and equal functions have the same two children.
If the next bit has no effect the node is bypassed.
We use unrestricted functions in Lean and compare them only on
suffixes of the given length.
-/

namespace Collatz.Obdd

abbrev Predicate := Nat → Prop

def Same (r : Nat) (f g : Predicate) :=
  ∀ u, u<2^r → (f u ↔ g u)

def Test (r : Nat) (f : Predicate) :=
  ∃ u, u<2^r ∧ ¬(f (2*u) ↔ f (2*u+1))

def row (P : Predicate) (d x u : Nat) := P (x+2^d*u)

def flip (f : Predicate) : Predicate := fun u => ¬ f u

theorem complement (r : Nat) (f g : Predicate) :
    (Same r (flip f) (flip g) ↔ Same r f g) ∧ (Test r (flip f) ↔ Test r f) := by
  have h (a b : Prop) : (¬a ↔ ¬b) ↔ (a ↔ b) := by
    constructor
    · intro w
      simpa using not_congr w
    · exact not_congr
  simp only [Same,Test,flip,h,and_self]

theorem branch_at (P : Predicate) (r d x : Nat) :
    Test r (row P d x) ↔
    ∃ u, u<2^r ∧ ¬(row P (d+1) x u ↔ row P (d+1) (x+2^d) u) := by
  simp only [Test,row,Nat.pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.add_assoc,
    Nat.add_comm (2^d*(2*_)) (2^d)]

end Collatz.Obdd
