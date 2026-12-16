import Collatz.StreamStep

/-!
# Chapter overview

Suppose all we want is a safety proof. No positive integer prime
to 3 ever reaches a multiple of 3. One can check this by hand
from the two shortcut rules. How much work would a symbolic
model checker have to do to prove the same thing from binary
digits?

We follow [Esparza, Raskin and Welzel-Mohr](related-work.html#ref-esparza2025).
Use strings of $w$ bits, padding with zeros, and take $k$ exact
shortcut steps per transition. Keep an edge when both endpoints
fit (`Clauses.edge`). The initial set contains **every** such word
whose value is prime to 3. A proof may use at most $b$ clauses
per inductive invariant (`Clauses.Sound`). How many words does
the intersection of all those invariants still leave us?

We give an exact answer. For $b,k>0$, a positive multiple $y$ of
3 survives precisely when $2^{kb}y<2^w$. This is a statement
about the proof language. The surviving multiples are unreachable.
-/

/-!
# What can a single clause exclude?

A clause is an OR of tests saying that bit $i$ equals 0 or 1.
It excludes a word when **every** test fails. Such excluded
words form a subcube. At each position we may allow either bit,
both or neither. We specify the allowed bits directly (`Clauses.Cube`).
A list of these subcubes represents the OR of the exclusions, or
equivalently the negation of the AND of the clauses.

For example, on four bits a clause excluding both 0011 and 0110
would also exclude 0010. But 2 is an allowed start. In fact a
clause compatible with all starts can exclude at most one word.
If two words differ in position $i$, flip just that bit. We stay
in the subcube, and change the number by $2^i$, which is prime to 3.
-/

namespace Collatz.Clauses

def edge (w k x y : Nat) : Prop :=
  x<2^w ∧ y<2^w ∧ walk k x=y

abbrev Cube := Nat → Bool → Prop

def Inside (w : Nat) (c : Cube) (x : Nat) : Prop :=
  x<2^w ∧ ∀ i, i<w → c i (x.testBit i)

def Excluded (w : Nat) (cs : List Cube) (x : Nat) : Prop :=
  ∃ c ∈ cs, Inside w c x

/-- The initial states are included and exclusions propagate to
every predecessor. This is induction expressed by contrapositive. -/
def Sound (w k : Nat) (cs : List Cube) : Prop :=
  (∀ x, Excluded w cs x → x%3=0) ∧
  (∀ x y, edge w k x y → Excluded w cs y → Excluded w cs x)

def survives (w k b y : Nat) : Prop :=
  ∀ cs : List Cube, cs.length≤b → Sound w k cs → ¬ Excluded w cs y

variable {x y i w k : Nat} {c : Cube} {cs : List Cube}

private theorem insert_bit (e : x.testBit i=false) : x+2^i=x ^^^ 2^i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  induction i generalizing x j with
  | zero =>
    have t := Nat.mod_two_eq_zero_iff_testBit_zero.mpr e
    cases j with
    | zero => simp [e]; omega
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ]
      simp [show (x+1)/2=x/2 by omega]
  | succ i ih =>
    rw [Nat.testBit_succ] at e
    cases j with
    | zero => simp [Nat.pow_succ]
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ,Nat.pow_succ,
        show (x+2^i*2)/2=x/2+2^i by omega, ih e]
      simp

private theorem flip (a : Inside w c x) (b : Inside w c y)
    (e : x.testBit i=false) (f : y.testBit i=true) : Inside w c (x+2^i) := by
  rw [insert_bit e]
  have lt := Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit f) b.1
  refine ⟨Nat.xor_lt_two_pow a.1 lt,?_⟩
  intro j l
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases eq : i=j
  · subst j
    simpa [e,f] using b.2 i l
  · simpa [eq] using a.2 j l

private theorem same_bit (h : Sound w k cs) (m : c ∈ cs)
    (a : Inside w c x) (b : Inside w c y)
    (e : x.testBit i=false) (f : y.testBit i=true) : False := by
  have s := h.1 x ⟨c,m,a⟩
  have t := h.1 _ ⟨c,m,flip a b e f⟩
  have div : 3 ∣ 2^i := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have cop := Nat.Coprime.pow_right i (by decide : Nat.Coprime 3 2)
  exact absurd (cop.eq_one_of_dvd div) (by decide)

theorem singleton (h : Sound w k cs) (m : c ∈ cs)
    (a : Inside w c x) (b : Inside w c y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases e : x.testBit j <;> cases f : y.testBit j
  · rfl
  · exact False.elim (same_bit h m a b e f)
  · exact False.elim (same_bit h m b a f e)
  · rfl

end Collatz.Clauses
