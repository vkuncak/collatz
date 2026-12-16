import Collatz.StreamStack

/-!
# A characterization and its price

A **separator** here contains every surviving word but misses
some prefix of every positive integer continued with zeros.
The following three statements are equivalent.

* There is a separator given by a grammar of the form studied here.
* There is one using the two-symbol budget rules above.
* Every positive integer has coefficient stopping time at most
  a fixed multiple of its binary length.

This is a statement about the **existence** of a small description.
Checking the inclusion of all surviving words in that description
is the hard part. Even for the simplest numerical test of this
chapter, checking coverage for a fixed positive budget gives
exactly the time estimate with that same constant.

**Scope of the proof.** Lean works with these grammars and proves
the length extension directly. To phrase the first statement for
arbitrary context-free languages, apply the classical normal-form
theorem of [Greibach](https://doi.org/10.1145/321250.321254) to the nonempty words.
This conversion is an external result.
-/

namespace Collatz.Separation

def HasGrammar := ∃ Q : Type, ∃ g : Grammar Q, Covers g.language ∧ Blocks g.language

def HasBudget := ∃ C, Covers (budget C).language ∧ Blocks (budget C).language

theorem grammar_iff : HasGrammar ↔ LogTime := by
  constructor
  · rintro ⟨Q,g,c,b⟩
    exact g.separator c b
  · rintro ⟨C,early⟩
    exact ⟨Bool,budget C,Budget.covers C early,Budget.blocks C⟩

theorem budget_iff : HasBudget ↔ HasGrammar := by
  constructor
  · rintro ⟨C,c,b⟩
    exact ⟨Bool,budget C,c,b⟩
  · intro h
    obtain ⟨C,early⟩ := grammar_iff.mp h
    exact ⟨C,Budget.covers C early,Budget.blocks C⟩

theorem exact_budget {C : Nat} (p : 0<C) :
    Covers (counter C) ↔ ∀ n x, 0<x → x<2^n → Coverage.Contracts (C*n) x := by
  refine ⟨?_,counter_cover⟩
  intro cover n x pos hi
  have pn : 0<n := by cases n <;> simp_all
  have le := Nat.le_mul_of_pos_left n p
  apply Classical.byContradiction
  intro late
  have fit := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) le)
  rcases cover (C*n) x fit late with e|e
  · omega
  · exact Nat.lt_irrefl _ (e n hi)

theorem grammar_safe (h : HasGrammar) : ¬∃ x, 0<x ∧ Escapes T x :=
  no_escape (grammar_iff.mp h)

theorem cycles_remain (h : HasGrammar) :
    CollatzConjecture ↔ ¬∃ x, NontrivialCycle x := by
  rw [Coverage.conjecture,Coverage.no_escape,and_iff_right (grammar_safe h)]

end Collatz.Separation

/-!
## Exercise 73.1

**Statement.** Use budget $C=2$. Which words of the form
$1010^j$, read low bit first, does the two-symbol grammar accept?
Does it matter that another 1 might arrive later?

<details class="proof" markdown="1">
<summary>Solution</summary>

The last 1 lies at position 3. Each of the first three digits can
pay for up to two zeros, so precisely $0\le j\le6$ work. At $j=7$
there is no accepting derivation. If we then append a 1, it can
serve as the last 1 and the new word is accepted. We cannot use
prefix closure of this grammar in the necessity proof.

</details>

**Open question.** Does a constant $C$ work for all positive
integers? A positive answer would exclude escape. It would
still leave the question of nontrivial cycles.
-/
