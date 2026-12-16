import Collatz.StreamInspect

/-!
# Turning the search into a program for a class

Given $d,c,r$ and a base $x$, ask for any certificate
(`Credit.emit`). The compiler returns either a pair
$(s,v)$ with a checked meaning on every positive lift
or the answer `none`. Provided the allowances match,
failure certifies that **no** positive lift admits a
smaller visitor at the deadline. It can be much more
expensive to produce the instruction than to check it.

Notice the quantifiers. In principle each $u$ could
require an unrelated path. The mathematical result lets
us move the choice of a path **outside** the universal
quantifier on $u$. This is a useful criterion for adding
an instruction to a language of tests.

**Open question.** When we increase both the time and
the allowance, can many different base classes also
share the search for a certificate?
-/

namespace Collatz.Credit

def emit (d c r x : Nat) :=
  inspect (fun s v => decide (Ticket d c r x s v)) (d+c) 0 (walk d x)

variable {d c r x s v u : Nat}

theorem checked (a : emit d c r x=some (s,v)) : Ticket d c r x s v :=
  of_decide_eq_true (found a).1

theorem emits (d c r x : Nat) : emit d c r x≠none ↔ ∃ s v, Ticket d c r x s v := by
  rw [emit,inverse]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨v,s,_,_,a⟩
    exact ⟨s,v,a⟩
  rintro ⟨s,v,a⟩
  exact ⟨v,s,a.1,a.2.2.1,a⟩

theorem decide_all (gap : PowerGap.Separation) (l : Matched c r) (p : 0<u) :
    emit d c r x≠none ↔ Meeting d c (x+stride d r*u) := by
  rw [emits,exact_meeting gap l _ _ p]
  exact ⟨fun ⟨s,v,t⟩ => ⟨v,s,t.1,t.2.2.1,t.2.2.2.1⟩,issue gap l⟩

theorem six_program : emit 4 6 4 1275=some (10,1007) := by decide +kernel

end Collatz.Credit
