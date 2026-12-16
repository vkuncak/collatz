import Collatz.StreamDates

/-!
# Both answers occur after every low prefix

Can we at least fix enough low bits to decide the phase?
No. Fix any binary prefix and also any compatible number
of ternary digits. We proved earlier (`Ternary.prescribed`)
that **every sufficiently late exact time** is available
for a strict first visit to 1 somewhere in this progression.
Take either parity and make the starting value arbitrarily
large. Thus no low prefix can decide between the two phases.

**Open question.** Could a finite machine give the correct
parity on every input that reaches 1, with unrestricted
answers on all other inputs? If Collatz holds, this too
is impossible. Without that assumption the two exact
nonregularity results alone do not settle separation.
-/

namespace Collatz.Basin

theorem both_after (d e x B i : Nat) :
    ∃ q, B<q ∧ Phase i (x+2^d*(3^e*q)) := by
  obtain ⟨L,u⟩ := Ternary.prescribed d e x 1 B (by decide)
  obtain ⟨q,b,hit,_⟩ := u (d+2*L+i) (by omega)
  exact ⟨q,b,d+L,by rw [show 2*(d+L)+i=d+(d+2*L+i) by omega];exact hit⟩

/-!
## Exercise 82.1

**Statement.** Suppose we inspect at times $b+kn$ for
$n=0,1,\ldots$ and $k>0$. When is the accepted binary
language regular?

<details class="proof" markdown="1">
<summary>Solution</summary>

For even $k$ the inspection times all have the parity of
$b$ and grow without bound. We get just the nonregular
phase of $b$. For odd $k$ both parities occur arbitrarily
late. Every orbit reaching 1 will be there at some permitted
date. Thus regularity is equivalent to Collatz by
`Basin.scheduled`. In particular sampling every third step
does give the entire basin.

</details>
-/

end Collatz.Basin
