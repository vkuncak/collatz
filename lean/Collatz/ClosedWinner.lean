import Collatz.BoundedCredit

/-!
# A winning word with no winning continuation

Can we just start with any winning word and append
a rise? A fall may violate the lower multiplier bound,
so a rise looks like a safe choice. The following
example shows why we need a construction that keeps
track of rivals.

The word $11111111011000010$ from 59,135 wins at
step 17 and reaches 79,924. Its two extensions
(`Multiplier.closedWord` followed by 0 or 1)
behave as follows.

* Take the fall. At 39,962 a single rise from 26,641
  already wins the comparison.
* For the rise use the next binary representative,
  $59\,135+2^{17}=190\,207$. At 385,607 a rival from
  47,551 takes the same twelve rises in sixteen steps
  instead of eighteen.

The better multiplier persists after a shared continuation
(`Multiplier.Live.prefix` gives the contrapositive).
Thus even a path with many rises can reach a point at
which **neither** next bit can keep it winning.
-/

namespace Collatz.Multiplier

open FirstRows Neighbors ResidueProduct

def closedWord : Word := [true,true,true,true,true,true,true,true,
  false,true,true,false,false,false,false,true,false]

theorem closed_live : Live closedWord :=
  certified_live (w:=closedWord) (n:=17) (x:=59135) (y:=79924)
    (by unfold Line; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem closed_fall : ¬Live (closedWord++[false]) := by
  have a : Line (closedWord++[false]) 59135 39962 := by unfold Line; decide +kernel
  intro p
  apply (live_iff a).mp p
  exact ⟨26641,1,by decide +kernel,by decide +kernel,by decide +kernel,
    Or.inl (by decide +kernel)⟩

theorem closed_rise : ¬Live (closedWord++[true]) := by
  have a : Line (closedWord++[true]) 190207 385607 := by unfold Line; decide +kernel
  intro p
  apply (live_iff a).mp p
  exact ⟨47551,16,by decide +kernel,by decide +kernel,by decide +kernel,
    Or.inl (by decide +kernel)⟩

theorem closed_branch (b : Bool) (u : Word) :
    ¬Live (closedWord++(b::u)) := by
  intro h
  have e : Live (closedWord++[b]++u) := by simpa using h
  have d := e.prefix
  cases b
  · exact closed_fall d
  exact closed_rise d

end Collatz.Multiplier
