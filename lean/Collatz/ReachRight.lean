import Collatz.HeightNeighbors

/-!
# How far away could another matching row be?

Return to the example 4 and 5. Their first three parities
are $001$ and $100$. The words have the same rise count,
so changing the start by one changes the linear part of
the numerator by three. For the outputs to agree, the two
additive terms have to compensate for exactly that change.

There is a useful choice of origin. Add one to both the
start and the output, as in the [sharp bound](results.html#r-sharp).
For a word $w$ of length $t$ with $h$ rises,
$$
 2^t(Y+1)=3^h(x+1)+R(w).
$$
The natural number $R(w)$ is the correction already used in
the search for coordinated climbs (`Coordinated.correction`).
Divide it by $3^h$ to measure it in **units of the start**.
Write this quotient as $e(w)$. It need not be an integer.
-/

namespace Collatz.Neighbors

open ResidueProduct Coordinated

theorem shifted_path {x y : Nat} {w : Word} (p : Line w x y) :
    2^w.length * (y+1) = 3^ones w * (x+1) + correction w := by
  have f := shifted_numerator x w
  rw [numerator,count_rises] at f
  rw [f,Nat.mul_succ,show 2^w.length*y=_ from p]

theorem path_count {x y : Nat} {w : Word} (p : Line w x y) :
    oddCount w.length x = ones w :=
  (word_count ((word_iff ..).mp p.matches)).trans (count_rises w)

theorem offset {x y d : Nat} {w v : Word} (a : Line w x y)
    (b : Line v (x+d) y) (l : v.length = w.length) (h : ones v = ones w) :
    correction w = 3^ones w*d + correction v := by
  have p := shifted_path b
  rw [l,h,shifted_path a, Nat.add_right_comm x d 1,Nat.mul_add (3^ones w) (x+1) d] at p
  omega

theorem right_bound {d x y : Nat} {w : Word} (a : Line w x y)
    (p : Met d w.length x) : 3^ones w*d ≤ correction w := by
  obtain ⟨v,l,h⟩ := path_word (x+d) w.length
  have eq : orbit T w.length (x+d) = y := p.1.symm.trans a.orbit_eq
  rw [eq] at h
  have b := path_count h
  rw [l,← p.2,path_count a] at b
  exact Nat.le.intro (offset a h l b.symm).symm

theorem right_example :
    correction [false,false,true] = 9 ∧ correction [true,false,false] = 6 :=
  by decide +kernel

/-!
## A budget for all gaps at once

If $w$ from $x$ and $v$ from $x+d$ have a balanced meeting,
then $R(w)=3^hd+R(v)$ (`Neighbors.offset`). In particular
$$
 d\le e(w).
$$
For 4 and 5 the two corrections are 9 and 6. In units of
the starting point those are 3 and 2. So 4 could have at
most three different matching partners to its right at this
time. The bound does not require testing **any** partner.

The useful part is the average. Choose the first word with
independent rises of probability $9/10$, just as for the
[product limit](results.html#r-neighbor-products). Prepending
a fall takes $e$ to $2e+1$. Prepending a rise takes it to
$2e/3$. Write $m_t$ for the mean at length $t$. Then
$$
 m_0=0,\qquad m_{t+1}=\tfrac1{10}+\tfrac45m_t .
$$
Thus $m_t\le1/2$ at **every** time. The [two moments](results.html#r-room-moments)
will let us sum over every positive gap. The next lesson
explains how whole units improve this estimate.
-/

end Collatz.Neighbors
