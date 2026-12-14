# Count the last step twice, then subtract the overlap

[Proof](../research_report/last_step_counts.md) · [Chapter 16](../lean/book/Chapter16.html) · [Previous example](fixed_falls.md)

The numbers 12 and 13 reach 5 on step three. One arrives
by a rise and one by a fall. Counting all the heights
that can be reached by a rise and adding all the heights
that can be reached by a fall counts 5 twice.

This suggests a rule for counting **different** heights.
Take $h$ rises and $d$ falls in $t=h+d$ shortcut steps,
starting with $(t+1)$ bits. Call the number of heights
$U_d(h)$. Among these heights let $B_d(h)$ be the number
that can be reached by **both** types of last step.

## The rule

If $d,h>0$,
$$
 U_d(h)=U_{d-1}(h)+U_d(h-1)-B_d(h).
$$
Why can we use the two smaller counts? Erase a common
final rise from two words. Their lists lose an equal
leading digit, leaving the carry at zero. Erase a common
final fall and the lists do not change at all. Thus
erasing the last step preserves which words agree on a
height. The heights and the starting numbers may change.

The [digit comparison](../lean/Collatz/MeetingDigits.lean)
gives at least one shared height whenever $d\ge2$. With
two or three falls it gives **exactly one**. For instance
with three falls and two rises, the lists $[3,0]$, $[3,2]$
and $[1,1]$ all give the same height. The first two end
their words in a rise and the third in a fall. This
height contributes one to $B_3(2)$.

## A bound with exact equality cases

Pascal's rule for binomial coefficients adds the two
smaller counts. Here we subtract at least one, so the
number of heights minus one can grow at most as fast as
Pascal's rule allows. For **every** $d\ge1$ we have
$$
 U_d(h)\le1+\binom{h+d-1}d.
$$
The [Lean theorem](../lean-mathlib/CollatzAnalysis/LastStepBound.lean)
also tells us exactly when to use an equality sign.

* One, two or three falls work for every number of rises.
* Zero or one rise works for every positive number of falls.
* Four falls and two rises is the only remaining equality.

The first strict cases are $(4,3)$ and $(5,2)$ in the
order (falls, rises). Each misses the bound by one.
The recurrence passes any shortfall on to both larger
neighbors. These two examples therefore settle the
whole remainder of the table.

| Falls | 0 rises | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 3 | 4 | 5 | 6 |
| 2 | 1 | 2 | 4 | 7 | 11 | 16 |
| 3 | 1 | 2 | 5 | 11 | 21 | 36 |
| 4 | 1 | 2 | 6 | **15** | 34 | 68 |
| 5 | 1 | 2 | **6** | 17 | 44 | 104 |

Entries are $U_d(h)$. The two first strict cases are bold.
The [independent counter](../research_directions/isolated-peaks-2026-12-14/fibers.py)
checks the small layers against direct iteration.

The [polynomial theorem](fixed_falls.md) describes what
happens for sufficiently many rises. The last-step rule
works all the way down to the boundary. It also gives
a way to study the coefficients of those polynomials.

The [next calculation](loop_spacing.md) explains why the
number of shared heights grows one degree faster with each
group of four additional falls.
