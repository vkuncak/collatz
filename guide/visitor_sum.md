# What if we add the exceptions at every depth?

[Chapter 32](../lean/book/Chapter32.html) · [Proof](../research_report/visitor_sum.md) ·
[The test at the least start](odd_visitors.md)

On odd numbers a jump applies $3x+1$ and divides by two
until the result is odd again. Record the number of
divisions at each jump. All the starting numbers giving
the same list form one residue class, called a cylinder.

If we want to know whether some smaller number can visit
our target in at most as many jumps, [Chapter 26](odd_visitors.md)
gives two tests. The multiplier comparison decides this
for all sufficiently large members of the class. Only
its very first positive member can still fail. Such a
class would be exceptional.

## Counting the possible failures

Let $E_h$ be the fraction of odd numbers in exceptional
classes at depth $h$. We already knew that $2^h E_h$
tends to zero. That alone would allow it to decrease
as slowly as $1/h$.

**Theorem (Lean with Mathlib).** Even after multiplying
each fraction by $2^h$ the series converges.
$$
              \sum_{h\ge1} 2^h E_h<\infty.
$$
We also have $h\,2^h E_h\to0$. Both conclusions are
[formalized](../lean-mathlib/CollatzAnalysis/VisitorSeries.lean)
without an external estimate as a premise.

## Group the classes by the extra divisions

If $h$ jumps use $h+e$ divisions, then in shortcut steps
we have $h$ rises and $e$ falls. Each class has relative
weight $2^{-h-e}$ among odd numbers. After rescaling,
a class contributes exactly $2^{-e}$.

Imagine a table with one row per depth $h$ and one
column per fall count $e$. How much can one column cost?

* **How far down can it go?** The earlier bound puts
  each possible exception below $2^{e+2}$. A start
  below $2^m$ must have a fall within $m+1$ steps.
  Even if it grows as quickly as possible, its next
  bit allowance is about $5m/3$ or less. Iterating
  gives $h\le 3(e+7)(5/3)^e$.
* **How many classes in one cell?** The [new test](../research_report/visitor_sum.md#paying-for-a-second-visit)
  bounds their number by $2^{343}e(9/8)^e$. The leading
  constant is large. Its independence from both the
  depth and the number of falls is what matters.

Multiply the growth factors with the weight of a class.
We get $(5/3)(9/8)/2=15/16$. Even after accounting for
the remaining polynomial factor in $e$, the sum over
the columns converges. For the limit, multiplying a
single cell by its row number costs at most the same
whole-column bound. Every fixed column eventually ends.

## A usable cutoff for one word

The big constant need never enter a finite test. For a
winning word with $e$ falls and least start $x$, find the
smallest integer $M\ge2$ such that
$$
         M\ge\frac{3^k}{3^k-2^d}
$$
for every $1\le k,d\le3e+1$ with $2^d<3^k$.
Only the largest eligible $d$ at each $k$ matters.
If $x\ge Me$, the class already passes the strict test.
The [core Lean proof](../lean/Collatz/VisitorGap.lean)
uses the cost of falls on the **visitor's** path.
The visitor can take as long as it likes.

The [polynomial version](../lean-mathlib/CollatzAnalysis/VisitorSize.lean)
takes a two-logarithm estimate from Rhin as an explicit
premise. It works with $M=2+(3e+1)^{14}$. That premise
is unnecessary for the theorem about the sum.

The [comparison on the original row](clock_agreement.md)
excludes every exception through 646 odd steps and,
at any depth, with at most 341 falls (Lean with one
native check). This uses a separate argument.

**Open question** Can a least member ever fail after
a word wins? Convergence of this series is compatible
with one exceptional class at every large depth.
