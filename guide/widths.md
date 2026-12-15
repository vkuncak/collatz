# Which widths admit a given loop?

[Chapter 61](../lean/book/Chapter61.html) ·
[Proofs and comparison](../research_report/widths.md) ·
[Reproduction](../research_directions/inverse-error-2026-12-15/check_width.py)

At 63 bits we have an explicit loop with six odd
inputs followed by one even input. At 64 bits that
pattern fails. Can we find **all** widths at once?

## Read a column of a rational cycle

Take a proposed word with $h$ odd inputs in $p$
steps. The exact formula is $2^py=3^hx+c$. To
close it formally take $x=c/(2^p-3^h)$. Each
rotation of the word gives a different starting
phase. As [Lagarias](https://doi.org/10.4064/aa-56-1-33-53)
explains, these fractions give a rational cycle.

We only need residues. A fraction with an odd
denominator makes sense modulo every power of two
by multiplying by the modular inverse of the
denominator. At width $w$ each state after a step
must be below $2^{w-1}$. So check bit $w-1$ of
**every fraction**. All clear means the lap exists.
Any one set means it cannot exist. One step loses
a bit of precision, but we already know its output
must fit in the lower half. That is why the
[necessary test is also sufficient](../lean/Collatz/WidthLaps.lean).

## Two progressions of widths

The bits eventually repeat. For $1111110$ the
fraction is $-665/601$. Its other six phases have
the same denominator. Since $2^{25}$ leaves
remainder 1 modulo 601, only an initial interval
and 25 more columns have to be tested. We find
exactly the widths
$$
             13,26,38,51,63,76,88,\ldots
$$
with $w\ge2$ and $w\bmod25$ equal to 1 or 13.
The [kernel proof](../lean/Collatz/WidthSeven.lean)
checks both progression classes and excludes all
other widths for this pattern. General 64-bit
termination remains undecided here.

## What the same calculation says about ordinary integers

Take $x=64(2^{25k}-1)/601-1$ with $k\ge1$. It
agrees with $-665/601$ in the first $25k+6$ binary
places. Each shortcut step uses up one of these
places. The odd steps are so frequent that
$T^i(x)\ge(729/128)^{i/7}x$ for every $i\le25k+6$.
During those steps, a column $b$ from the list
$12,25,37,50,62,\ldots$ stays zero through time
$t$ whenever $b+t<25k+6$.

We can therefore arrange **simultaneous** absences
for any finite selection of these bits while growing
for any prescribed time. This construction changes
the starting number with the duration. It does
not produce an infinite positive trajectory with
these properties.
