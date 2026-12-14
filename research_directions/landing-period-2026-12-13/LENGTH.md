# Lengths measured on the ordinary map and the shortcut

[Guide](../../guide/short_periods.md) · [Report](../../research_report/local_periods.md)
· [Counts of jumps](LOCAL.md) · [Distribution of small values](FREQUENCY.md)

## The local lower bound

Let $P>0$ be a period of a nontrivial positive cycle of the
shortcut $T$. Let $O$ be the number of odd inputs on this lap,
omitting its repeated endpoint. With just the standard axioms
of Lean we have
$$
                P\ge 14187,\qquad O\ge8951.
$$
The corresponding lower bound on every period of a nontrivial
positive cycle of the ordinary map is **23,138**. See
[`Grid.Local.length` and `ordinary_length`](../../lean-mathlib/CollatzAnalysis/LocalLength.lean).

The purpose of these numbers is to show the strength of an
end-to-end proof using only the interval already checked in
the elementary project. Much larger lower bounds follow using
the [external results](COUNTS.md#what-additional-information-would-remove-a-row)
of Bařina and Hercher.

## A short interval of slopes

[The interval proof](../../lean/Collatz/PrefixMerge.lean)
through $2^{22}$ puts the minimum $x$ above $2^{22}$. The
[general comparison](../../lean-mathlib/CollatzAnalysis/ShortValues.lean)
moves the start there without changing either count.
Suppose $P<14187$ or $O<8951$. Then $5P<8O$ gives $P\le14320$.

The closure condition implies $2^P>3^O$. Since
$1054/665<\log_2 3$, this gives $1054O<665P$. In the other
direction, suppose $P/O\ge12079/7621$. The
[logarithm enclosure](../../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
then gives
$$
   \Lambda=P\log 2-O\log 3>P/22300000.
$$
The [suffix bound](COUNTS.md#from-the-argument-about-suffixes-to-a-small-interval)
implies
$$
       2(x+1)P < (P-O)(22300000+P).
$$
Since $P-O<3P/8$, we would have
$x+1<3(22300000+14320)/16=4183935<4194304$. Thus
$$
             \frac{1054}{665}<\frac PO<\frac{12079}{7621}.
$$

## The last pair

The fractions have cross-difference one. Both
$i=665P-1054O$ and $j=12079O-7621P$ are positive integers, with
$$
      (P,O)=i(12079,7621)+j(1054,665).
$$
Increasing either coefficient beyond one forces both of the
desired bounds. So $(P,O)=(13133,8286)$. These counts are
coprime and $13133\log 2-8286\log 3>1/2007$. The
[balanced-word estimate](FREQUENCY.md#the-balanced-word)
gives
$$
              6x\log2\le 2008(8286+\log2).
$$
The right side requires $x<4001000$, again too small.
For the original argument on the position of odd inputs see
[Halbeisen and Hungerbühler (1997), Lemmas 4 and 5](https://doi.org/10.4064/aa-78-3-227-239).
This numerical application uses no enumeration of starts or words.

## Why adding the two counts is valid

A shortcut path of $P$ steps expands to exactly $P+O$ ordinary
steps. Conversely, an ordinary path ending at an odd number can
always be contracted, since a halving after $3x+1$ cannot be
the missing last step. An arbitrary positive ordinary cycle
can be rotated to an odd input by following its initial halvings.
This preserves its length and allows the contraction. See
[`StepCounts.compress` and `transfer`](../../lean/Collatz/StepCounts.lean).

For comparison, the entirely separate [conditional result with
gaps](FREQUENCY.md#what-verification-would-suffice) would imply
at least $332185122221+209585477303=541770599524$ ordinary
steps under its extra coverage assumptions. Both conversions
use the same transfer lemma.

## Checks

The [step-count queries](../../lean/step_counts_verification.txt)
and [Mathlib queries](../../lean-mathlib/local_length_verification.txt)
use only standard Lean axioms. The interval proof is the one
already used for [17 landings](LOCAL.md). Its cached artifact
was reused. The new length calculation takes a few seconds with
imports ready. See the [core](../../lean/README.md#counting-small-cycle-values)
and [Mathlib](../../lean-mathlib/README.md#counting-small-cycle-values)
commands.
