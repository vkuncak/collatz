# Seeing the return class in a different base

Supplement to the guide’s related work and §4.18. The
[comparison of Lean projects](../research_directions/related-work-notes-2026-12-12/10-formalizations.md)
follows the papers behind each implementation.
The [book’s reading list](https://vkuncak.github.io/collatz/related-work.html#lit-formalization)
links to their repositories and to the bibliography.

## A question from the literature

We want to recognize visits to $S=20+27\mathbb N$ while following
the shortcut $T$. In [Eliahou and Verger-Gaugry’s base $3/2$](https://doi.org/10.5802/crmath.662)
each **odd** step simply writes a 1 on the right. Their Question 20
([arXiv Question 4.4](https://arxiv.org/abs/2504.13716v1)) asks what to
do at an **even** input. Start with an example.

Double $20$ and divide by three. The remainder is $1$, the rightmost
digit. Start again from the quotient $13$. The next two remainders are
$2$ and $1$. Thus $20$ ends in $121$. In fact $121$ is a test for
membership in $S$. Here is why. If two numbers have the same last
digit, their difference is $3s$ for some integer $s$. Their quotients
then differ by $2s$. Each extra matching digit requires another factor
of three in the original difference. The converse works too.

## A three-state division rule

Write the input as $n=2m+c$. Initially $m$ is the desired half and
$c=0$. Suppose the next input digit is $a$. Write the output digit $b$
and keep the carry $c'$ given by

$$
2(c+b)=a+3c',\qquad b\in\{0,1,2\}.
$$

The table runs from the least significant digit towards the most
significant one. Each entry is an output digit followed by the next carry.

| Current carry | Read 0 | Read 1 | Read 2 |
|---|---|---|---|
| 0 | 0, 0 | 2, 1 | 1, 0 |
| 1 | 2, 2 | 1, 1 | 0, 0 |
| 2 | 1, 2 | 0, 1 | 2, 2 |

For $20$, read $2101121$ **from the right**. The first input digit
$1$ gives $2$ with carry $1$. Reading $2$ then gives $0$ with carry $0$.
Continuing gives $0021202$, the numeral for $10$. The rule reverses
ordinary digitwise doubling with [Marsault and Sakarovitch’s converter](https://arxiv.org/abs/1208.5412v2).
The [report supplement](../research_report/rational_digits.md) explains
why three states are necessary in this model.

## Looking one step ahead

* An odd input enters $S$ just when it ends in $12$. For instance $13$
  goes to $20$.
* An even input enters $S$ just when it ends in $112$. For instance $40$
  goes to $20$.
* A fixed number of rightmost digits cannot decide which branch
  applies. For any width $k$, adding the odd number $3^k$ keeps the suffix
  and reverses parity. Compare $20$ and $47$ at width three.

Given a parity word with three rises, the endpoint’s membership in $S$
is already fixed. If we want the **first** visit, earlier prefixes must
also be checked. This is why the
[landing algorithm](../lean/Collatz/Return.lean) still needs its stopping
rule. In [the digit lesson](../lean/Collatz/RationalDigits.lean),
`RationalDigits.enters` checks the two tests and `RationalDigits.extra_digits`
gives the exact count for longer words.

## Following several climbs in succession

[Justin Alick](https://github.com/justinalick/collatz-m-cycles-101-lean)
and [Lee Marshall](https://doi.org/10.5281/zenodo.24425005) look at
successive odd runs between local minima. Suppose an unusually long
run just occurred. The next odd run has to start from an integer
with very specific arithmetic. Bounding the two runs independently
throws away this information.

The [period calculation](../research_directions/landing-period-2026-12-13/PERIOD.md)
applies this idea to a different count. We follow climbs at residue
26 and record every visit to $20\bmod27$. The proof allows a variable
number of visits before restarting the estimate. The same source
gives a second option for the large-period logarithm input, using
Marshall’s [`effMeasure100`](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond/Main.lean#L20-L63).
The [five adapted modules](../lean-mathlib/CollatzAnalysis/Gelfond/README.md)
prove that logarithm estimate in the separate Mathlib project.
See also the [older four-count comparison](../research_directions/related-work-notes-2026-12-12/03-hercher.md)
for the distinction between local minima and landings.

The [smaller bounds](short_periods.md) show what the imported
logarithm argument and our own verified interval together give.
The theorem for 17 has only the standard Lean axioms. Variable
windows raise this to 23 with a single native check.
