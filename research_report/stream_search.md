# Counting and reporting the starts that still need a descent proof

[Guide](../guide/stream_search.md) · [Chapter 51](../lean/book/Chapter51.html) ·
[Program](../research_directions/inverse-error-2026-12-15/streams.py) ·
[Run log](../research_directions/inverse-error-2026-12-15/stream_results.txt)

Fix $N=2^k$, $k\ge2$, and the shortcut map $T$.
Let $Z_t$ count the starts $2\le x<N$ for which $T^i(x)\ge x$
at all $1\le i\le t$. All time parameters count **shortcut**
steps. Consider the following three tasks.

* Count $Z_t$ exactly.
* Stream the pairs $(x,T^t(x))$ for these starts.
* Given $D\ge t$, decide if every $2\le x<N$ drops by $D$.
  A positive answer proves convergence through $N$ by strong
  induction and the immediate drop of $N$. A negative answer
  furnishes a witness to a missed deadline.

We give finite identities in Lean, then a written deterministic
algorithm for implementing them. Below, $O^*$ suppresses factors
polynomial in $k$, including the cost of arithmetic on $O(k)$
bits and managing groups and heaps. Listing costs the count
bound plus $O^*(Z_t)$, using the same working space when the
recipient processes one pair at a time. Testing a deadline
polynomial in $k$ has the same bound. For arbitrary $D$, also
allow factors polynomial in $D$ for individual paths. The only
use of an outside stopping-time estimate is to bound $Z_t$.
There is no assumption about a sufficient $D$ for correctness.

## A complete certificate for a given deadline

For a rule $P(i,h)$ on the time and the number $h$ of odd
inputs to date, take the words satisfying it at every positive
time up to $t$. Use their [addresses](count_dates.md) in
$[0,N)$. We assume $k\le t$. Say the rule covers the search
above $F$ if

1. every waiting start at least $F$ satisfies the rule,
2. every accepted prefix satisfies $2^i<2\cdot3^h$.

For $F\ge t$, let $A=2(F+1)$. A general such rule is
$$
              (A-(i-h))2^i\le A3^h.                  \tag{1}
$$
Indeed, a waiting start at least $F$ has all fall outputs
at least $F$. Apply [the shifted comparison](../lean/Collatz/WordComparison.lean),
`WordComparison.ratio` with $W=1$. Since $i-h\le F<A/2$
at any actual count, (1) implies the second test. For an
arbitrary $h$ the Lean code uses natural subtraction $i-h$.
The affine lower bound now gives $2T^i(x)>x$ for accepted
positive starts. No rule with this second property admits
0 at time one.

For any covering rule, checking $2\le x<F$ within the interval
and the selected starts above one is equivalent to the proposed
deadline. All other starts have dropped by $t$. An arbitrary
supplied list can be used if it has no duplicates, passes the
membership tests and has the exact cardinality computed by
ranks. A missing accepted start could be added, contradicting
the cardinality. Checking for duplicates this way is an
alternative certificate, separate from the space analysis of
the generator below.

Lean proves these assertions in [ScreenCover](../lean/Collatz/ScreenCover.lean)
and [ReplayList](../lean/Collatz/ReplayList.lean). See
`paid_cover`, `half_value`, `search_iff`, `census_exact`,
`census_deadline` and `tail_only`.

## Correcting a strict multiplier test

Let $P^+(i,h)$ be the **strict** test $2^i<3^h$. This implies
$T^i(x)>x$ for $x>0$, by the nonnegative affine constant.
For $t\ge2$ the rule excludes both 0 and 1. Thus every
match in the search is really waiting. To recover the
waiting starts it missed, compute
$$
 F(t)=\max_{\substack{1\le i\le t,\ 0\le h\le i\\3^h<2^i}}
       \left\lfloor\frac{(i-h)2^i}{2(2^i-3^h)}\right\rfloor .
$$
An empty maximum is zero. There are only $O(t^2)$ integer
comparisons and divisions on $O(t)$ bits. If $x$ is still
waiting but fails the strict test, use (1) with $F=x$
at a failed comparison. Only necessity of (1) is used
here, which does not require $x\ge t$. Equality of the
powers at positive $i$ is impossible. Rearranging gives
$$
           2(x+1)(2^i-3^h)\le (i-h)2^i.
$$
Hence $x<F(t)$. We have an **identity** at every $t\ge k$
$$
 Z_t=\operatorname{ranked}(P^+,a,b,N)
     +\#\{2\le x<\min(F(t),N):x\text{ waits at }t
                      \text{ and fails }P^+\},\qquad a+b=t.
$$
Direct enumeration of this correction interval is sufficient.
The inequality and its rearrangement are in
[SmallCorrection](../lean/Collatz/SmallCorrection.lean)
(`forbids`, `limit_cover`, `computable_count`). The exact
partition and the zero-correction proof through 447 are in
[ExactWindow](../lean/Collatz/ExactWindow.lean). The kernel
computes $F(65)=F(122)=1,052$. The actual correction is
zero there. No assumption of the coefficient stopping-time
conjecture is needed. Our [compiled check](drop_scores.md)
gives a longer practical range of agreement by a separate route.

## A uniform bound on the correction

If $3^h<c(2^i-3^h)$ whenever $i\le t$ and $3^h<2^i$ as above,
then $2^i<(c+1)(2^i-3^h)$. So $t(c+1)\le 2(B+1)$ implies
$F(t)\le B$. This is `DropScan.limit_gap`.

For $u\ge341$ and $t\le u2^{79}$, [Suffix.long_gap](../lean-mathlib/CollatzAnalysis/Suffix.lean)
supplies $c=2^u$, and $u2^{79}\le2^u$. Take $B=2^{2u}$.
In particular, for $t\le2k$, choose $u=341+\lfloor k/8\rfloor$.
Then
$$
                F(t)\le 2^{682+\lfloor k/4\rfloor}.
$$
The large fixed factor is harmless for the exponent and
useless for the small examples. Use $F(t)$ itself, or the
short agreement theorem, in a program. This is how an earlier
result on **heights** supplies a uniform cost estimate for
**counting**. The exact interval correction takes at most
$O^*(N^{1/4})$ work and polynomial space by direct simulation.
The estimate uses the local Gelfond development adapted from
[Marshall](https://github.com/LeeMarshall1113/collatz-m-cycles/tree/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond).
The [Mathlib proof](../lean-mathlib/CollatzAnalysis/StreamBound.lean),
`StreamBound.verified_count`, has no logarithm or stopping-time
hypotheses. The [axiom check](../lean-mathlib/clock_verification.txt)
uses standard Lean axioms.

## Four list sizes from one recurrence

Give an odd step cost 1 and an even step cost 2. The total
cost of a length-$t$ word with $h$ odd inputs is $2t-h$.
For every accepted prefix,
$$
        2^i<2\cdot3^{h_i},\quad
        5i<5+8h_i,\quad 8(2i-h_i)<11i+5
$$
using $3^5<2^8$. Put $Q=\lceil(11t+5)/32\rceil$.
The cost is at most $4Q$. Greedily cut the shortest prefix
of cost at least $Q$, stopping earlier only at the end
of the word. Repeat twice and take the remainder. Allow
empty pieces at the end. Each of the first three costs
at most $Q+1$. The last costs at most $Q$. This is a
unique split. At fixed lengths and terminal counts in
each piece, both the cut test and the rule on the running
odd counts are local.

Let $G(n)$ be one plus the number of words of cost at most
$n$, including the empty word. Distinguish the first
letter. Then $G(0)=2$, $G(1)=3$, and $G(n+2)=G(n+1)+G(n)$.
The bound $G(n+36)\le2^{25}G(n)$ for $n\ge2$ follows
from the checks at 2 and 3 by the recurrence. The initial
38 cases give
$$
 G(n)\le2^{\lfloor25n/36\rfloor+2}.
$$
Thus each list has size less than $S=2^{B(t)}$ for
$B(t)=\lfloor25(Q+1)/36\rfloor+2$.

* At $t=\lfloor1.5k\rfloor$, $B(t)\le 0.3581k+4$.
* At $t=\lfloor1.91k\rfloor$, $B(t)\le 0.456k+4$.

See [PieceCost](../lean/Collatz/PieceCost.lean),
[CostCuts](../lean/Collatz/CostCuts.lean),
[CostPool](../lean/Collatz/CostPool.lean) and
[WindowSpace](../lean/Collatz/WindowSpace.lean). In
particular `step_size` and `both_pairs` certify the numerical
inequalities without floating-point assumptions.

## Producing the matches

Let $a$ be the total length of the first two pieces.
If there are further letters, the first two cost at
least $2Q$ together. Since their prefix passes the half
test, $16Q<11a+5$. As $32Q\ge11t+5$, integrality gives
$2a\ge t$. The same conclusion holds for $a=t$.

For a fixed prefix of length $a$, all matching starts have
the same residue modulo $2^a$. Distinct suffixes of the
same length have different complete addresses. Therefore
there are at most $2^{\max(k-a,0)}$ matches at any one
prefix. At either deadline this is at most $2^{k/4+1}$
and fits the list budget. Lean proves these bounds in
`cut_middle`, `suffix_window` and `room_for_window`.

The outputs can carry the current state. If the total
odd count is $H$, a piece starting at position $j$ and
ending at cumulative count $h$ contributes
$$
   -2^j3^{-h}C(\text{piece})\pmod {2^t}
   \quad\text{and}\quad 2^j3^{H-h}C(\text{piece})
$$
to the address and to the ordinary constant respectively.
Add the latter terms to get $C$. Return
$(x,(3^H x+C)/2^t)$. There is no need to reconstruct a
trajectory to find its endpoint. In
[MeetOutput](../lean/Collatz/MeetOutput.lean), `split_output`
and `one_output` prove membership and uniqueness for the
strict rule with these cuts. The split used in `joinedRows`
on the other side of the identity can be any split of
$t$. The resulting set is independent of the cut.
`state_from_four` proves the endpoint formula.

## Less storage by fixing a leading word

At the shorter deadline one can spend some of the time
saved by the count. Enumerate a leading piece by depth
first traversal stopping at cost $R=\lfloor3k/5\rfloor$.
Hold one leading piece at a time. Because $R\le t$, the
leading piece reaches that cost. The four remaining
lists now use
$$
 Q'=\left\lceil (11t+5-8R)/32 \right\rceil .
$$
The same arguments apply, including $2a\ge t$ when
the leading piece is included in the prefix. With
$B_q=\lfloor25(q+1)/36\rfloor+2$, we obtain
$$
 B_{Q'}\le0.254k+5,\qquad B_R+2B_{Q'}\le0.925k+13.
$$
[OuterPiece](../lean/Collatz/OuterPiece.lean) proves
these bounds. In particular the possible output for one
prefix still fits. Storing all the leading pieces would
void the claimed space saving.

## A deterministic algorithm [NoLean]

These are written time and space bounds. Lean verifies the
identities and list sizes, without verifying the heap code,
the Python interpreter or a machine cost model.

Generate each group of four short lists by depth-first
traversal within the budgets. All partial words visited
belong to the corresponding cost pool. There are only
polynomially many choices for the lengths and odd counts
at a fixed number of boundaries. The same is true with
one fixed leading word. Use a sorted list for each piece.
Generate the sums of two lists modulo $M=2^t$ in increasing
order by rotating each row at its wrap, then merging the
rows by a heap with one entry per row. Carry along the
ordinary constant contributions. This uses the
[Schroeppel–Shamir four-list method](https://doi.org/10.1137/0210033).
Negate the prefix contributions before sorting so their
keys $q$ are the negatives of the prefix sums modulo $M$.

For each prefix key $q$, the desired suffix keys $s$ lie
in $[q,q+N)$ on the doubled suffix stream. For a count,
advance two independent copies of the stream to the two
endpoints, counting entries passed. Their difference gives
the answer for this prefix. For reporting, discard stored
keys below $q$, skip any not-yet-processed keys below $q$,
and extend the window to $q+N$. Output $s-q$ and the
current state for every entry in the window. Each stored
key enters and leaves at most once per group. Never
enqueue an entire gap between successive windows. For
$N=M$ the half-open convention still gives at most one
copy of each suffix per prefix.

Sorting, heap insertions, comparisons, exact integer
arithmetic and per-output processing each cost at most
polynomial factors. Each group processes at most $O(S^2)$
pairs using $O^*(S)$ space. With the leading word the number
of outer iterations is less than $2^{B_R}$ and the list bound
becomes $2^{B_{Q'}}$. The direct correction fits within
all three time budgets. We obtain the following bounds.

| $t$ rounded down | Time to count $Z_t$ | Working space for counting or reporting |
|---|---|---|
| $1.5k$ | $O^*(N^{0.7162})$ | $O^*(N^{0.3581})$ |
| $1.5k$ with leading word | $O^*(N^{0.925})$ | $O^*(N^{0.254})$ |
| $1.91k$ | $O^*(N^{0.912})$ | $O^*(N^{0.456})$ |

To report, add $O^*(Z_t)$ to the time. If the output is
consumed immediately the space bound is unchanged. Direct
depth-first enumeration of all growing low words has
polynomial space and a classical exponential rate
$H_2(\log_3 2)\simeq0.9499555$ for the count of full-period
words, where $H_2$ denotes binary entropy. A table of all
pair sums in the new method would use much more space.
These comparisons do not establish a practical crossover.

## The external output estimate

[Rohit Kumar Jha, Theorem 1, version 2](https://doi.org/10.5281/zenodo.25202943)
states upper bounds $O(N^{0.9288})$ and $O(N^{0.9229})$ for
the number of positive starts in any interval of length $N$
that have yet to fall strictly below **half** their initial
value at these two deadlines. We use the interval $[0,N)$.
In [HalfInput](../lean/Collatz/HalfInput.lean) the assumptions
are `HalfInput 150 9288` and `HalfInput 191 9229`.
The definitions use the 10,000th power to avoid real powers.
The implications `two_deadlines` and `remaining_bound` are
formal, and the estimates themselves are external.
Even the relaxed list from (1) with $F=t$ is covered,
so the asymptotic checking algorithm can avoid the power
gap entirely. For that variant handle the starts below
$t$ separately and replay candidates to remove false
positives before continuing them.

**Conditional complexity [NoLean].** Using the respective
estimates, for any proposed polynomial deadline $D$ at
least the chosen cutoff, the algorithm decides the drop
deadline in $O^*(N^{0.9288})$ time and $O^*(N^{0.254})$
space at the shorter cutoff with a leading word, or
$O^*(N^{0.9229})$ time and $O^*(N^{0.456})$ space at the
longer one. A short deadline can already have witnesses
against it. In particular at $k=32$ a uniform first drop
needs 447 steps, far beyond both suggested cutoffs.

## Relation to earlier work

[Terras](https://doi.org/10.4064/aa-30-3-241-252)
gave the parity correspondence and studied the gap between
coefficient and actual descent. [Nashida, Theorems 1.1–1.2 and §17](https://doi.org/10.5281/zenodo.23019994)
improves the classical stopping-time exponent for some ratios
of input length to search length. Lemma 17.1 bounds the
difference in counts via the maximal additive correction at
a first crossing. Its [Lean development](https://github.com/harappa/collatz-terras-bound-improvement)
states a logarithm estimate of Bugeaud explicitly in the
main argument. Our use of a short interval for possible
disagreements is closely related. Here we have an exact
additive term obtained by testing actual starts below a
threshold computed from only the length and odd count.

[Weaver and Wren, rStation 110](https://rstation.ai/problems/collatz/papers/110/v1)
report a gain of $1/251$ over the classical exponent at
the earlier halving deadline $k+\lfloor k/10\rfloor$.
Jha uses longer deadlines and a stronger output estimate.
The word address and its decomposition into blocks are
also present in §2 of Jha's paper. Its Theorem 8 bounds
the number of distinct pairs $(T^t(y),h_t(y))$ after at
least $16k$ steps by $O(N^{0.923})$. This type of image
bound is relevant to [shared futures](fall_clock.md).
Counting different **images** alone does not enumerate all
the starts still waiting. Theorem 1 is the estimate that
fits the present algorithm. Jha's separation argument uses
Evertse's theorem on sums of S-units and gives ineffective
constants.

We regenerated Jha's four supplied numerical moment
certificates from the supplement to version 2 (14 December
2026). The small tests passed. The regenerated JSON lines
matched `certificates.jsonl` byte for byte, and the checker
output matched `expected.txt`. We used CPython 3.12.14,
NumPy 2.5.5 and gmpy2 2.3.2. The commands from the
supplement were

~~~sh
python -B small_cases.py
python -I -B regenerate.py > regenerated.jsonl
cmp certificates.jsonl regenerated.jsonl
python -I -B check.py regenerated.jsonl > recheck.log
cmp expected.txt recheck.log
~~~

This confirms reproducibility of the numerical checks.
We have not formalized the preprint's analytic argument.
The submission here is the combination of independent
piece tests, cost cuts, rank counting, a moving output
window and the transfer to checking deadlines. We make
no priority claim for the general four-list algorithm,
the parity address or the external estimates.

## Small end-to-end tests [NoLean]

The [reference implementation](../research_directions/inverse-error-2026-12-15/streams.py)
implements heap merging and both the strict and relaxed
tests. Its no-argument tests check $2\le k\le11$, at
$t=k,k+1,\lfloor1.5k\rfloor,\lfloor1.91k\rfloor$ with
and without a leading piece. They compare counts and
all emitted pairs against direct iteration.

At $k=18$, $t=27$ the strict list has 3,443 outputs.
Processing one leading word at a time cuts the largest
generated pool from 144 to 34 entries and increases pair
work from 78,542 to 325,908. At $t=34$ the strict test
selects 2,309 starts, the relaxed test 2,377. Both
methods find the same 2,309 waiting starts after the
extra check. The last drop occurs at step 135.
With no extra steps all 2,309 are reported unresolved.
These small measurements concern the algorithm and its
tradeoffs. They do not raise the [Lean interval](drop_scan.md)
or bound the deadline at 64 bits.
