# Winning words in a bounded multiplier interval

[Guide](../guide/bounded_winners.md) · [Chapter 31](../lean/book/Chapter31.html) ·
[Proof status](#proof-status) · [Research log](../research_directions/inverse-error-2026-12-15/README.md)

## The result [NoLean]

Let $T$ be the shortcut map. Use 1 for a rise from an odd
input and 0 for a fall. A word $w$ of length $n$ is **winning**
if the corresponding visit has the greatest multiplier
$M(w)=3^{h(w)}/2^n$ among visits to its endpoint in at most
$n$ steps, with ties broken by the least starting value.
Here $h(w)$ is the number of ones. This property depends
[only on the word](multiplier_order.md). Each word is
realized by a unique class of starts modulo $2^n$.

**Theorem [NoLean].** There is an infinite binary word and a
finite $K$ such that every prefix wins and every prefix
multiplier lies in $[1,K]$. The set of all such sequences,
allowing any finite $K$, has Hausdorff dimension
$H_2(\alpha)$ in the binary prefix metric. Here
$\alpha=\log_3 2$, and $H_2$ is entropy in bits.

**Corollary [NoLean].** The maximum inverse error at a
single deadline has order **linear**. More precisely, let
$x=a_n(y)$ be the least nonnegative start reaching $y$ by
$n$, let $p$ be the largest multiplier of any such visit,
and put $E_n(y)=\lfloor y/p\rfloor-x$. For some integer $K>0$,
at **every** deadline $n$ we have
$$
  \left\lfloor\frac{n}{4K}\right\rfloor\le
  F_n=\max_y E_n(y)\le n/4 .
$$
The lower bound holds for arbitrarily large targets with the
minimum start itself attaining the largest multiplier in
exactly $n$ steps. In particular
$$
  0<\liminf F_n/n\le\limsup F_n/n\le1/(6\ln3).
$$
The last inequality is the [uniform rotation bound](error_law.md).
The construction does not identify the best constant. The
proof below is a research argument. Lean checks several of
its ingredients, including the full implication from
bounded winners to the inequalities at finite times.

### From a bounded multiplier to a large error

Write $\kappa=\log_2 3$ and $S(w)=\log_2 M(w)=\kappa h(w)-|w|$.
Use the affine equation
$$
 2^nT^n(v)=3^{h(w)}v+C(w),\qquad A(w)=C(w)/3^{h(w)} .
$$
Write $S_i$ for the score of the first $i$ bits. The
[identity in the coordinate $4v+1$](error_law.md#a-charge-at-every-position)
gives
$$
             4A(w)=1-1/M(w)+\sum_{i<n}2^{-S_i}.
$$
Each term in the sum is at least $1/K$. On every positive
binary lift $v=v_0+j2^n$, where $0\le v_0<2^n$ and $j\ge1$,
a winning word gives $a_n(T^n v)=v$ and $E_n(T^n v)=\lfloor A(w)\rfloor$
by [the one-period comparison](one_binary.md). Apply this to
each prefix. See [BoundedCredit](../lean/Collatz/BoundedCredit.lean)
(`linear_errors` and `linear_worst`).

Taking $j=1$ gives witnesses between $2^n$ and $2^{n+1}-1$.
This is consistent with [the restriction for polynomial
tables](table_margin.md). The infinite word cannot occur at a
single natural number. For fixed $v$ on a winning prefix,
$v+\lfloor A(w)\rfloor$ is the inverse estimate and is
bounded by [a constant depending only on $v$](rival_ranges.md).
See `capped_length` and `no_fixed_input`. Thus the construction
takes place in the space of compatible binary residues.
It gives no divergent integer trajectory.

### Many misses on a single row

For every $n$ choose $x$ in $[2^n,2^{n+1})$ realizing
the word of length $n$. Since $x\ge2^i$ for $i\le n$,
each prefix realizes its full error at **this same** $x$.
Write $Y_i=T^i(x)$. Then
$$
             x+\lfloor i/(4K)\rfloor\le Y_i\le K(x+i).
$$
The lower estimate uses $p\ge1$ and the upper one
$A_i\le i$. In the rectangle of rows $0,\ldots,x$
and times $0,\ldots,i$, the cell $(x,i)$ is the only
one equal to $Y_i$, by the [winning lift](one_binary.md).
For any fixed $b\ge1$ the table of size $x+b$ misses
$Y_i$ at every deadline $4Kb\le i\le n$. The heights
are distinct. For example, with
$b=\lfloor n/(8K)\rfloor\ge1$ the same table has misses
throughout the second half of the interval. This refers
to the inverse prediction at the respective deadlines,
with no claim of uniqueness for $b>1$ or of new records.
See [ManyMisses](../lean/Collatz/ManyMisses.lean)
(`row_each_time` and `missed_interval`). Those statements
explicitly assume `BoundedWinners K`.

### A winning prefix need not have a winning child

**Example (core Lean).** The word $11111111011000010$ from
59,135 wins after 17 steps. Its height is 79,924. Appending
a fall gives 39,962, reached in just one rise from 26,641.
Appending a rise, using the representative 190,207 instead,
gives 385,607. A rival from 47,551 arrives in 16 steps
with the same number of rises, twelve. Both children lose.
This rules out extending an arbitrary winning prefix by a
greedy choice of its next bit. See
[ClosedWinner](../lean/Collatz/ClosedWinner.lean).
All three tests use kernel reduction.

## Strategy and dependencies

We choose a long initial segment with a small positive
drift, then independently sample blocks with prescribed
rise counts so the total score fluctuates in a fixed
interval high above zero. A failure of the winning test
admits a shorter description in terms of a rival.
We forbid events that cover all possible first failures.

The main difficulty is dependence over an unbounded span.
On a long comparison most bits can agree. At equal
remaining rise counts we can sometimes **skip** a block
without revealing its letters. At unequal counts we can
**recover** an agreeing block backwards up to a short
list. A bound on possible exits lets us use the backwards
argument even between skipped blocks. The probability
cost of a long comparison will pay for the number of
independent blocks it actually reads.

We use the [positive-drift survival theorem](surviving_words.md),
the [one-step pair estimate](late_rivals.md#a-weight-that-decreases-at-every-step)
at one fixed positive drift, elementary binomial estimates,
[Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830)
and the finite asymmetric Lovász local lemma, for example
[Moser and Tardos, Theorem 1.1](https://arxiv.org/abs/0903.0544).
We give the details of the conditioning and the dependence sets.
All implicit constants below are independent of the final time.

## Two cuts at a first loss

Write $w$ for a prefix of length $t$ that first loses at $t$.
All prefix scores including $S_t$ will be nonnegative in
our sample space. They are positive except at time zero by
uniqueness of powers of two and three. Use a [shortest
beating rival](error_sweep.md#choose-the-shortest-rival)
$v$ of length $s\le t$ with $b=h(v)\le h(w)$. We may take it
winning, so all its prefixes have nonnegative scores. It is
nonempty and
$$
        0\le\Delta=S(v)-S_t<\kappa-1 .
$$
Indeed deleting its first step loses at most $\kappa-1$
in score and a shorter visit cannot even tie the multiplier.

1. Cut $w$ at $d=t-s$ to leave a suffix $u$ of length $s$.
   Put $a=h(u)$ and $\ell=b-a$. Thus
   $\Delta=\kappa\ell-S_d$ and $\ell\ge0$. The aligned
   words $u,v$ meet for the first time at their endpoint,
   since a shared continuation could be cancelled to give
   an earlier loss.
2. Cut $w$ at a position $p\le d$ leaving a suffix $U$
   with exactly $b$ rises. This is possible since
   $a\le b\le h(w)$. Put $g=d-p$. Then $|U|=s+g$,
   $\ell\le g$ and $\Delta=g-S_p$.

For any segment $R$ of length $L$ beginning at time $i$
inside a word whose prefix scores are nonnegative,
$$
                   A(R)\le L2^{S_i}.
$$
Indeed each rise in $R$ contributes one third of the inverse
relative multiplier before that step. The relative score is
at least $-S_i$. See `ballot_segment` and `start_cap` in
[RunOffsets](../lean/Collatz/RunOffsets.lean).

**Counting at the second cut.** Fix $s,g$ and the rival $v$.
The endpoint equations give
$C(U)\equiv2^g C(v)\pmod{3^b}$. Also $A(U)\le(s+g)2^g$.
The integer part of $A(U)$ then determines $C(U)$, and this
constant determines the entire word given its length and
rise count. Thus at most $1+(s+g)2^g$ possible $U$ exist.
See the [packing proof](surviving_words.md) and
[WinnerWord](../lean/Collatz/WinnerWord.lean).
Under independent bits with probability $\alpha$ of a rise,
the probability of $U$ is $(1-\alpha)^g$ times that of $v$.
Sum over $v$ to bound the union. The crucial inequality is
$2(1-\alpha)<1$.

## Reading a comparison in two directions

At each aligned position let $a',b'$ be the remaining rise
counts, and $c'$ the difference of the two remaining constants,
rival minus original. With current inputs $X,Z$ we have
$$
                  c'=3^{a'}X-3^{b'}Z .
$$
Thus $3^{\min(a',b')}\mid c'$. We call $(a',b',c')$ the
label. At the initial cut $a,b,c$, we have
$$
  |c|/3^a\le 3^\ell A(v)+A(u)\le 2s3^\ell .
$$
Consequently for given counts there are at most
$1+4s3^\ell$ possible initial labels. There are at most
$(s+1)^2$ count pairs.

For the next bits $i,j$ of the original and the rival we have
$i\ne j$ exactly when $c'$ is odd. On removing both bits,
$$
  2c''=c'+i3^{a'-i}-j3^{b'-j}.
$$
The original bit determines the rival bit and the new label.
Discard infeasible transitions. These are the
[first-meeting coordinates](late_rivals.md#three-integers-determine-the-next-comparison).

**Skipping.** Suppose all original prefix multipliers are
at most $K$. Whenever $a'=b'$, the rival's prefix multiplier
is $2^\Delta$ times the original one, hence below $2K$.
The segment estimate on the remaining two words implies
$$
       0<|X-Z|=|c'|/3^{a'}\le 2sK
$$
before the first meeting. A common stretch of $L$ bits
forces $2^L\mid X-Z$. Conversely $2^L\mid c'$ forces a common
stretch of length $L$ if that many steps remain. The offset
then becomes $c'/2^L$. If the rise count in this stretch
is prescribed, the whole exit label is determined without
reading any bits. See `forced_agreement`, `equal_gap` and
`skip_bound`.

**Recovering.** If the two paths read a common block $W$
of length $L$ with $H$ rises and exit label $(a',b',c')$,
the entrance offset is
$$
            2^L c'+(3^{b'}-3^{a'})C(W).
$$
It is divisible by $3^{\min(a',b')+H}$. When $a'\ne b'$,
divide out $3^{\min(a',b')}$ to determine $C(W)$ modulo
$3^H$, since $3^r-1$ is a unit for $r>0$. For given $L,H$
and exit label, at most $1+\lfloor Q\rfloor$ such blocks
can have $A(W)\le Q$. See `recover_block` in
[AgreedBlock](../lean/Collatz/AgreedBlock.lean).

**The exits of a run.** Take any aligned interval of $L$
bits whose exit counts are equal, say $h,h$. Let $c_0$
be its entrance offset and $D$ the difference of inputs at
its exit. With interval words $U,V$ we have
$$
        c_0/3^h=2^L D+C(V)-C(U).
$$
The original multiplier at the exit is at most $K$.
The rival multiplier there is below $2K$. Both full words
have nonnegative prefix scores, so $C(U)/2^L\le LK$ and
$C(V)/2^L\le2LK$ by the segment estimate, multiplying by
the segment multiplier. Thus
$$
          |D-c_0/(2^L3^h)|\le2LK .
$$
For a given entrance label and original rise count, $h$
is known. There are at most $4LK+1$ possible exit labels.
The number of possibilities depends on the interval length
and the multiplier cap, even if the remaining comparison
is much longer. See `run_exit` in RunOffsets.

## Probabilities for predictable mismatches

Suppose each fresh original bit has conditional rise probability
$P$ given the past. The mismatch indicator is known before
revealing that bit. For some $z>1$ suppose
$$
           (1-P)z+P/z\le\rho<1 .
$$
At a mismatch multiply a running weight by $z^{j-i}/\rho$,
and at an agreement leave it unchanged. The conditional
expectation cannot increase. Failed comparisons may receive
weight zero. On completing an alignment with a fixed initial
label, $\sum(j-i)=\ell\ge0$, so the chance of at least $k$
mismatches and completion is at most $\rho^k$.

We use $z=4/3$, $\rho=0.97$ for $P\ge0.63$, and
$z=11/10$, $\rho=0.995$ for $P\ge0.55$. When sampling a
block conditional on a successful draw of probability
$q_*$, charge one further factor $q_*$ in the weight.
This is valid by taking expectation on the raw block,
giving weight zero on failure. At a skipped independent
block with no letter read and no mismatch there is no charge.
See the finite tree inequality and the numerical comparisons
in [PredictableFlips](../lean-mathlib/CollatzAnalysis/PredictableFlips.lean).

## Independent sampling with a uniform cap

Fix an integer $m$ sufficiently large and keep it fixed for
all time. Put
$$
         K=2^m,\qquad B=\lceil m^{3/2}\rceil,\qquad
         R=m^{7/8},\qquad p_0=\alpha+10^{-4}.
$$
We have $0.63<\alpha<0.64$ by comparing $2^{100}$ with
$3^{63}$ and $3^{64}$. Let $r_0=\kappa p_0-1>0$.

**Initial segment.** Draw $m$ independent bits at probability
$p_0$ of a rise. Condition on winning at $m$ and
$S_i\ge r_0i/2$ for $C_0\log_2 m\le i\le m$, with $C_0$
a fixed positive constant. The probability of winning is
bounded below by a positive constant by [survival above
the threshold](surviving_words.md#a-threshold-for-survival).
The probability of violating the score condition is $o(1)$
by a geometric sum of Hoeffding bounds. Hence conditioning
costs a fixed factor independent of $m$.

**Subsequent blocks.** Independently choose blocks of length
$B$. In block $j\ge1$ prescribe
$$
       H_j=\lfloor\alpha jB\rfloor-\lfloor\alpha(j-1)B\rfloor
$$
rises. Require all partial scores relative to its beginning
to have absolute value at most $R$. At boundaries the total
score differs from $S_m$ by at most $\kappa$. Consequently
every allowed sequence satisfies
$$
   0\le S_i\le m\quad(i\ge0),\qquad
   S_i\ge r_0m/3\quad(i\ge m)
$$
for all sufficiently large $m$. This uses $S_m\le(\kappa-1)m$
and $R=o(m)$. A segment within one block, starting at its
beginning, has $A\le B2^R$.

We need both a comparison with the independent $\alpha$ law
and a way to read a single block with little cost for conditioning.
The uniform law at a fixed count can force a fall near its end,
which would invalidate the predictable mismatch estimate. We
therefore use the following law.

### A block that can be read adaptively

Fix $\varepsilon=10^{-6}$ and choose a large integer $C_*$
independent of $m$. For a block with prescribed count $H$,
let $r$ be the number of positions left and $f$ the number of
rises still needed.

* While $r>C_*$, draw with probability $f/r$ of a rise, clipped
  to $[0.60,0.67]$. Mark failure if the proportion lies outside
  that interval at **any** $r\ge C_*$, checking also $r=C_*$.
* For the last $C_*$ steps draw with rise probability $0.55$
  until all required falls have been used, then force rises.
  Mark failure if the final count is wrong or the partial-score
  bound fails. A failed draw can be continued with arbitrary
  probabilities in $[0.55,1]$.

Use the distribution conditional on success. Its success
probability is at least $1-\varepsilon$ for all large $m$.
To see this, compare the first part up to failure to a
uniform permutation with $H$ ones, which uses the exact
remaining proportion. Since $H/B=\alpha+O(1/B)$, sampling
without replacement gives a probability at most
$\sum_{r\ge C_*}2e^{-c_0r}$ of any proportion failure for
a constant $c_0>0$. At $r=C_*$ at most $0.40C_*$ falls
are required. Independent draws at fall probability $0.45$
supply that many except with probability exponentially small
in $C_*$. For the score bound use the independent $\alpha$
law conditioned on exactly $H$ rises, an event of probability
$\gg B^{-1/2}$ by Stirling's formula. The chance the uniform
permutation ever exceeds $R-C_*$ in absolute score is at most
$O(B^{3/2}\exp(-c_1 R^2/B))=o(1)$ by Hoeffding and a union
bound. The final $C_*$ steps can alter the score by at most
$C_*$. First choose $C_*$ large, then $m$ large. This proves
the claimed uniform probability of success.

For a prescribed full block, the probability mass is at
most $C_1\sqrt B$ times its independent $\alpha$ probability,
for a fixed $C_1$. The uniform permutation bound just proved
gives this factor for any first part, up to the fixed
conditioning cost. Prescribing the last $C_*$ bits under the
independent law costs at most another fixed factor.
In particular every allowed full block has probability at most
$$
               2^{-B H_2(\alpha)+O(\log B)}\le 2^{-0.9B}.
$$
Here $H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$, and
$H_2(\alpha)>0.9$. The same density comparison holds on
partial blocks by summation. On any interval of $r$ letters,
the ratio to the independent two-phase law ($p_0$ through
$m$, then $\alpha$) is at most
$$
        C_2(C_1\sqrt B)^{2+r/B}
        =\exp(O((1+r/B)\log B)).                     \tag{1}
$$
There are at most two partially touched tail blocks and
only one initial segment. We will use (1) for shorter
comparisons. For very long ones we use the much smaller
per-block charge $1-\varepsilon$ only on revealed blocks.

## Short rivals and the change of law

We now describe forbidden events covering every possible
first loss after $m$. They are events in a product of
finite probability spaces, one for the initial segment
and one per subsequent block. For an interval event we
include every complete sampling variable intersecting
the interval in its support. We may project a failure
onto fewer letters, ignoring any conditions outside the
specified interval. A projection here means the union
of the local patterns that occur in at least one such
failure. It contains the original event.

Call a rival short if $s\le m^{12/5}$. We always have
$0\le g\le m+1$. For a suffix of length $s+g$ the
logarithmic cost in (1) is $O(m^{9/10}\log m)$.

**Short event at $t$ with $p\ge m$.** Take the union,
over all short $s$ and possible $g$, of the projections
onto the last $s+g$ letters. The support is contained
in the last $\lceil m^{12/5}\rceil+m+1$ letters with
sampling blocks enlarged as above. Here $g\ge S_p\ge r_0m/3$.
For each $s,g$ the packing estimate and (1) bound the
probability by
$$
  \exp(O(m^{9/10}\log m))\,(1+s+g)\,[2(1-\alpha)]^g .
$$
There are polynomially many choices, so the union costs
at most $\exp(-c_2m)$ for some $c_2>0$.

**One transition event for all short losses with $p<m$.**
It only involves the first $m^3$ letters for large $m$.
We prove its probability is at most $m^{-300}$. We can
afford any fixed polynomial number of unions here, since
all the bounds below beat every inverse power of $m$.
Use the independent two-phase law first, then pay (1).

* If $d\ge m$, then $g\ge\ell\ge S_d/\kappa\gg m$.
  At most $g$ initial-segment letters occur in $U$, so
  the change from the $\alpha$ law costs at most
  $(p_0/\alpha)^g$. Packing works as before since
  $2(1-\alpha)p_0/\alpha<1$.
* Suppose $d<m$ and $g\ge m^{97/100}$. Denote the number
  of aligned mismatches by $k$. If $k>100g$, the number of
  labels and the predictable mismatch estimate give at most
  a polynomial times $3^g(0.97)^{100g}$, with
  $3(0.97)^{100}<1$. For $k\le100g$, use packing, weighting
  the rival by the probabilities at its aligned positions,
  i.e. $p_0$ for the first $m-d$ positions and $\alpha$
  thereafter. If $\Delta'$ is the excess number of rival
  rises on the part after $m$, then
  $$
    \frac{\Pr(U)}{\Pr(v)}=(1-p_0)^g
       \left(\frac{p_0/(1-p_0)}{\alpha/(1-\alpha)}\right)^{\Delta'} .
  $$
  Indeed $U,v$ have the same total rise count and the
  extra $g$ positions are all in the initial segment.
  We have $|\Delta'|\le100g$. Since
  $2(1-p_0)((p_0/(1-p_0))/(\alpha/(1-\alpha)))^{100}<0.8$,
  the factor $2^g$ for the possible tags still leaves
  exponential decay in $g$. In both cases the logarithm
  of (1) is $o(g)$.
* Finally $d<m$ and $g<m^{97/100}$. For
  $k>m^{99/100}$ use the mismatch bound again. Its decay
  absorbs both (1) and the number of labels, at most a
  polynomial times $3^g$. For smaller $k$ the lower
  bound on $S_p$ in the initial segment and $S_p\le g$
  give $p=o(m)$, hence $d=o(m)$. We now use positive
  drift on $m-d$ aligned letters.

For this last case consider the cut at original time $m$.
The original score thereafter drops by at most $R+\kappa$
from its value at the cut. Over any prefix after the cut
the rival's relative score differs by at most $\kappa k$.
So both remaining corrections are at most
$s2^{R+\kappa+\kappa k}=2^{o(m)}$. Consequently the
normalized offset $X=c'/(3^{a'}+3^{b'})$ at the cut
has absolute value at most $2^{o(m)}$.

Apply the [pair estimate](late_rivals.md#a-weight-that-decreases-at-every-step)
at $p_0$ through those first $m-d$ aligned letters.
For clarity, its potential $G$ is at most one and at
least $c_3(1+|X|)^{-b_0}$ for fixed $c_3,b_0>0$.
At each nonterminal label the sum over legal edges of
the geometric mean of the two one-bit probabilities
times the new potential is at most $\rho_0G$ for
a fixed $\rho_0<1$. At unequal counts the normalized
imbalance has magnitude at least $1/2$. At equal counts
the absolute normalized offset is at least $1/2$ before
the first meeting. These are precisely the hypotheses
of that step estimate.

Iterate the inequality to the cut, summing distinct paired
prefixes with a possible completion. This bounds the sum
of their geometric means by $2^{o(m)}\rho_0^{m-d}$ per
label. We require only existence of a completion and
never multiply by a number of continuations. The original
prefix has probability at most $2^{o(m)}$ times its
geometric mean with the rival because $k=o(m)$. The
label count and (1) are also $2^{o(m)}$. This proves
the transition estimate.

## Comparisons of intermediate length

Fix $t,s$ with $m^{12/5}<s\le m^4$. Project the first-loss
event with that length onto its last $s$ bits. There are
$\exp(O(m+\log s))$ initial labels since $\kappa\ell\le m+1$.
Under the independent two-phase law, divide these bits
into $J=\lfloor s/L\rfloor$ full pieces of length $L=20m$
and a remainder. Use the following alternatives.

* At least $J/10$ pieces contain a mismatch. For a fixed
  label this costs at most $0.97^{J/10}$.
* More than $9J/10$ pieces have complete agreement.
  In any such piece the remaining counts must be unequal
  because $2^L>2sK$. Record which pieces have mismatches,
  both bit strings on those pieces and the remainder, and
  the rise count on each agreeing piece. Read backwards
  from the final label $(0,0,0)$. Each agreeing piece has
  $A\le LK$, so the recovery lemma gives at most $1+LK$
  choices. We have at most
  $$
      2^J\,2^{2L(J/10+1)}((L+1)(1+LK))^J
  $$
  possible original strings. The logarithm to base two
  is at most $(1/5+1/20+o(1))s$. Each original string
  costs at most $(0.65)^s$ under the independent law.

These arguments concern projections of genuine comparisons.
They use only the existence of the indicated labels and bounds.
Since $m+\log s=o(s/m)$ and
$(1+s/B)\log B=o(s/m)$ uniformly in this range, the union
over labels and (1) give an event of probability at most
$\exp(-c_4s/m)$ for a constant $c_4>0$.

## Very long comparisons reveal only selected blocks

Fix $t,s$ with $s>m^4$ and fix one initial label. The aligned
interval has some full tail blocks and at most two partial
tail blocks. It may also touch the initial segment. Treat
partial blocks and the initial segment as edges, of total
length at most $2B+m$. Read their letters where needed.

At entry to a full block, **skip** it exactly when the
remaining counts are equal and the offset is divisible
by $2^B$. Otherwise call the block active. For genuine
comparisons the skip rule is deterministic. The next label
after a skip follows from the old one and the prescribed
number $H_j$ in that block. No part of the decision needs
to inspect its letters. On all other inputs one may stop
if the label would be infeasible.

For each possible set of active blocks take a separate
event. It is the projection of the corresponding genuine
first-loss patterns onto the edge variables and the active
blocks. It only depends on those variables. For the fixed
interval and initial label these events are disjoint. In
fact, changing letters in skipped blocks, keeping their
counts, cannot change the label at the next block. Run
the comparison forward, ignoring any feasibility tests
internal to a skip. At active blocks it determines every
rival bit from the original one. Hence the active set,
the revealed comparisons and the number of mismatches
are determined on each projected event.

If there are $j$ active blocks, each of the at most $j+1$
stretches of consecutive skips has length in bits at most
$\log_2(2sK)$. At its beginning the input difference is
a nonzero integer bounded by $2sK$, divisible by two
to the power of the entire stretch length. Thus
$$
   s\le 2B+m+jB+(j+1)\log_2(2sK),\qquad
   j\gg\frac{s}{B+\log s}.                                \tag{2}
$$
In particular $B=o(j)$ uniformly here. We will show
that at any given $j$ the **sum** of the probabilities
of these projected events is at most $\exp(-c_5j)$
for a positive constant $c_5$. A binomial charge for
arbitrary locations of the active blocks would be
unaffordable. The forward skip rule avoids it.

### Many active blocks contain mismatches

Condition first on the edge variables. In reading
the full blocks, the decision to reveal a block is
made before sampling its bits. Use the predictable
mismatch bound with $z=11/10$, $\rho=0.995$ and
one factor $1-\varepsilon$ in the weight per active
block. The raw sequential sampler has rise probability
at least $0.55$. Given the past, the conditional expected
weight after a sampled block is at most the weight on
entry by the success probability bound. A skipped block
changes no weight. This proves the bound on the whole
adaptive decision tree, without specifying the subset
of blocks first.

If at least $j/10$ active blocks contain mismatches,
there are at least $j/10$ mismatches on full blocks.
The sum of rival minus original bits on those blocks
is at least $-(2B+m)$, since the sum on the whole
comparison is $\ell\ge0$ and there are no mismatches
on skipped blocks. Therefore the probability is at most
$$
       z^{2B+m}\left(\frac{\rho^{1/10}}{1-\varepsilon}\right)^j .
$$
This decays exponentially in $j$ since
$\rho<(1-\varepsilon)^{10}$ and $B=o(j)$. The estimate
is uniform in the edges.

### Most active blocks consist of agreements

Suppose fewer than $j/10$ active blocks contain a mismatch.
Every other active block consists of agreements at unequal
counts. We count assignments on the active blocks, again
for fixed edges. Divide them into consecutive runs separated
by skipped blocks. The following is an encoding, with
upper bounds on the number of possible codes.

1. Record the run lengths in blocks as a composition of $j$,
   and mark the blocks containing mismatches. This costs at
   most $2^{2j}$. On the marked blocks give both strings,
   at cost at most $2^{2Bj/10}$. The initial edge determines
   the first label on the full blocks, so the initial number
   of skips is forced.
2. Given the entrance to a run of $r$ active blocks, its
   length is $rB$ and its total original rise count is
   prescribed. If a skip follows, the exit counts are equal.
   The exit estimate gives at most $1+4rBK$ choices for
   the entire exit label. This label in turn **determines**
   the number of skips before the next active block. At the
   last run we can spend one bit to specify whether there
   are trailing skips. If there are none, determine the
   exit backwards from the terminal label, allowing both
   words on the final partial edge at cost at most $2^{2B}$.
   Thus no locations or lengths of skipped intervals have
   to be listed. The product of the exit bounds over all
   runs is at most $2^{O(j(m+\log B))}$, since the sum
   of the run lengths in blocks is $j$ and $\log_2 r\le r$.
3. Within each run read backwards from its chosen exit.
   On marked blocks the two specified words determine the
   preceding label. On each remaining block the prescribed
   number of rises and $A\le B2^R$ leave at most $1+B2^R$
   possibilities by backwards recovery. Each choice yields
   the preceding label. Reject any inconsistent data.

The code determines the active positions and their letters.
When a code is valid the probability of the indicated assignment
on the $j$ independent blocks is at most $2^{-0.9Bj}$,
regardless of what happens at the skipped blocks. The logarithm
to base two of the total code count is at most
$$
         \tfrac15 Bj+O(B+j(m+\log B)+jR)=
         (\tfrac15+o(1))Bj.
$$
This proves exponential decay, even in $Bj$, in this second
case. No assumed independence of different comparisons is
used.

Together the two cases prove the promised bound. In
particular, if every projected event $E$ at these fixed
$t,s$ is assigned weight
$x_E=\exp(\gamma(j+3))\Pr(E)$, with a small fixed
$\gamma>0$, then summing over all $j$, initial labels and
active sets gives
$$
     \sum_E x_E\le \exp\left(-c_6\frac{s}{B+\log s}\right) .       \tag{3}
$$
Indeed (2) absorbs the $\exp(O(m+\log s))$ initial labels
uniformly for $s>m^4$. The extra three allow for the edges.

## Avoiding every first loss

Take the events just defined for all $t>m$. Give the
transition event weight $m^{-140}$, the short event at
$t$ weight $\exp(-c_2m/2)$, and the intermediate event
at $t,s$ weight $\exp(-c_4s/(2m))$. Use (3) for very
long comparisons. Discard null events, which are empty
on the support. Join two distinct events when their
sets of independent sampling variables intersect.

For any one sampling variable the sum of the weights
of events involving it is $O(m^{-100})$ uniformly in
its location. Indeed there is only one transition event,
and only polynomially many short events can involve it.
For each length $s$ there are at most $s+B+m+1$ possible
end times whose interval touches the variable.
Summing the intermediate estimates costs less than
any inverse power of $m$. For the very long comparisons
use (3) and $B+\log s\le 2\sqrt s$ for $s>m^4$ and large
$m$. Thus the same assertion holds there. This estimate
uses an interval to count candidate end times. The
actual support of a projected event still excludes all
skipped blocks.

All weights are below $1/2$ for large $m$, so
$\prod_{E'\sim E}(1-x_{E'})\ge\exp(-2\sum_{E'\sim E}x_{E'})$.
For the first three types of event the number of involved
variables is $O(m^4)$, hence the exponent is $o(1)$.
For a very long event it is at most $j+3$ variables, so
the loss is absorbed by $\exp(\gamma(j+3))$. We conclude
$$
          \Pr(E)\le x_E\prod_{E'\sim E}(1-x_{E'}).
$$
The finite asymmetric Lovász local lemma applies to
every finite selection of the events. The product of
the finite supports is compact and the events are
unions of cylinders depending on finitely many variables.
Hence some sequence avoids all events. Its initial
segment wins and any later first loss was covered.
All its multipliers stay in $[1,2^m]$.

## How large is the set of solutions?

Use distance $2^{-i}$ when the common prefix has length
$i$ before the first disagreement. Parity coding identifies
this metric with the usual 2-adic distance on the compatible
starting residues. The upper dimension bound follows from
the fact that every winning prefix has at least $\alpha n$
rises. The binomial count of all these words is at most
$2^{nH_2(\alpha)+o(n)}$ since $\alpha>1/2$.

For a lower bound, take any finite collection of forbidden
events. The standard conditional proof of the local lemma
gives, for any cylinder $W$,
$$
 \Pr(W\mid\text{avoid the collection})\le
 \Pr(W)\prod_{E\text{ touching }W}(1-x_E)^{-1}.
$$
For completeness, the lemma's induction bounds the probability
of $E$ conditioned on avoiding any other events by $x_E$.
Split those events into neighbors and non-neighbors of $E$.
In the numerator discard the neighboring restrictions and
use independence of the non-neighbors. In the denominator
put the neighbors back one at a time, losing at most the
reciprocal of the corresponding product by induction.
The same proof with $W$ in the numerator gives the displayed
inequality without requiring a weight for $W$.

A length-$n$ prefix touches at most $2+n/B$ variables.
Use the per-variable weight bound, then (1), and the fact
that $S_n=O(m)$ for every permitted prefix. Under the raw
law such a prefix has probability
$2^{-nH_2(\alpha)+O(m)}$. Thus the conditional measures
satisfy a uniform cylinder bound
$$
       C_m\,2^{-n(H_2(\alpha)-O(\log B/B))}.
$$
A diagonal limit along increasing finite lists preserves
this bound. The limiting measure gives each forbidden
event mass zero and is supported on avoiding sequences.
The mass distribution principle, or summing the bound
over a cylinder cover, gives dimension at least
$H_2(\alpha)-O(\log B/B)$ for this $m$. Take the union
over arbitrarily large fixed $m$. This proves the equality
for the family with some finite cap. No equality of
dimension for a single fixed cap is asserted.

## Proof status

| Part | What has been checked |
| --- | --- |
| Winning tests, alignment and the two cuts | [ShortRival](../lean/Collatz/ShortRival.lean), [NewRival](../lean/Collatz/NewRival.lean), [WinnerWord](../lean/Collatz/WinnerWord.lean) and [PairOffset](../lean/Collatz/PairOffset.lean) give the finite ingredients. |
| Fixed multiplier cap | [BoundedCredit](../lean/Collatz/BoundedCredit.lean) proves the lower bound assuming `BoundedWinners K` and excludes a fixed natural input. [ManyMisses](../lean/Collatz/ManyMisses.lean) uses the same premise across all earlier times. |
| Agreeing bits | [AgreedBlock](../lean/Collatz/AgreedBlock.lean) proves the skip and recovery rules. [RunOffsets](../lean/Collatz/RunOffsets.lean) gives the interval and separation inequalities. |
| Probability | [PredictableFlips](../lean-mathlib/CollatzAnalysis/PredictableFlips.lean) proves the weighted finite tree inequality and numerical prices. [PairBarrier](../lean-mathlib/CollatzAnalysis/PairBarrier.lean) and [PairLabel](../lean-mathlib/CollatzAnalysis/PairLabel.lean) provide the one-step estimate at positive drift. |
| [NoLean] | The sampling construction, use of the finite bounds on projected events, coding of the runs, local lemma argument, dimension calculation and unconditional lower bound are written proofs. |

The local lemma is classical. The alignment method is related
to [Weaver 187, §6](https://rstation.ai/problems/collatz/papers/187/v1).
The [critical survival law](critical_words.md) concerns the
probability of winning under unconditioned critical sampling.
It allows a set of probability zero to have full dimension
among winning sequences. Our extra restriction is that even
the **largest** prefix multiplier be bounded on each sequence.
The [fixed-band exit theorem](sections/rational_constraints.tex)
for positive integer orbits is consistent with this distinction.

**Open question** Can the positive lower rate be raised
to the upper rate $1/(6\ln3)$? A proof that the
[greedy order](error_sweep.md) always wins would answer this.
Our construction permits many orders at the cost of a
large cap. It leaves the behavior of any particular
positive integer to a separate argument.
