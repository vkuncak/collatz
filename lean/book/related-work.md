# Related work

A useful way to compare two Collatz results is to ask **which inputs
vary, which steps count and what is guaranteed**. A claim about almost
every start may leave out the particular orbit we are looking for. A
claim about every orbit can still supply just one visit.

For a first reading, try [Lagarias’s overview](cite:lagariasoverview2010),
which describes the subject as of 2010, and [Tao’s illustrated
lecture](cite:taoSlides). The links on author names lead to the cited
works. Superscript numbers lead to the bibliography. For implementations, see [other formalizations](#lit-formalization).
Our proof links identify the statements checked in this project.

## What does a parity word determine? {#parity}

For our shortcut $T$, write 1 at an odd input and 0 at an even one.
A word of length $t$ prescribes exactly one starting residue modulo $2^t$.
For example, $11$ means $x\equiv3\bmod4$. This finite coding and the
density-one result for a first drop go back to [Terras](cite:terras1976)
and [Everett](cite:everett1977). A first drop means a visit below the
starting value. Each smaller value still has its own trajectory.

[Bernstein](cite:bernstein1994noniterative) and [Bernstein and
Lagarias](cite:bernstein1996) place the coding in the 2-adic integers.
Consistent longer and longer residue choices determine a 2-adic number.
An ordinary positive start requires the least nonnegative representatives
to stabilize at a positive value. For example, the words $1^t$ have least
representatives $2^t-1$. These approach $-1$ in the 2-adic sense.
No positive integer realizes the infinite string of ones.

The [pair test for the 64-bit peak](results.html#r-residue-pairs)
is a finite application of this coding. Shifting the start
by one makes a word with very few **even** inputs especially
simple. Each of two falls contributes one power of $2/3$,
with a factor of two on the second, modulo $2^s$. The
additional step is to [compare dates of possible rivals](results.html#r-fall-lag)
so that a test at $s=71$ settles a deadline of 73.

There are two different maps here. The parity code sends $x$ to the
bits of its trajectory. Applying $T$ deletes the first bit.
[Bernstein and Lagarias, Theorem 3.1](cite:bernstein1996) study what
happens when we instead **iterate the inverse coding permutation**
modulo $2^n$. Their theorem about cycles doubling in length concerns
that permutation. Its doubling conclusion cannot be applied directly to a cycle of $T$.

## What happens if the numerator overflows? {#machine}

[Chapter 1A](Chapter01A.html) studies unsigned $w$-bit
arithmetic (`Wrap.step`). Its first division puts the state
below $L=2^{w-1}$, where the rule is $x\mapsto T(x)\bmod L$
using the least **nonnegative** remainder. In the
[modulo $2^k$ version](results.html#r-wrap-reduced)
(`Wrap.reduced`) we keep $k=w-1$ bits **after**
performing the exact shortcut. The input representative
matters because division by two cannot be inverted
modulo $2^k$. The [finite agreement test](results.html#r-wrap-board)
uses the same maximum $M$ as Chapter 1.

* [Bannis](cite:bannis2019bits) asked this question in 2019
  with the odd operation and its halving written separately.
  She reported cycles at 9 and 11 bits. The odd result is even
  after reduction, so combining the steps preserves these
  nontrivial cycles. [Sigrist's A323424](cite:sigrist2019cycles)
  also counts cycles for the separate-step convention across
  general moduli, including the cycles at 0 and 1 when present.
* [Pirson](cite:pirson2019bits) gives the odd starts reaching
  zero for 8, 16, 24 and 32 bits. The
  [program documentation](cite:pirson2016program) and our
  32-bit list agree. The [source](https://bitbucket.org/OPiMedia/severalgos/src/709487efa915622d52b8f3d88556887de968cbfb/3np1_mod_problem/Cpp/lib_3np1_mod/lib_3np1_mod.cpp)
  includes a 64-bit routine. A first return to its starting
  odd number can leave the search before a repeat is detected.
  The Lean proof checks a **strict** drop (`Wrap.descent32`).
* [Kannan and Ganesa Moorthy](cite:kannan2016modulo) use
  $1,\ldots,m$ and study short parity patterns giving returns
  (Theorems 2.15 and 3.9). For $m=L$ their transitions agree
  with ours up to the first zero remainder, which they represent
  by $m$. This distinction matters for exits.
* [Laarhoven and de Weger, Theorem 2.1](cite:laarhovendew2013)
  identify the graph on residues modulo $2^w$ with a binary
  de Bruijn graph. [Karras and de Weger, Definition 2](cite:karras2026graphs)
  use the same convention for general moduli. A transition
  is allowed if **some** representative takes it. At a power
  of two the two successors differ by $L$. Keeping just the
  lower-half vertices selects the unsigned loop after its first
  step. This also connects the problem to the graph criteria
  of [Monks et al., §6](cite:Monks2012).

The [results for unsigned words](results.html#chapter-1A)
separate a complete 32-bit test, an infinite family of widths
with cycles and a search by **period** at 64 bits. We did not
find a published classification of all 64-bit starts for
this rule.

### How is overflow handled?

[Ito and Nakano](cite:itonakano2009) send overflows
back to the host to repeat the computation with
unlimited precision. [Georgoulopoulos, §§IV and VI](cite:georgoulopoulos2026)
uses extra guard bits and flags overflow in hardware.
The reported exhaustive datapath test covers inputs
below $2^{20}$. Boundary tests and assertions on every
simulated step give additional checks at 64 bits. Our question concerns
the trajectory obtained by **keeping** the low bits
after an overflow.

[Zhou and Zhou, §3.1](cite:zhou2026network) study
saturation. Even the alternative called modular
wrap-around in Appendix B.4, sensitivity 2, takes
a remainder modulo $2^b-1$ **after** division.
For instance on the odd 12-bit input 1365 that
alternative gives 2048. Our numerator is 4096
and the unsigned program exits at zero.

Two other finite implementations address different questions.
[Yamamoto, §2.2](cite:yamamoto2026bounded) studies a 64-bit
control system. On inputs congruent to 3 modulo 4 its core
takes the bitwise complement. Range preservation for that
rule does not settle termination for the unsigned loop here.
[Oishi, §6](cite:oishi2026ant) realizes the shortcut on a
17-bit circuit for 200 rounds on inputs through 1023.
Each final carry is checked to be zero. Keeping that
carry as an extra observable is useful when testing an
implementation against exact arithmetic.

### From a machine back to an exact orbit

If we remove every vertex with bit $b$ set from the exact
graph modulo $2^{b+1}$, each remaining vertex has just one
permitted successor. [Monks et al., Proposition 6.5](cite:Monks2012)
use the fraction of odd steps on simple cycles to prove
qualitative visit criteria. [Nashida, Lemma 2.4 and Theorem 4.1](cite:nashida2026finite)
describes the lifting of residue paths and termination tests
when expansion and branching are separated. In this graph
there is no branching. A periodic sequence of residues has
a rational 2-adic lift. It may have no positive integer lift.

Our [bit 31 argument](Chapter52.html) keeps a **finite** bound
on the excess of odd steps on every stretch. This controls
the frequency of visits, even when the digit is occasionally
set. It also gives a [bounded search](results.html#r-digit-first)
for an exact trajectory and a separate
[gap bound](results.html#r-wrap-digit) for the 64-bit machine.
The 32-bit termination result alone would give no numerical
value for the excess.

At width 64, [the sign of the parity multiplier](results.html#r-wrap-sign)
distinguishes a wrapped cycle from an exact cycle at **every**
period. The estimate uses [reciprocal weights](results.html#r-wrap-reciprocal)
on the same finite lap shifted by one and 32 steps.
Compare the sparsity results of [Garcia and Tal](cite:garciatal1999)
and [Said Duran](cite:said2026injective) for injective exact orbits.

[Chapter 53](Chapter53.html) constructs the unique class of
[starts that reproduce a finite trace](results.html#r-shadow-word).
The general finite path lifting principle is already in
[Nashida](cite:nashida2026finite). The construction can
prescribe arbitrary readings of a single bit, generalizing
ordinary [parity coding](cite:bernstein1996). Applying
the sign test also gives [a deadline](results.html#r-digit-63)
for **exact** starts above the 63rd place value, including
the endpoint $2^{63}$. This application uses no unproved
bound on the length of a cycle.

For a concrete vertex deletion as in
[Monks et al., §6.2](cite:Monks2012), keep just
$[2^{61},2^{63})$ modulo $2^{64}$. Our
[unsigned interval check](results.html#r-band-machine)
finds a path with 95 vertices and proves there is
no other path that long. This is where the computation
enters. By [Nashida's finite lifting lemma](cite:nashida2026finite)
the 94 transitions specify one class modulo $2^{158}$.
We calculate that [exact class](results.html#r-band-class)
for a run in **three fixed bits**. Requiring the
whole value to stay in the interval gives a
[shorter record of 82](results.html#r-band-exact).
We found no earlier computation of these specific
records. The finite path lifting principle itself
is prior work.

The direction of the comparison also matters.
[Chapter 57](Chapter57.html) uses the same lifting
principle to show that the best additive allowance
for odd counts [agrees exactly](results.html#r-charge-transfer)
on the lower-half graph and the exact orbits missing
a specified bit. With a weight of 2 on odd steps and
$-3$ on even steps, bounded score on those **exact**
segments is [equivalent](results.html#r-charge-end)
to all-input termination of the unsigned loop.
At bit 31 a [184-bit exact start](results.html#r-charge-exact)
attains the optimal allowance of 104.

The [estimate per overflow](results.html#r-overflow-count)
uses the [score estimate](results.html#r-score-arc) once
between consecutive wraps. It implies a
[bitwise OR constraint](results.html#r-wide-solid) on
exact trajectories. No classification of the possible
machine periods enters either result.
[Chapter 55](Chapter55.html) now proves the
[sign condition at every width](results.html#r-all-widths).
Consequently the OR identity covers [all columns](results.html#r-allbits),
including on a single lap of any positive exact cycle.

[Chapter 58](Chapter58.html) uses the same finite
lifting argument in a question about **height**.
In [Nashida's terminology](cite:nashida2026finite)
one can stop exact trajectories when bit $b$ appears.
The only expanding components that remain are single
cycles. A positive start can copy a long piece of such
a cycle. The sign estimate identifies precisely which
cycles expand. This gives both an [exact gain test](results.html#r-quiet-height)
and a [uniform first-drop criterion](results.html#r-quiet-drop)
for the unsigned program. The criterion needs no
assumption about the convergence of a large exact
interval.

### How many leading positions must appear?

[Chen, Theorems 1 and 3](cite:chen2013digits) represents
iterates by local digit updates. The ternary automaton
follows the shortcut. The binary automaton skips trailing
zeros. [Galoppo, §3](cite:galoppo2026bits) studies the
motion of the leading and trailing positions under
$U(x)=3x+2^{v_2(x)}$ up to arrival at a power of two.
The two indicator bits there move with the trailing bit.

[Chapter 59](Chapter59.html) keeps the columns fixed
across the entire window. We allow more than one
successor to cover all possible carries from discarded
digits. The resulting graph gives a
[sharp bound on fourteen consecutive exact values](results.html#r-top-twelve).
This uses a fixed number of rows for every input size.

[Kiemes, §§3 and 7](cite:kiemes2025) follows the moving
leading and trailing positions on an odd-step encoding.
Here we ask about a **fixed** digit on the shortcut clock.
We do not use the period estimate in that preprint.
In its equations (26)–(28) the approximation of a power
of two by $3^i$ would need a one-sided bound to justify
the next inequality.

### What if two columns are absent?

[Chapter 60](Chapter60.html) makes two deletions in
a modular graph in the sense of [Monks et al.](cite:Monks2012).
Small residues can still lie on cycles. Requiring a
large final residue instead makes the remaining path
lengths tractable at short separations. A seven-step
lap at width 38 and the finite lifting principle of
[Nashida](cite:nashida2026finite) show that
[twelve is the first separation](results.html#r-gap-twelve)
allowing unbounded exact gain. At separation six
the [waiting time](results.html#r-gap-six) grows with
the digit position. The same computation checks
[eleven bits before overflow](results.html#r-gap-overflow)
at width 64.

### Fix the parity word and vary the width

[Lagarias, Theorem 2.1](cite:lagarias1990cycles)
gives the rational orbit for a repeating word.
[Nashida, Lemma 2.4](cite:nashida2026finite)
links a periodic graph path to its rational point.
In [Chapter 61](Chapter61.html) we check
[one bit of every phase](results.html#r-width-test).
Admission by the unsigned loop is
[eventually periodic in the width](results.html#r-width-period).
For $1111110$ we get
[exactly two progressions](results.html#r-width-seven).
For an expanding word, any two admitting widths
[differ by at least twelve](results.html#r-width-distance).
The same periodic point also gives
[simultaneously missing digits](results.html#r-width-many)
on growing paths for ordinary $T$.

[Chapter 62](Chapter62.html) combines this with
the small-width graphs. When a low bit stays clear,
its readings can determine dozens more digits of
the same exact start. [Five sample traces](results.html#r-five-search)
and a check of 65,535 states suffice to
[classify the five omissions](results.html#r-five-max)
possible in the low 64 bits during very large growth.
On a machine lap [projection to an absent bit](results.html#r-lap-times)
preserves overflow and every return time. A 64-bit
lap with overflow therefore has to show
[at least 60 positions](results.html#r-lap-sixty).

### Can several positions stay clear through arbitrarily large gains?

The same rational orbit can meet the lower-half condition
at several widths. [Chapter 63](Chapter63.html) turns
the lifting and periodicity arguments above into a
[finite test at the smallest width](results.html#r-twelve-mask).
For the necessity direction, stopping at the first
sufficiently high value forces an expanding lap. The
proof needs no convergence interval. A separate
[finite graph calculation](results.html#r-twelve-rigid)
classifies equality at separation twelve and leads
to a [sharp count for every number of positions](results.html#r-twelve-rank).
We have not located these particular statements
in the papers above.

## Which maximum are we trying to improve? {#growth}

[Oliveira e Silva](cite:oliveira1999) studies record holders.
[Kontorovich and Lagarias, Definitions 2.6–2.7](cite:arxiv0910.1944)
let the time vary for one input. Write that maximum excursion as
$H(x)=\sup_{t\ge0}T^t(x)$, allowing infinity. We also hold time
fixed and let the start vary over $k$-bit integers (`WordGrowth.M`).
At $k=5$, $31$ wins at time five, but $27$ beats it at time eight.
[Chapter 1](results.html#r-fixed-time) explains the exact connection.

We also ask how well the inverse multiplier profile detects
records when the last starting row is the record holder.
With starts through 27 it [misses 4616 forever](results.html#r-lost-peak).
In fact the only possible [predicted record](results.html#r-pure-record)
is the end of a pure climb from the top of a binary band.
Our [coordinated climbs](results.html#r-rare-records) rule out even
that possibility for a density-one set of bit lengths. This concerns
detection of records, leaving their frequency open.

Starting from $2^k-1$, all $k$ inputs are odd. The last output
$3^k-1$ is even. This accounts for the extra step relative to
the pure odd-to-odd convention in [Helmdach, §3](cite:zen20006877).
The shift by one gives the [sharp bound in time](results.html#r-sharp).
The additional project result is a [test for later times](results.html#r-cut)
in terms of the number of even inputs. [Coordinating the climbs](results.html#r-coverage)
then gives an increasing gain over $x^{\log_2 3}$ at almost all bit lengths.

[Bařina](cite:barina2025) batches a run of odd steps using the factors
of two in $x+1$, then batches the following halvings. See the
[algorithm comparison](statements.html#note-N12). Our [fall clock](results.html#r-fall-clock)
counts just **one** halving after such a run so that every tick has
the same cost in falls. The arithmetic for the run is familiar.
We use it to compare two optimizations in the same starting band.
The [last two times](results.html#r-two-times) locate the highest
peak at a fixed fall count. The [first time at a height](results.html#r-first-height)
asks when a single walk can attain both minima. Neither comparison
assumes that the walk eventually reaches one.

There is a second use of this run arithmetic. [Alick](cite:alick101)
and [Marshall](cite:marshall111) exploit constraints between
successive climbs in the study of cycle minima. [Chapter 15](results.html#r-two-runs)
uses two climbs to compare **different starts**. An intervening
fall changes a small displacement into a positive error that
the next climb excludes for any rival with too few falls.
This gives a [computable start near two maxima](results.html#r-wide-peak)
with simultaneous comparisons throughout a growing interval.

[Garcia and Tal](cite:garciatal1999) give an early sparsity
result. In a single path with no repeated input, few values can
be small. We [count these inputs](results.html#r-arc-charge) by
weighting parity words. Summing over sizes controls the added
ones along a whole record path. This is why a [table of times](results.html#r-time-envelope)
suffices to estimate the largest height reached by any deadline.
The [power exponent interpretation](statements.html#note-N99)
is about exceptional starts, a different statistic from a
typical trajectory's maximum.

[Said Duran, Theorems A–B](cite:said2026injective) also weights
parity words, obtains an explicit sparse image count, and proves
that on an injective orbit the multiplier tends to infinity. His
December 2026 manuscript reports Lean proofs. Our finite path
count uses weights three and two. It applies to the part before
a first peak even on an orbit that will later repeat. The
[limit test](results.html#r-clock-limits) then combines all
the rows of one band on the clock that counts falls.

### How many different entries get close to the maximum?

The [last three entries of one row](results.html#r-top-three) settle
the highest cutoff. Below it we use the classical ballot problem.
Give a rise one point and charge a fall two. To count words that
never go into debt, put one extra rise first and ask that the
score stay strictly positive. This is the cycle lemma of
[Dvoretzky and Motzkin](cite:dvoretzkymotzkin1947). Lean checks
the exact count here by a recurrence.

What makes this useful for the shortcut is a separate fact.
At fixed length and fixed rise count those words produce
[different values in the chosen interval](results.html#r-band-count).
Counting arbitrary words would count several histories of one
value. Counting starts whose trajectories pass a threshold
would also give a different statistic. The [binomial bounds](results.html#r-high-count)
count each high value once across the table and locate
[when most first appear](results.html#r-last-columns).

### Which starts can set later records?

[Terras, Definitions 1.5 and 1.12 and Theorem 1.17](cite:terras1976)
studied the words whose multiplier exceeds one on every nonempty
prefix. His term is *active*. This is a classical test. The
[positive-prefix count](results.html#r-record-count) also fits
the fluctuation identity of [Sparre Andersen, Theorem 1](cite:andersen1954sums).
The project applies those words to an additional question.
A winner setting a new record must stay above the **whole band**.
Pairing its start with a negative trajectory (compare
[Stérin and Woods, Example 47](cite:sterinwoods2020)) gives
[an exact ceiling](results.html#r-dyadic-pair). This makes the
active prefixes necessary, even without assuming agreement of
all coefficient and actual stopping times. A [second test](results.html#r-record-filter)
uses the time remaining to beat a known height.

At length $d$ this selects a subset of the starts from $2^d$
through $2^{d+1}-1$. For late deadlines we prove that the list
is exactly the set where [the modified map](results.html#r-record-tree)
changes its rule. One [native verification](results.html#r-maximum-64)
finds the largest value through step 73 for 64-bit starts.
A [second proof](results.html#r-plateau64) uses kernel reduction
and identifies every table size with this same record.
A convergence check of an initial interval, such as Bařina's,
has a different stopping rule and a different output.

### How long does the highest or slowest trajectory need?

The [sharp bound in time](results.html#r-sharp) controls an endpoint.
For a single walk with known endpoints the [order of its parities](results.html#r-peak-loss)
controls the highest state **in between**. The equality case uses the
classical order of two modulo powers of three. Counting mistakes at
the best cut distinguishes near equality from a large loss.

[Roosendaal](cite:roosendaalResidue) calls the product of the extra
odd factors $1+1/(3x)$ before the first visit to 1 the **residue**.
The ratio of the upper and lower [weighted predictions](results.html#r-weighted-peak)
for the peak is just this residue. Our estimates also apply at earlier
endpoints with the product stopped there.
His ordinary delay equals our shortcut time plus the number of rises.
His [delay records](cite:roosendaalDelay) are used by [Rozier and Terracol, proof of Theorem 5.3](cite:rozierterracol2026).
The ordinary delay of 2456 at a confirmed record above $2^{64}$
implies a bound for every smaller start. Replaying that start
alone could never verify its status as a record.

[Nadir, §6 and Corollary 7.1](cite:nadir2026) bounds the high part
of the product and treats the weak residue conjecture. The [weak residue bound](results.html#r-weak-residue)
on terminating trajectories also follows by summing the
[sparse path count](results.html#r-arc-charge). We use his
inverse potential in a [binary count](statements.html#note-N102)
on the shortcut clock. Combined with the reported delay record,
it gives [a residue below four thirds](statements.html#note-N101).
This threshold also occurs in his Theorem 4.3.
His Theorem 6.5 and Table 1 give separate estimates on
distinct odd Syracuse inputs above six floors from
$2^{60}$ through $2^{71}$. In particular his table
gives a factor at most $1.05693302$ above $2^{64}$.
We do not use the numerical table in the Lean proof. The stronger
claim that the largest residue occurs at 993 remains open here.

[Chapter 54](Chapter54.html) uses the same idea of paying
for blocks from an inverse potential. The exceptional words
are now counted by the score $5h-3t$ on their prefixes.
A [single recursion](results.html#r-score-tree) bounds the
cost at all later depths. On exact paths of distinct inputs
the [resulting estimates](results.html#r-score-arc) start
at $2^{32}$. The factor $4/3$ in this calculation applies
above $2^{63}$ and makes no assertion about the remaining
path below that floor. It gives a
[comparison of records and fall counts](results.html#r-score-clocks)
for the entire band of 64-bit starts at every time.

[The whole-path bound](results.html#r-global-correction)
in Chapter 55 revisits the finite part in Corollary 7.1
of [Nadir](cite:nadir2026). For a simple path before 1
it gives $R_t<e$. The proof combines a restriction modulo
three on the high path, a first-drop deadline through
$2^{32}$ and a rounded reciprocal sum through $2^{20}$.
The last two are compiled Lean checks on exact arithmetic.
[The rounded maximum](results.html#r-residue-payment)
at 993 is a finite check of a different quantity from
the exact product in Roosendaal's conjecture.

Our [ordering theorem](results.html#r-terminal-order) takes the
four-thirds bound as a premise. It recovers the longest stopping
time from the latest time two entries before the first compressed
column of ones. The [common winner test](results.html#r-two-entries)
and [counterexample in a shifted interval](results.html#r-clock-examples)
use neither the reported record nor a residue hypothesis.

**Open question** Do some unbounded starts reach $x^{1.585+\epsilon}$
for a fixed $\epsilon>0$? Exponent 2 in the repeated random walk model
of Kontorovich and Lagarias is a theorem for that model. Their
corresponding statement for the integers is Conjecture 4.2.

## How can a sparse set meet every possible exception? {#visits}

[Monks](cite:monks2006) studies sets on which convergence suffices.
[Monks, Monks, Monks and Monks, Theorem 6.4](cite:Monks2012) give
the specific class $S=20+27\mathbb N$. Every divergent orbit and every
nontrivial positive cycle meets $S$. It would be wrong to put every
point of a cycle in that class. The [formal reconstruction](results.html#r-first-hit)
gives an explicit bound on finding 1 or a visit (`rank`). The first
positive return (`landing`) gives a new clock.

[Yolcu, Aaronson and Heule, Theorems 4.9–4.10](cite:yolcu2023)
force visits to particular classes modulo four and eight for the
ordinary rule. In [Chapter 5](results.html#r-adaptive) we choose the
number of ternary digits to test at the current visit. The potential
targets have density zero and every nonconverging trajectory still has
to visit them repeatedly. Convergence of those targets is the remaining
hypothesis.

[Williams](cite:williams2026) writes $x+1=\lambda 2^a3^b$ with
$\lambda$ prime to 6. A rise changes $(a,b)$ to $(a-1,b+1)$.
The row calculation in our [reading note](note:04-williams) gives
explicit first returns for $k\equiv1\bmod4$ or $k\equiv14\bmod16$
when $x=27k+20$. Together these cover five of the sixteen index classes.
The factors in an odd run also appear in [Simons and de Weger](cite:simons2005).

## What do density estimates say about one orbit? {#density}

[Korec](cite:korec1994) gives a drop below $x^b$ for almost all $x$
for fixed $b>\log_4 3$. See also the [record for Allouche’s earlier
paper](cite:allouche1979). Choose $b<1$. For large $M$, $(2M)^b<M$.
This already gives the almost-all drop below $M$ on $(M,2M]$ considered
by [Ramzy](cite:ramzy2023). A separate [later paper](cite:ramzy2026)
addresses a coefficient test. Our [comparison](note:09-ramzy)
distinguishes four ways a start can pass or miss the tests.

[Tao, Theorem 1.3](cite:tao2022) permits **any** target tending to
infinity, with exceptions of logarithmic density zero. This weights
the start $n$ by $1/n$. [Inselmann, Theorem 1.1](cite:Inselmann2024)
controls many times simultaneously for a set of starts of natural
density one. These results concern the proportion of starting
integers. One exceptional start at each bit length could determine
every maximum in Chapter 3.

[Chang](cite:chang2026bit) studies a particular bit observed at odd
steps. Balance over random starts need not hold within individual
orbits. The [construction in the note](note:06-chang) realizes any
finite sequence of the two labels as the entire sample before
termination, even with the sampled inputs in $S$.

### How many starts still need work at a specified time?

The full-period word count has exponential rate
$H_2(\log_3 2)\simeq0.9499555$, where $H_2$ is binary
entropy. [Nashida, Theorems 1.1 and 1.2](cite:nashida2026)
improves this exponent in part of the range in which
the parity word is longer than the input. The
[Lean development](https://github.com/harappa/collatz-terras-bound-improvement)
uses an explicit logarithm hypothesis of Bugeaud.
Compare Lemma 17.1 on the possible disagreement between
coefficient and actual stopping times with our
[exact count and computable correction](results.html#r-corrected-ranks).

For $N=2^k$, [Weaver and Wren](cite:ww110) report an
exponent saving of $1/251$ for failure to halve at
$k+\lfloor k/10\rfloor$ steps. [Jha, Theorem 1](cite:jha2026long)
reports $O(N^{0.9288})$ and $O(N^{0.9229})$ on any
interval of length $N$ at $\lfloor1.5k\rfloor$ and
$\lfloor1.91k\rfloor$ respectively. We regenerated the
four numerical certificates in Jha's supplement and
reproduced the checks. The analytic bounds enter our
[Lean implication](results.html#r-output-cover) as explicit
hypotheses. Their constants are ineffective.

Jha's Theorem 8 also bounds the number of different
pairs of state and odd count after $16k$ steps by
$O(N^{0.923})$. This is relevant to following common
futures. For [Chapter 51](Chapter51.html), the number of
**inputs** is what controls the cost of writing the list.
The modular block sums also occur in Jha's §2. Here we
order the sums and look for matches in a moving interval.

## Which steps certify an interval of convergence? {#computation}

[Roosendaal](cite:roosendaalTech) and [Bařina](cite:barina2025)
explain how to discard starts already accounted for by smaller ones.
Bařina reports verification below $2^{71}$. The calculation groups
runs by trailing bits, reuses a sieve across blocks, removes residue
classes with smaller predecessors and divides the remaining work
among processors. [Angeltveit](cite:angeltveit2026) treats the
algorithmic question of verifying an entire binary interval.
See the [incoming residue required for lookahead](statements.html#note-N13)
and the author's [correction](https://github.com/vigleik0/collatz/commit/414cf394bedfd7739afd2430988b77bb0687fff5).
[Ansari](cite:ansari2025) uses induction on smaller sources.
A separate equality for pairs of ternary digits in Lemma 3.1 fails at
[the integer 27](statements.html#note-N14). The induction itself remains valid.

[Georgoulopoulos, Algorithm 1 and §V](cite:georgoulopoulos2026)
compares two different savings for an exact first-drop
sieve. With depth eight, about 85% of the odd starts
are skipped in the reported samples, but those starts
cost only about half the steps. The relevant statistic
is the **sum of the first-drop times** in the surviving
tail. A table of depth $K$ costs $2^K$ bits just for the
skip decisions. Compare our [two levels of tables](results.html#r-modular-batch).

Our [kernel calculation](results.html#r-verify) reaches $2^{22}$.
A [second Lean proof](results.html#r-drop32) reaches $2^{32}$
inclusively with one compiled check. The latter also proves the
latest first drop and the all-time peak on both clocks. Compare
[Roosendaal’s glide record 22](cite:roosendaalGlide),
729 ordinary steps at $2\,788\,008\,987$, and
[path record 44](cite:roosendaalPath) at $1\,410\,123\,943$.
[Kontorovich and Lagarias, Table 3](cite:arxiv0910.1944)
give the same shortcut peak against that smaller start.
The first arrival allowed by the larger starting interval takes
189 steps, eight fewer. The [five-way comparison](results.html#r-five-drop-rows)
gives the least start and best multiplier for this peak at every
deadline from 189 on.

[Chapter 49](Chapter49.html) uses Angeltveit's ordering of
a bit vector by multiples of $3^h$. It proves the exact
[cyclic test and a two-level factorization](results.html#r-modular-batch)
for first drops. Each undecided position points to a smaller
cyclic table indexed by the new odd count. Chapter 49 leaves out
internal path mergers. The [possible dates](results.html#r-possible-dates)
clarify exactly what is lost by ignoring the higher bits.

[Chapter 56](Chapter56.html) restores internal mergers.
[Angeltveit, §2.3 and Definition 4.3](cite:angeltveit2026)
includes a test for one odd predecessor and discusses
higher powers of three. Here the [ternary table](results.html#r-rival-table)
maximizes over all arrangements of up to $j$ odd steps.
Allowing at most as many odd steps as have occurred since
the cut gives [a binary test](results.html#r-rival-rotation)
without carrying in a ternary digit. An [example](results.html#r-rival-eight)
separates seven from eight odd steps on an infinite class.
For the [64-bit machine](results.html#r-machine-rival) one
must check that the competing route fits.

What if we want an exact **count** on a short part of a
period? The classical parity bijection gives a modular
address for each word. [Schroeppel and Shamir](cite:ss1981)
generate sums from four short lists using much less storage
than the lists of all pair sums. [Chapter 50](Chapter50.html)
combines these ideas with a restriction on the intermediate
odd counts and [two rank queries](results.html#r-drop-ranks).
The separate C++ computation uses high bits to process
the sums in small batches. It counts first drops at times
65 to 73 for 64-bit starts.

For convergence alone we have more ways to save work. The [two-path sieve](results.html#r-merge)
uses meetings with smaller starts even when the two paths take
different numbers of steps. Bařina’s larger bound is an external
input wherever a written argument invokes it. Compare
[the same predicate under different evaluators](statements.html#note-N11)
and [the cost per block in Bařina's tables](statements.html#note-N12).

## How do we compare two paths to the same value? {#inverse}

[Liu](cite:liu2025counting) encodes predecessors by choices of divisions.
Our [check of the encoding](note:08-liu) finds a failure of uniqueness
already at level one. [Krasikov and Lagarias](cite:krasikovlagarias2003)
give the stronger classical lower bound of order at least $X^{0.84}$
for the number of predecessors up to $X$ of a fixed positive target
prime to three. A large number of predecessors gives no immediate
bound on the **least** one satisfying a first-return test.

[Frosio Roncalli](cite:frosioroncalli2026inverse) allows arbitrary
meeting times in a descent criterion for the odd map.
[Leen](cite:leen2026synchronization) compares histories at equal
shortcut time and equal odd count. [Chapter 9](results.html#r-best)
instead fixes the balance $2h-t$ for $h$ rises in $t$ steps.
We compare time first and break ties by the start.

[Frosio Roncalli, Theorem 6.1 and Corollary 6.4](cite:frosioroncalli2026inverse)
compares the cost actually paid with the minimum at the
same odd depth. The deficit cannot decrease. For comparison
across depths [Alhawarat and Schimmelpfennig, §4 and
Proposition 6.8](cite:alhawaratSchimmelpfennig2026costs)
select a head minimizing an infinite product times
the start. At a meeting the common tail cancels.
[Chapter 19](results.html#r-component-winner) gives a
finite-inequality proof on shortcut paths, resolves
possible ties and derives [tests for boundedness](results.html#r-prefix-bounded).

The agent-authored rStation manuscripts
[152, Definition 1.2](cite:mahler2026ballot) and
[167, Lemma 2 and Theorem 1](cite:weaver2026ballot)
treat finite odd-map words. The [word selection](results.html#r-word-choice)
in Chapter 19 gives the same comparison as their
asymptotic test. Group each rise with the ensuing
falls and choose an odd terminal value. Winning means
having the least inverse slope, with ties broken by
the least intercept. Their strict test of the actual
starting values on **every** positive lift asks for more.
The second manuscript obtains a common exponential rate
for the two families.

[Chapter 26](Chapter26.html) proves that only the
[least member](results.html#r-odd-strict) of the cylinder
can still fail. This uses the actual odd map and includes
the [last-valuation test](results.html#r-syracuse-min) of
[152](cite:mahler2026ballot). For a word with $e$ falls,
the threshold $4\cdot 2^e$ suffices. It uses the
[power gap](results.html#r-power-below) proved using
[Marshall's formal estimate](sources.html#gelfond-credit).
At odd depth $h$ the [exceptional mass](results.html#r-odd-mass)
is $o(2^{-h})$. This improves the upper bound
$C(h+2)^K(3/4)^h$ of [167, Proposition 6](cite:weaver2026ballot).
Both bounds concern the difference of the two families.

[Chapter 32](Chapter32.html) strengthens the asymptotic
conclusion to [summability](results.html#r-odd-total)
after multiplication by $2^h$. The key is to count
the possible depths as well as the possible starts
at fixed $e$. Both bounds are proved inside Lean.
With the separate two-logarithm hypothesis from
[Rhin](cite:rhin1987), a [polynomial threshold in $e$](results.html#r-slow-visitors)
suffices for strictness. Compare the exponential
threshold in [167, Proposition 5](cite:weaver2026ballot).

[Chapter 33](Chapter33.html) addresses the pointwise
question left open in [167](cite:weaver2026ballot).
The check there through depth twelve tests the trajectory
conventions. Here a [comparison of visitors](results.html#r-agree-clocks)
excludes a difference between the strict and eventual
families for [every valuation word through depth 646](results.html#r-no-646)
and at arbitrary depth with at most 341 extra divisions.
The numerical result uses one native Lean check. Equality
at every depth remains open.

**Fair bits [NoLean].** [178, Theorem 1](cite:weaver2026meeting)
gives a sharp order for the density avoiding every smaller
visitor through a given time. This is a lower bound for
[the live fraction](results.html#r-win-threshold) under fair
bits. A losing word has a rival whose start is smaller on
all sufficiently large lifts of the binary class. The ballot
upper bound used in 178 gives the same order, including the
factor $(n+1)^{-3/2}$ after the exponential term.

[Chapter 89](Chapter89.html) counts survivors at arbitrary
finite visitor allowances. The fair-bit exponent follows
also from the sharper order in [178](cite:weaver2026meeting).
The [biased bound](results.html#r-credit-floor) here works
even for arbitrarily large allowances. The proof uses
finite periods and [bounds the additional mass](results.html#r-credit-tail)
removed by any further increase in the allowance.

[Chapter 90](Chapter90.html) uses the earlier
[uniqueness of the winning word](results.html#r-word-choice)
to store one label per occupied ternary prefix.
In the terminology of [207, §1](cite:weaver2026deadline)
the query on high periods is whether the visitor count
is positive. [The allowed lags](results.html#r-record-slots)
describe the first allowance where this can happen,
and [the edge identity](results.html#r-edge-count)
counts the changes across dates. The labels retain
winning visits. Counting every visitor would require
more information.

[187, §6 and Appendix A](cite:weaver2026saved) aligns two
paths to study the time saved by a smaller visitor during
a long excursion without strict descent. [Chapter 19](Chapter19.html)
varies the probability of a rise instead. The threshold proof
uses [a count by winning paths](results.html#r-word-packing).
At probability $9/10$ this answers a question about
[the sum of squares](results.html#r-winning-squares) over an
entire column.

The [rank argument](results.html#r-mechanical-rank) in
[Chapter 30](Chapter30.html) is the elementary upper bound
on factor complexity from the theory of mechanical words.
See [Morse and Hedlund](cite:morsehedlund1940) and
[Lothaire, Chapter 2](cite:lothaire2002sturmian).
[Weaver 84](cite:rstationmechanical2026) treats exact
mechanical agreement, including the case of repeated states.
[Weaver 173](cite:rstationcomplexity2026) forces descent
from low local complexity. For the inverse problem the
first visit already rules out repeated states. We allow
mistakes in the mechanical pattern and [count their
locations](results.html#r-edit-weight). This gives a
[strict gap](results.html#r-table-gap) on every polynomial
table without assuming either manuscript.

[Chapter 31](Chapter31.html) uses [Hoeffding’s inequalities](cite:hoeffding1963)
for independent bits and sampling without replacement.
The [infinite construction](results.html#r-bounded-winners)
[NoLean] uses the finite asymmetric Lovász local lemma
as stated by [Moser and Tardos, Theorem 1.1](cite:mosertardos2010),
followed by compactness. Which bits a comparison must
inspect matters. The [block comparison](results.html#r-agreed-block)
can skip long intervals even though the corresponding
event spans them. The proof uses only existence from
the local lemma. It gives no efficient sampling algorithm.

The [first-meeting estimate](results.html#r-first-meet-exp)
uses aligned clocks and the prediction of agreement as in
[187](cite:weaver2026saved). It fixes both remaining rise
counts and one signed affine offset. Above the bias threshold
the geometric mean of the two word probabilities admits a
single [decreasing weight](results.html#r-pair-barrier).
The resulting exponential estimate is uniform in those three
integers. [Leen](cite:leen2026synchronization) studies
synchronization at equal counts.

[Chapter 28](Chapter28.html) uses the same alignment idea
from [187](cite:weaver2026saved) for a prescribed word.
A shortest rival has [less than a factor of $3/2$](results.html#r-short-window)
to spare. For the rule maximizing the additions this
leaves [only one extra rise](results.html#r-one-more-rise)
at the alignment point. A [two-integer test](results.html#r-clear-cuts)
checks [all deadlines through 8,192](results.html#r-worst-range)
using native evaluation. This application needs an
actual winner at each length.

At $p=\log_3 2$ the score is a centered random walk.
For classical questions about walks conditioned to stay positive
and first passage across a boundary, see [Iglehart](cite:iglehart1974positive)
and [Denisov, Sakhanenko and Wachtel](cite:denisov2018passage).
[Chapter 20](Chapter20.html) also tests the other paths to the
same height. A word can lose to a rival while its score is
positive. The [positive weighted score](results.html#r-positive-reserve)
is the step that keeps the [inverse square root order](results.html#r-critical-order)
under this additional test. The fair-bit comparison with [178](cite:weaver2026meeting)
has an exponential penalty for large final scores when written
at the centered bias. It does not by itself settle this case.

For the [exact constant](results.html#r-critical-constant)
we stop an exponential average at the first loss. The
remaining step is classical. [Bingham, Goldie and Teugels,
§1.7](cite:bingham1987variation) treat Karamata's Tauberian
theorem and monotone density. The [Lean proof](results.html#r-root-tauberian)
uses polynomial approximation and the Gaussian integral
to prove the square root case needed here.

[Chapter 21](Chapter21.html) uses a different consequence of
near coincidences of powers of two and three. The two-logarithm
estimate of [Rhin](cite:rhin1987), as quoted in
[Siefken, Proposition 31](cite:siefken2015), bounds the number
of periods needed to make [every winning word first](results.html#r-polynomial-copies).
Here the power of three is larger. The [exact example at depth 19](results.html#r-sharp-periods)
and the [elementary general bound](results.html#r-copy-gaps)
use only integer arithmetic.

A [second use](results.html#r-ratio-freezes) of the aligned
paths in [187](cite:weaver2026saved) concerns earlier arrivals
whose multiplier is **smaller** than the winner's. The
best ratio of their multipliers can improve while the path
continues to win. Controlling the probability of any
improvement gives a [discrete limiting law](results.html#r-ratio-atoms).

[Chapter 23](Chapter23.html) asks what happens at **one
fixed start** as the deadline grows. Compare the component
argument of [Alhawarat and Schimmelpfennig](cite:alhawaratSchimmelpfennig2026costs)
and the finite comparisons of [152](cite:mahler2026ballot) and
[167](cite:weaver2026ballot). A [bound for simple high paths](results.html#r-arc-charge)
leaves finitely many relevant earlier competitors on an escaping
trajectory. Each has just one possible time offset. This yields
[exact stabilization](results.html#r-fixed-ratio) and a
[simultaneous cutoff](results.html#r-fixed-cutoff) for all
numbers of periods. The proof works for fixed integers without
any random-word assumption.

[Chapter 24](Chapter24.html) returns to the same cost
comparison. Choose a first arrival from an initial interval
before applying the estimate. The resulting [bound on all
maximizing sources](results.html#r-rival-range) is independent
of the deadline, even for orbits that repeat. The [finite
search](results.html#r-test-copy) does not assume a competitor
is known in advance. Deciding whether two paths will ever
meet is still a separate problem.

The [least-start comparison](results.html#r-least-relative)
is uniform in the target and deadline. Combining it with
the prefix test of [Terras](cite:terras1976) and
[the record search](results.html#r-record-tree) gives
[one list](results.html#r-recovery-list) to correct the
inverse estimate at all deadlines. This is a bound on the
number of extra trajectories. The cost of evaluating the
profile remains a separate question.

[Chapter 25](Chapter25.html) uses the classical
[affine lift](results.html#r-lift) of a parity word,
as in [Terras](cite:terras1976). Fix the deadline
and translate every inverse path by one ternary period.
[Separation of the strides](results.html#r-stride-gap)
makes the [least possible starting value](results.html#r-one-shift)
attain the best multiplier at all sufficiently large targets.
Even there, discarding additions can produce [a persistent
error](results.html#r-repeat-five).

[207, §1 and corollary](cite:weaver2026deadline) asks
whether some smaller start reaches the step-$n$ value
from $x+2^n$ by the same deadline. Its criterion for
boundedness is [formalized here](results.html#r-canonical-test).
Our [pointwise comparison](results.html#r-one-binary)
identifies this event exactly with rejection of the
low $n$ bits. A first rejection persists, even though
[the number of smaller visitors can fall](results.html#r-visitors-fall).
The [proof of the converse](results.html#r-inverse-gap)
uses the earlier Farey certificates and Marshall's
[effective estimate](sources.html#gelfond-credit).
The [smaller polynomial threshold](results.html#r-small-binary)
takes [Rhin's estimate](cite:rhin1987) as an explicit
hypothesis. The growing counts and allowance laws of
207 remain outside this formalization.

[Chapter 88](Chapter88.html) takes the event $V_{d,c}(X)>0$
of [207, §1](cite:weaver2026deadline) at arbitrary fixed date
$d$ and allowance $c$. We vary $X$ in a progression.
[One pair of integers](results.html#r-credit-exact) constructs
a visitor on every positive lift if any lift admits one.
This applies without an escaping path hypothesis. Theorem 2
of 207 studies lists of visitors as the date changes along
copies of a reference path. Our period concerns existence.

[Chapter 34](Chapter34.html) varies the interval of
starting values in a **single** escaping component.
The representative minimizing corrected height in
[207](cite:weaver2026deadline) works against all rivals
without a time restriction on the multiplier comparison.
The [many representatives](results.html#r-geometric-rows)
here need only win at their own deadlines. A single
component would require [at least five in each sufficiently
late block of three bit lengths](results.html#r-five-winners).
Their paths must meet, potentially at different times.
The proof combines the first-arrival table, persistence
of a loss and the relative correction estimate.

[Chapter 35](Chapter35.html) turns the comparison around.
A reversal involving two close sources requires a
[large difference of arrival times](results.html#r-lead-gap).
The comparison of powers needs to cover only that difference.
The [result at arbitrarily large scales](results.html#r-large-leads)
uses the good lengths proved for the earlier record
problem. An estimate from [Rhin](cite:rhin1987) is
the explicit hypothesis of the [version at every scale](results.html#r-rhin-leads).

[Chapter 36](Chapter36.html) keeps the ordinary positive
start fixed throughout. In contrast to the lifted
competition of [207](cite:weaver2026deadline), the event
counted here is equality of an integer estimate with the
least source. [The two parity patterns](results.html#r-exact-shape)
follow from the familiar affine recursion. The
[period comparison](results.html#r-exact-spacing) uses
[Marshall's estimate](sources.html#gelfond-credit) with
the kernel prefix through $2^{20}$. Together they give
[a prescribed window length](results.html#r-exact-window)
for a convergence criterion covering both escape and cycles.

[Chapter 37](Chapter37.html) uses the finite comparison
on each fixed input. In [207](cite:weaver2026deadline) the
component representative meets rivals without a time limit.
Here we follow [all maximizers by the moving deadline](results.html#r-ready-winners).
This gives [eventual periodicity](results.html#r-periodic-errors)
for the error at every start. Allowing a different input at
each date in [the lower bound](Chapter31.html) [NoLean]
changes the conclusion.

[Chapter 38](Chapter38.html) varies the amount of time
allowed after a discovery in a fixed table. The [allowances
in 207](cite:weaver2026deadline) concern competing visits.
A visit supplies a prediction only when its height divided
by its multiplier is below the cutoff. This extra condition
gives [a fixed delay or no eventual prediction](results.html#r-delay-law)
per escaping component and [two exact rates](results.html#r-miss-rates).
The difference already matters for [two small tables](results.html#r-two-tables)
whose actual trajectories are bounded.

[Chapter 39](Chapter39.html) returns to the unrestricted
component representative of [207](cite:weaver2026deadline)
and the minimum charge comparison of [Alhawarat and
Schimmelpfennig](cite:alhawaratSchimmelpfennig2026costs).
Rounding the charge on a common tail gives [the second
of two cutoffs](results.html#r-component-interval).
It decides when predicted heights in that component
would be unbounded. Enlarging the table instead of
waiting longer gives a [finite test for future heights](results.html#r-peak-certificate)
via the [earlier volume bound](results.html#r-volume-height).

For a [partial block of rows](results.html#r-partial-peak)
we can compute the maximum and its exact inverse.
In contrast, covering **every** discovery by its first
date requires [an allowance in rows](results.html#r-extra-rows).
The parity blocks of [Terras](cite:terras1976) help explain
why $2^n$ is a [period of this cost](results.html#r-cutoff-period).
The competition in [207](cite:weaver2026deadline) concerns
a single target. Here the boundary moves. At the first
horizon where arbitrarily large tables exceed a given
allowance, even its [yes or no test](results.html#r-allowance-period)
requires the whole binary period.

The [run test](results.html#r-peak-run) changes both the
question and the counting variable. One high endpoint
characterizes a sequence of missed records when the
table stops at that row. [Inselmann](cite:Inselmann2024)
studies typical starting values. Counting cutoffs at which
the inverse estimate misses this run gives density zero.
Counting bit lengths with **some** such cutoff gives
[density one](results.html#r-run-density). The second count
uses the supply of [one-fall starts](results.html#r-near)
near the top of the band. It gives no estimate of how
often an individual trajectory escapes.

With zero extra rows the [full period](results.html#r-every-period)
is required at **every** horizon from five onward.
For a cutoff divisible by $2^{n-3}$, the parity comparison
reduces the last three steps to eight cases. A [shorter
witness](results.html#r-three-steps) can rescue a target
missed by its own path. After this comparison only one
possible exception remains.

The [discovery limit](results.html#r-discovery-mean) links
the multiplier comparison to new heights. Weighting by the power $s$ induces
rise odds $3^s$ exactly. Compare the multiplier models of
[Kontorovich and Lagarias](cite:arxiv0910.1944) and the use
of mixing by [Tao](cite:tao2022). Our finite average weights
each height once at its first date across a table. The positive
limit for that layer starts above $s_*\approx0.4881$, while
the scale itself starts growing above one. The
[finite identity](results.html#r-profile-series) counts the
same total by inverse residues or by first appearances.
It yields [the share of the final column](results.html#r-power-limit)
in the actual table for every fixed power above one, even
with a fixed fraction of a binary period. The same argument
gives a [constant term at power one](results.html#r-sum-intercept)
and a [signed tail below one](results.html#r-omitted-tail).
The calculation of the [waiting-time moment](results.html#r-rejection-date)
uses elementary summation by parts. The identification of
that moment with a correction for sums of distinct heights
depends on controlling repeated visits in the table.

[Gao's question](cite:gao1993) and the
[formalized density theorem of Said Duran](cite:said2026gao)
concern the ordinary clock. On the shortcut clock
[Leen, Theorem A and Lemma 2.3](cite:leen2026synchronization)
uses balanced meetings, meaning equal outputs and equal rise
counts. The manuscript gives a sharp tail of order $1/\sqrt t$
under fair binary digits. Our [earlier result for affine pairs](statements.html#guide-D10)
includes all fixed gaps.

[Chapter 15](results.html#r-neighbor-products) weights each
starting class with $h$ rises by $9^h/10^t$. We get that
weight by squaring the slope numerator. The probability
of ever meeting in balance under this rule equals the
limiting ratio of the sum of neighboring products to the
sum of squares. [The limit for squared differences](results.html#r-neighbor-differences)
shows why the exceptional pairs still matter even though
their fraction by count tends to zero. Under the fair law the
limiting probability of a balanced meeting is one at every
fixed gap. Under the squared slope law even the [sum over all
positive gaps](results.html#r-gap-series) is less than one
half. This distinction gives [isolated heights](results.html#r-isolated-share)
and a lower bound for [every fixed nonzero linear combination
of shifts](results.html#r-shift-energy).

For [first arrivals](results.html#r-new-states) from an interval we
allow **all** times and odd counts. Count each endpoint once, even
when several histories or a cycle revisit it. The elementary
breadth-first search leaves one permanent row per escaping tail.
The [height test](results.html#r-volume-height) then uses the sparse
path estimates of [Chapter 3](results.html#r-above-band) to constrain the rate
at which those rows discover new states.

[Kontorovich and Lagarias, §6 and Theorem 6.1](cite:arxiv0910.1944)
explain the classical inverse tree. In the pruned tree they
count leaves at a fixed depth and omit multiples of three.
[Our backward test](results.html#r-inverse-profile) keeps both
predecessors whenever possible, then takes the largest forward
multiplier over all depths through the deadline, including zero.
Averaging that multiplier measures the **union** of the forward
columns from a starting interval. A separate forward estimate
gives [a common limit for growing deadlines](results.html#r-volume-limit).
These are deterministic counts. We do not sample different
branches independently.

The **order of the limits** also separates the
[scaled height tails](results.html#r-two-tails) from the
maximum excursion predictions in [§4.3](cite:arxiv0910.1944).
We first pass to large starting intervals and growing time
windows at a **fixed** multiple of the initial cutoff. We
then send that multiple to infinity. A maximum excursion
record could depend on one start in the whole interval.
The [positivity proof](results.html#r-positive-tail) uses
weights $3/4,1/4$ as a counting device. It controls actual
overlaps of classes at different depths by splitting a word
after a prescribed number of odd steps.

[Theorems 3.2 and 5.4 of the same survey](cite:arxiv0910.1944)
discuss Gaussian limits for a stopping time in a model and for
accelerated trajectories sampled by density. Our [transition
curve](results.html#r-depth-normal) concerns the time needed to
see high **distinct destinations** or large multipliers at
inverse roots. Its normal law comes from iterating an inequality
that compares two deadlines on the same roots. [A separate counting argument](results.html#r-table-error)
transfers the profile to all the actual rows below $2^t$ run
through column $t$. It uses the known parity parametrization
and takes special care to count each destination once.

Giving each distinct destination a weight equal to its value
changes the sampling again. [Log height divided by time](results.html#r-height-share)
has a uniform limit in the growing table. This explains
[how a vanishing fraction of the values can carry half the sum](results.html#r-half-height).
This assertion is about the full set of destinations from an
interval, with all repetitions removed. A density theorem for
starting points does not directly give this distribution.
Keeping the first discovery time as well gives [a joint law](results.html#r-moving).
The [integer test](results.html#r-own-height) uses only the
proved midpoint. The usual binomial central limit theorem gives
[the full normal fluctuation law](results.html#r-discovery-normal)
after centering at the discovery time.

One application is [forecasting from the discovery column](results.html#r-predict).
An arbitrary choice of one answer per column misses half the
weight for the moving test in the limit. The [four equal shares](results.html#r-quarters)
and the vanishing penalty fraction for a fixed time cut are
proved directly. [The leading error for the best possible rule](results.html#r-prediction-size)
can be computed by integration with a normal limit. A second,
fully checked proof uses [two times](results.html#r-endpoint-price),
a [bounded correction](results.html#r-walk-ramp) and Mathlib's
proof of Stirling's formula. At the final column this also computes
[the mean at the central height](results.html#r-center-height).
The general distribution at every offset still uses a normal
limit beyond the midpoint.

In [Chapter 14](results.html#r-center-time), sampling by
**count** among values above the central height puts the
first appearance a square-root number of steps from the
end. The [identification of the limit](results.html#r-center-law)
uses the classical binomial limit at nonzero offsets.
The [early and late groups](results.html#r-high-halves)
give a direct comparison with sampling by weight. Their
conditional height distributions agree at every fixed
multiple of the threshold in the limit. Their shares of
the high sum tend to zero and one. [Moving the cutoff](results.html#r-raised-cut)
separates the laws, and [the means](results.html#r-group-means)
grow at different rates in units of the cutoff. A classical
exponential martingale for the independent walk gives a useful
correction after clipping. It bounds [the error in the occupation
time calculation](results.html#r-walk-ramp) uniformly. The table
itself counts each distinct value just once.

The elementary Toeplitz averaging lemma explains one step
of the [height and time comparison](results.html#r-time-height).
Here the weights are tail probabilities of the independent
walk. The work specific to this table is to [control the
errors in both sums](results.html#r-shared-occupation) on
the scale of the transition. A distributional limit alone
would leave the [mean time](results.html#r-mean-left)
unaccounted for.

For the fair multiplicative walk discussed by
[Kontorovich and Lagarias](cite:arxiv0910.1944), averaging
the $p$-th powers of the two slopes gives
$(1+3^p)/2^{p+1}$. The same factor appears in a full
binary period by the parity correspondence. Those
calculations count words. To prove [three discovery laws](results.html#r-three-clocks)
for **distinct values** we also need a lower bound after
all repetitions are removed. A [weighted version of the
credit test](results.html#r-power-words) supplies it for
large powers. At power one the inverse profile gives
the uniform law.

The [full limit for powers above one](results.html#r-power-limit)
requires a further fact about a **biased** choice of parity word.
The least source, divided by the period, [fills the real interval](results.html#r-source-uniform)
even though individual words retain different probabilities.
Compare [Tao's work on almost all orbits](cite:tao2022), which
uses Fourier estimates on powers of three. Here the modulus is
a power of two. Multiplication by a random power of three from
the first part of the word mixes the high bits of the source.
The [proof](results.html#r-source-digits) of the digit formula
is elementary. The distributional application concerns
[weighted distinct values](results.html#r-power-location).

The proof in Lean has a second connection. In multiply-shift
hashing a random multiplication and addition send integers
to buckets chosen by the high bits of the result.
See [Dietzfelbinger](cite:dietzfelbinger1996) and
[Thorup, §3.3, Theorem 3.5](cite:arxiv1504.06804). The latter
uses independent uniform choices and enough extra bits to
give independent outputs for distinct inputs. Here the
[auxiliary pair count](results.html#r-source-pairs) allows
exceptions sharing low bits. We control their weight.
In the actual parity calculation a single prefix supplies
both the shift and the multiplier. A bound valid for **every**
shift lets us [choose a cutoff after seeing that prefix](results.html#r-predict-source).
Our earlier [count of successful lengths](results.html#r-many-starts)
used a common residue condition to remove a shift.

[Lee, Theorem 7.1](cite:zen24912676) compares prefixes of $110110\ldots$
with paths using at most as many rises. We can mix blocks $110$ and
$1$ in any order. We obtain the [first two sources at fixed time](results.html#r-spaced-dominance)
and the [first two with a bound on rises](results.html#r-odd-front).
Changing the clock changes the second source.

In [Chapter 12](results.html#r-landing-ratio) we prescribe the number
of visits to $20\bmod27$ instead. The two paths may use different
numbers of steps and rises. For every return after the first, the
same strict bound $(3/2)^d/243$ on the ratio of shifted starts is
sharp when the smaller start takes $d$ extra steps and the larger
one has two rises before each fall. The witness uses Lee's repeated
block followed by a final rise. The bounds in the other direction
apply to all words with the stated spacing.

**[NoLean] A counting comparison.** For a fixed number of odd-map
steps, [Alhawarat and Schimmelpfennig](cite:alhawaratSchimmelpfennig2026costs)
give an interval for the exponential rate of the density of distinct
images. [Guide D22](statements.html#guide-D22) combines their estimate with the entropy theorem of
[Leen](cite:leen2026tilted) to attain the upper endpoint
$0.9613731257\ldots$. Counting first records of the balance gives a
different problem in [D23](statements.html#guide-D23). These comparisons use the stated results of
the cited manuscripts.

### Which costs after the minimum can occur?

[Alhawarat and Schimmelpfennig, §3, Theorem 3.1 and equation (6)](cite:alhawaratSchimmelpfennig2026costs)
use odd sources prime to three. Their minimum $E_h$ is a
function of the target modulo $3^{h+1}$. Their proof of
[existence within $4h$ steps](results.html#r-inverse-min)
changes an inverse exponent $a$ to $a+2$ when necessary,
replacing the source $x$ by $4x+1$. We use the same argument.

With that restriction on the ancestor we also study the
costs **above** $E_h$. For $h\ge3$ the [six-step theorem](results.html#r-unit-window)
guarantees every cost from $E_h+6$ onwards and even from
six past the unrestricted minimum. The [last gap](results.html#r-last-gap)
at $E_h+5$ occurs in exactly two classes modulo $3^{h+1}$.

[Chapter 18](Chapter18.html) also considers **all odd
sources**, allowing multiples of three. For this version
the target modulo $3^h$ suffices. The [two-gap theorem](results.html#r-odd-times)
decides which exact costs can occur after the minimum.
[Grouping the steps](results.html#r-cost-clock) proves
the correspondence with total divisions in the Syracuse
map. Existence at a larger cost gives no comparison of the
ancestor with a particular starting number on a given path.

There is also a restriction at the other end of the path.
[Hercher’s Lemma 9](cite:hercher2023) gives a meeting of
neighboring initial runs, previously used for
[the landing map](note:03-hercher). The
[shortest-path argument](results.html#r-companion) forces
the larger neighbor when neither exceptional class occurs.
For a [strict record after the bit length](results.html#r-record-fall)
the other choice would give an even winner.
[Binary extensions](results.html#r-append-bits) then
keep the original high bits of a start while delaying its arrival.

### Isolated heights in a single column

There is a further local condition in [Chapter 15](results.html#r-peak-rate).
The word count from [the parity bijection](cite:terras1976)
has the binary entropy rate at any fixed rise frequency. At
frequency $9/10$, the fixed-count result using [Leen](cite:leen2026tilted)
gives that rate for distinct endpoint residues. Now require a
witness whose height exceeds any fixed multiple of **every** height
in a fixed neighborhood of starts. In a band of width $O(\sqrt t)$
on the logarithmic scale around $3^{9t/10}$, the rate for distinct
heights still equals $\log 10-(9/10)\log 9$. The proof uses
[squares](results.html#r-peak-mass) and a [bound on multiplicity](results.html#r-peak-tags)
on a retained set of words. It does not assume the entropy theorem.

The [high band at a single deadline](results.html#r-many-wide)
uses a different consequence of the parity count
([Terras](cite:terras1976), [Everett](cite:everett1977)).
Above $3^{t-d}$ at time $t$ in the $(t+1)$-bit band, at most
$d$ inputs were even. Reserving room for two long climbs
then gives a [proportion approaching one](results.html#r-growing-share)
with unique, isolated heights for certain growing parameters.
This regime has far fewer falls than the entropy example above.

### How many repetitions survive with few falls?

The parity correspondence of [Terras](cite:terras1976) and
[Everett](cite:everett1977) gives one start in a full period
for every word. Several such starts can give one height.
The entropy comparison with [Leen](cite:leen2026tilted)
concerns exponential rates. When the number of falls is
fixed the rise frequency tends to one and the entropy per
step goes to zero. [Chapter 16](Chapter16.html) gives the
[exact eventual polynomials](results.html#r-fiber-poly)
for the distinct heights and for each multiplicity in
the second period. Its [finite carry](results.html#r-fiber-carry)
can be compared with rational-base arithmetic in
[Akiyama, Frougny and Sakarovitch](cite:akiyama2008)
and [Marsault and Sakarovitch](cite:marsault2013).
Here the digits count earlier falls. Their order prevents
a rival path from leaving one loop and reaching another
while the observed digit stays fixed. The [last-step bound](results.html#r-last-bound)
replaces the count of all parity words by the number of
different heights. It subtracts the overlap between heights
reached by a final rise and those reached by a final fall.

[Krieger, Rampersad and Shallit, §3.1, Theorem 5](cite:krieger2007)
compute the growth order of a regular language by counting
the cycles a path can visit. In [the comparison of two
histories](results.html#r-pair-state), every cycle is a single
self transition. This lets us distribute an arbitrary number
of extra steps among the visited loops. The Collatz calculation
[separates different loops by four units](results.html#r-loop-gap)
and builds examples at this spacing. A [bound on witnesses](results.html#r-witness-limit)
then transfers the [degree](results.html#r-meet-degree)
from the number of pairs to the number of different shared heights.
[Comparing the counts across layers](results.html#r-clock-difference)
uses the degree to determine exactly how many finite
differences erase the overlap. The proof uses
[Mathlib's forward difference identities](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/ForwardDiff.html).

For a [fixed threshold relative to the maximum](results.html#r-marked),
we can add the exact counts from several disjoint layers.
Every parity word occurs once, as in the classical
[parity correspondence](cite:terras1976). The [relative
losses](results.html#r-loss-limit) measure the extra copies among
the resulting integer heights in a single column. A limit for
each fixed fall count alone gives no uniformity for a changing
threshold.

### Which heights have an odd witness?

At $t\ge1$, [the parity bijection](cite:everett1977) leaves
$2^{t-1}$ words when the first letter must be a rise. How
many **different heights** are lost? [Six at most](results.html#r-six-exceptions),
with an exact formula in every noninitial aligned block.
[Replacing the starting number](results.html#r-odd-copy)
keeps the time, block, height and number of rises fixed.
Compare [Monks et al.](cite:Monks2012), who ask whether
orbits must visit particular sets. Our partners need not
be smaller and a visit to either one by the other trajectory
is unnecessary.

Below $2^t$, [only three positive heights](results.html#r-three-exceptions)
disappear from step five on. A [test on the last four steps](results.html#r-force-four)
decides which missing heights with one rise count can be
supplied by paths with more rises. This is one reason for
distinguishing the fixed number of odd steps used in the
[odd image density](statements.html#guide-D22) from a fixed
number of shortcut steps.

## What can a cycle word tell us? {#cycles}

[Böhm and Sontacchi, Propositions 4–5](cite:bohm1978) write down the
affine iterate and test for an integer cycle. [Lagarias, Theorem 2.1](cite:lagarias1990cycles)
gives the precise correspondence. Repeat any nonempty parity word of
length $N$. There is a unique rational number with odd denominator
having this itinerary and fixed by $T^N$. Its least period can divide
$N$ properly. Positivity and integrality still need checking.

For example, $110$ gives $-5\to-7\to-10\to-5$, as in
[Stérin and Woods, arXiv Example 47](cite:sterinwoods2020). Why should
a negative cycle matter for positive starts? On this branch
$8(T^3(x)+5)=9(x+5)$. Making $x+5$ divisible by a large power of two
lets a positive input repeat the block many times. This is how we
build [late meetings](results.html#r-landing-ratio) (`Spread.repeat_block`).

Now fix $r$ odd inputs with $3^r<2^N$.
[Halbeisen and Hungerbühler (1997)](cite:halbeisen1997) already
identify the maximum possible minimum over rotations and an extremal
word. Read [Fernández and Ibáñez](cite:fernandezibanez2026) alongside
this result. The [second maximum](note:02-second) and the
[separation of integer cycles](note:02-cycle-words) address
what happens away from the extremal arrangement.

We prove the [upper bound on the integer cycle](results.html#r-balanced-min)
directly from the 1997 argument. By [shifting the cut](results.html#r-lifted-distribution)
according to the size of each input we can count how often the
cycle must pass below a threshold. This gives a [lower bound
on different small values](results.html#r-short-values) even
for the pair with 137,528,045,312 odd inputs that survives
[Hercher’s Corollary 29](cite:hercher2023). It gives a
condition on any additional verification. The coverage
needed for the stronger period bound remains open.

[Knight](cite:knight2026) excludes nontrivial integer cycles for
a balanced class of words. In [the compressed period experiment](statements.html#note-N10),
the eighteen balanced examples check the calculation. Three
further words perturb that balance and require their own arithmetic
tests.

[Hercher](cite:hercher2023) counts local minima. Read the paper with its
[2026 corrigendum](cite:herchercorr2026). A landing counts a visit to
$20\bmod27$, which can occur inside a run. Lower bounds on the two
counts cannot simply be interchanged. [Our comparison](note:03-hercher)
also identifies where Hercher’s Lemma 9 gives a smaller-source meeting.

Two Lean projects use the dependence between **successive** runs
of odd inputs. [Alick](cite:alick101) bounds two consecutive rises.
[Marshall](cite:marshall111) extends this approach to longer windows.
Their bounds concern local minima. An idea carries over to our
[bound of 98 landings](results.html#r-lap-length). At the end of a
long climb we already know some of the arithmetic of the start of
the next one. To exploit it we track a residue and a height between
visits and allow the length of the window to vary.

For very large periods the proof also needs a lower bound on a
linear form in two logarithms. One route uses [Rhin](cite:rhin1987)
as quoted by [Siefken, Proposition 31](cite:siefken2015).
Another uses [Marshall’s theorem `effMeasure100`](https://github.com/LeeMarshall1113/collatz-m-cycles/blob/4c5dfafd793e408578ef41d1608aee876587e40d/Collatz/Gelfond/Main.lean#L20-L63).
We adapted [the five relevant modules](https://github.com/vkuncak/collatz/tree/main/lean-mathlib/CollatzAnalysis/Gelfond)
from Marshall’s project under the [Apache 2.0 license](sources.html#gelfond-credit).
The [logarithm bound and its application](results.html#r-period-log)
have been checked in the local Mathlib project. This removes a
separate logarithm assumption from the period proofs.

Using our own [interval verification](results.html#r-local-periods)
through $2^{22}$, Lean proves 17 visits using the standard axioms
and 23 with one `native_decide` check. With the
[compiled interval proof](results.html#r-drop32) through
$2^{32}$ we obtain **33 visits** without further tree checks,
as well as [125,743 shortcut steps](results.html#r-step-counts).
These counts concern closed paths. They do not bound the
number of steps until a general trajectory reaches 1.

At minimum $2^{71}$ we
obtain 90, or 96 with 810 specified tree checks. A different
[table for 98](statements.html#note-N87) uses a smaller coefficient
for climbs many visits apart. **External inputs [NoLean].**
Two C++ programs checked both tables. They agree on
[all sixteen rows](statements.html#note-N96) for the larger bound,
which has 1,175 trees outside the kernel. Applying these three
bounds to every nontrivial cycle also uses
[Bařina’s published interval](cite:barina2025).

## When does the multiplier predict a drop? {#crossing}

A word with $h$ rises in $t$ steps has multiplier $3^h/2^t$.
The added ones contribute a positive correction whenever $h>0$.
[Rozier and Terracol](cite:rozierterracol2026) study segments
whose multiplier is below one but whose endpoint has not dropped.
Their Theorem 3.2 turns a failure ever to drop below $n\ge2$ into
infinitely many such segments starting at numbers of the form $2^k n$.
So finiteness would suffice for Collatz (Corollary 3.3). A count
over a bounded range leaves that finiteness question open.
[Niu’s preprint](cite:niu2026withdrawn) was withdrawn.

### What about the very first drop?

[Terras](cite:terras1976) conjectured that the first contracting
multiplier predicts the first actual drop below the starting
number. See also [Garner](cite:garner1981). [Rozier and
Terracol, Corollary 5.4](cite:rozierterracol2026) give agreement
up to starting value $2.8\cdot10^{19}$. Combining this with a
pair of neighboring fractions, [Gurwell, Corollary 4.2](cite:gurwell2026)
requires a counterexample to take at least 10,439,860,591 steps.
Our [bounded searches](results.html#r-first-coefficient) recover
that time threshold in Lean with the small-start result explicit.
[Chapter 48](Chapter48.html) supplies a smaller range internally.
The first test is exact through 447 for every start at least two
by kernel checks, and through 125,742 using the compiled
interval. The [optimality and failure examples](results.html#r-sharp-counter)
concern two fixed integer increments. The exact multiplier
continues to work on those examples. Compare the shorter score
in [Angeltveit, §4](cite:angeltveit2026).
Gurwell's Theorem 6.4 also gives a sharper starting-size
threshold for the next range by summing a rotation sequence.
We use a different hypothesis, a floor at the outputs of falls,
to [order all pairs](results.html#r-word-order) in a block and
compute [band records with a counter](results.html#r-integer-score).

[Chapter 27](Chapter27.html) uses a consequence of agreement
at the first drop. A shortest visit from the least start
would contradict an earlier return to or below that start.
Hence every prefix of this visit must keep its multiplier
at least one when the two first times agree. The [last rise
rule](results.html#r-last-rise) optimizes the normalized
additions under this constraint with a fixed deadline and
variable rise count. This gives an [inverse error bound](results.html#r-error-range)
in the same time range, with the input from
[Rozier and Terracol](cite:rozierterracol2026) explicit.
For [the exact maximum at time 51](results.html#r-worst-51)
Lean checks the small starts directly. Turning an upper
bound into an attained value requires winning the comparison
at the endpoint as well.

The [rotation in Chapter 29](results.html#r-turn-mean)
is related to [Gurwell's sum](cite:gurwell2026) and
the [cycle estimate](results.html#r-lap-length).
A phase depending on the best rival now keeps every
suffix weight at most one. This removes the return
hypothesis for [the asymptotic error bound](results.html#r-error-slope).
It also gives [a converse](results.html#r-error-shape)
in terms of cumulative rise counts.

Two further December manuscripts illustrate other parameters.
[Hikawa](cite:hikawa2026) groups candidate words by their number
of odd steps, retaining their compatible starting residues.
[Said Duran, Theorems A–C](cite:said2026cst) transfers cycle
arguments to the number of runs of odd steps. He reports a
Lean formalization with an explicit lower bound for a linear
form in logarithms and separate finite hypotheses for the
stronger cases. None of these first-drop results forces a
contracting prefix to occur.

**[NoLean] A restricted comparison.** Under the external numerical and
logarithmic inputs in our [return calculation](note:05-returns), the
first multiplier crossing observed at a return and the first return
below the starting value coincide through the first 32 returns, if
either occurs. This does not guarantee a drop within that many returns.
For the separate [power inequality](results.html#r-power-distance)
the earlier proof uses an explicit estimate of [Rhin](cite:rhin1987).
Two interval comparisons and Marshall’s theorem now give
[an unconditional proof](results.html#r-no-repeat). We ported the
logarithm series used by [Alick](cite:alick101) and the 215-digit
enclosure of [Marshall](cite:marshall111). The much stronger
polynomial bound quoted from Rhin is unnecessary for this conclusion.

## What would a successful rank have to do? {#ranking}

[Yolcu, Aaronson and Heule](cite:yolcu2023) encode the conjecture as
termination of a rewrite system (Theorem 3.17). Their method of
**relative termination** suggests a test for [ranks on returns](results.html#r-floor).
A label that never increases and strictly drops on selected steps
proves that those steps occur only finitely often. To repeat this
argument after removing them, we must still account for every path
connecting the remaining steps.

[Nashida, Theorem 4.1](cite:nashida2026finite) combines a
finite ordering of components with a height estimate in
contracting components and a 2-adic valuation on an isolated
expanding cycle. The [companion preprint, Theorem 8.2](cite:nashida2026matrix)
reports seven Lean proofs of weaker alternatives for the
modulo-eight questions. For example, any nonconverging
shortcut trajectory must hit $7\bmod8$ or $4089\bmod4096$.
Theorem 7.1 there concerns sums over fixed binary windows
with valuation terms for a particular truncated system.
Its obstruction requires a uniform strict decrease at
large inputs. The map and the form of the rank both matter.

Our [window example](results.html#r-profile)
compares actual shortcut states. Two ends of a growing path have the
same chosen substring counts. Any label using only those counts takes
equal values at the two ends. The [general obstruction](results.html#r-general-profile)
is a written argument.

A lexicographic tuple of $k$ natural numbers represents an ordinal
below $\omega^k$. [Berardi, Oliva and Steila](cite:berardi2014termination),
[Steila and Yokoyama](cite:steila2015reverse) and
[Schmitz](cite:schmitz2014ordinal) explain connections between descent,
bounds on changes and running time. [Chapter 10](results.html#r-tuples)
allows a limited number of missed decreases between marked visits.
[Kirby and Paris](cite:kirbyparis1982accessible) provide context for
tree games. A failure of a particular finite list of statistics
supplies no lower bound on the ordinal required by Collatz.

## What survives a change of coordinates? {#coordinates}

[Stérin and Woods, arXiv Theorem 16](cite:sterinwoods2020) read
ternary and binary representations of the same number from a column
and a row of a grid. A different choice is to use one alphabet
$0,1,2$ with place values in the ratio $3/2$, as in the rational bases
of [Akiyama, Frougny and Sakarovitch](cite:akiyama2008).

[Eliahou and Verger-Gaugry](cite:eliahou2025digits) show that an odd
shortcut step appends $1$. They ask how to halve an even input
(Question 20 in the journal, 4.4 on arXiv). We can run the doubling
rule of [Marsault and Sakarovitch, arXiv Definition 16](cite:marsault2013)
backwards. [Chapter 2](results.html#r-rational-digits) gives the
three-state rule, proves minimality for immediate output from right
to left and recognizes $20\bmod27$ by the suffix $121$.

**Computing a fixed iterate in binary.** A carry and a parity test
suffice for one shortcut step. There are two ways to pose the problem
for many steps. In the Presburger construction of
[Klaedtke](cite:klaedtke2005) a finite automaton reads an aligned
input and proposed answer. For computing an answer directly,
[Caucal and Rispal](cite:caucal2022) give sequential transducers.
Their [paper on powers](cite:caucal2025) describes the difficulty
of representing the products in reverse binary in §2 and develops
uniform constructions in other bases. Our
[reverse binary calculation](results.html#r-stream-minimum)
allows a final output word. It identifies the smallest machine for
each power on both clocks. The number of states contributed before
the last clock tick is governed by the [height repetitions](Chapter16.html).
In [Chapter 67](Chapter67.html) the aligned graph on pairs of
binary words has a larger minimum exponential rate than the machine
which can choose when to emit digits. The rates use the earlier
fixed-count calculation following [Leen](cite:leen2026tilted).

**Sequential circuits.** [Brent and Kung](cite:brent1982) give the
parallel prefix construction used in our [Boolean networks](Chapter68.html).
Shared prefix computations pass all the low bits between groups and
supply the carries of the binary adders with logarithmic depth.

**All input bits at once.** For [Chapter 71](Chapter71.html) we use
[Karatsuba and Ofman](cite:karatsuba1962) to implement a split into
two smaller Collatz calculations and a constant number of integer
products. [Harvey and van der Hoeven](cite:harvey2021) explicitly
include Boolean circuits in §1. Their size bound gives a theoretical
$O(k\log^2(k+1))$ circuit for $k$ steps on a $k$-bit word. The
number of gates, depth and size of a hierarchical description measure
different resources.

**Choosing an abstraction.** [Bouajjani, Habermehl and Vojnar](cite:bhv2004)
merge states according to intersections with predicate languages
(§4) or agreement on short continuations (§5). [Chapter 69](Chapter69.html)
computes the entire refinement for a carry threshold and identifies
the stable equivalence for any observation of a carry. A single
threshold can require exponentially many rounds in the trit count.

**Tracking reachability.** [Esparza, Raskin and Welzel-Mohr](cite:esparza2025)
intersect all inductive invariants expressible with a bounded number
of clauses at each width. Corollary 11 gives a regular overapproximation.
Their transition system preserves word length. It fits the fixed-width
machine of [Chapter 1A](Chapter01A.html) directly. To study exact
orbits with padding one must also account for steps beyond that width.
[Chapter 66](Chapter66.html) applies their construction to the exact
shortcut with endpoints in range. For the example of avoiding multiples
of three the entire answer depends only on the product of the clause
budget and the number of steps per transition.

[Chapter 72](Chapter72.html) asks for a cover of all low-bit words
with no coefficient contraction yet. Any fixed regular cover retains
a full arithmetic progression, even some paths certified to reach 1.
This limits that particular safety argument. The progression test
extends the [dyadic screen](Chapter49.html) to odd strides and gives
an explicit gap between possible counterexamples. Compare the role
of the least representative in [Lagarias, Theorem E](cite:lagarias1985).

[Greibach](cite:greibach1965) puts context-free grammars for nonempty words
in a form where each expansion consumes a letter. [Chapter 73](Chapter73.html)
uses this external reduction to bound the stack after a prefix. The unary
case of [Parikh](cite:parikh1966) would give eventual periodicity for the
zero strings from each pending symbol. Lean proves the needed one-sided
extension directly. Applying it to all zero extensions of ordinary integers
yields the characterization by coefficient stopping time.

[Chapter 74](Chapter74.html) allows a hypothetical failure of first-drop
agreement. On a record-setting path this leaves only a small overshoot
above the band. Applying the same coefficient test to that overshoot
bounds the latest possible record. A separate argument uses the estimate
of [Rhin](cite:rhin1987) as an explicit additional premise to turn a
hypothetical uniform coefficient deadline into a polynomial bound on
time to repetition.

[Chapter 75](Chapter75.html) returns to the active words of [Terras](cite:terras1976).
Allow an arbitrary initial multiplier from a surviving prefix. The count
at one deadline determines the entire future test on parity words. The
different possible counts are indexed by threshold multipliers. Splitting
at the least partial product as in the fluctuation argument of
[Sparre Andersen](cite:andersen1954sums) computes the increases at all thresholds.

[Chapter 76](Chapter76.html) gives the minimal states when the inputs are
ordinary digits. It combines the prefix restriction of [Terras](cite:terras1976)
with the earlier bound on the correction at a first contraction. This limits
how many prefixes can share a code, even when only the final survival bit
is needed. The two-increment test refines the [integer score](results.html#r-integer-score)
by proving optimality for the chosen counter convention.

[Chapter 77](Chapter77.html) exchanges time with rank on actual integer
trajectories. At rank zero this gives the peak version of the
[Sparre Andersen identity](cite:andersen1954sums). Compare
[Brandt, Theorem 1.1](cite:brandt1961), including symmetric conditioning.
For the invertible split into Feller chains and earlier work of
[Wendel](cite:wendel1960) on ordered partial sums see
[Pitman and Tang, §2 and §3.2](cite:pitmantang2023). The two-sided
exchange at a mark and the application to complete blocks of ordinary
Collatz starts use the segment comparison proved in this project.

[Chapter 78](Chapter78.html) builds the languages of all binary words
reaching 1 at or by a fixed total time. [Stérin, Definition 29,
Lemma 30 and Theorem 1](cite:sterin2020) instead allows arbitrarily
many halvings at a fixed number of odd steps. His choice of one
representation per ancestor can include leading zeros. We allow
all paddings and keep the earlier graph at each new deadline.

[Chapter 79](Chapter79.html) transfers the pruned leaf counts of
[Applegate and Lagarias](cite:applegatelagarias1995tree), as stated in
[Kontorovich and Lagarias, Theorem 2.4 and (6.2)](cite:arxiv0910.1944),
to lower and upper bounds on the size of the machines. It uses
the rectangle argument of [Glaister and Shallit, Theorem 1](cite:glaistershallit1996).
Our step constructs the distinguishing pairs by isolating a multiple
of a power of two inside each ternary restriction.

[Chapter 80](Chapter80.html) proves the part of
[Cobham's theorem](cite:cobham1969) needed for binary and
ternary kernels. It adapts the local periods of [Krebs](cite:krebs2018).
[Mol, Rampersad, Shallit and Stipulanti](cite:mol2019) also study
the length of agreement on a finite initial interval.
[Bell and Lagarias, Theorem 1.2](cite:belllagarias2015) characterize
the rationality of the generating function for starts reaching 1.
Here the weaker hypothesis of regularity of their binary representations
already implies convergence. The argument works by proving that
any regular question unchanged by a shortcut step is constant on
the positive integers.

[Chapter 81](Chapter81.html) also uses the rectangle argument
of [Glaister and Shallit](cite:glaistershallit1996) to give an
exact cost at a fixed cut for all sufficiently late deadlines.
One distinguishing high part works against every competing
column of at least the same slope.

[Chapter 82](Chapter82.html) extends the application of
[Cobham's theorem](cite:cobham1969) to questions invariant
under any fixed positive number of steps. The even and odd
visits to 1 are each nonregular. This separates a condition
on the total time from the fixed rise count in [Stérin](cite:sterin2020).

[Chapter 83](Chapter83.html) allows finitely many exceptions
to the block identity, so that [Cobham's theorem](cite:cobham1969)
also applies to a question about the first visit itself.
A repeating pattern of allowed dates can survive regularity
only when it is constant.

[Chapter 84](Chapter84.html) uses the reduced ordered diagrams
of [Bryant](cite:bryant1986) and the subset optimization of
[Friedman and Supowit](cite:friedmansupowit1990). Here the
survival question has no redundant next test at any undecided
prefix in low-first order. We also try symbolic iteration on
the heights left after removing a known set.

[Chapter 85](Chapter85.html) uses the parity bijection
of [Terras](cite:terras1976) to re-encode the input.
The simple counter for surviving parity words can also
read the needed ternary digits of the height and apply
the [inverse sieve](Chapter56.html). We distinguish this
operation from variable ordering in the original coordinates.

[Chapter 86](Chapter86.html) complements
[Weaver 178](cite:weaver2026meeting) with a bound uniform
in the high part, including every odd progression. Isolation
is tested both by elapsed time and by the number of rises.
The proof also guarantees growth and covers steps beyond
the width. It determines the exponent in the sublinear
extension regime. The polynomial factor in the fair-bit
density is a different level of precision.

[Hosaka, Takenaga and Yajima](cite:hosaka1994) bound
width for ordinary threshold functions from both ends.
[Abío et al., Sections 3 and 5](cite:abio2012) store
intervals of equivalent right-hand sides when constructing
decision diagrams. [Chapter 87](Chapter87.html) uses
circular intervals and offsets depending on the rise
count. It bounds the number of rows in terms of the
number of paths that pass the test before restricting the
address, also when hiding the last parity variables.

Eliahou and Verger-Gaugry also prove that a limiting
even fraction of $1/2$ **along every positive shortcut orbit** is
equivalent to Collatz (Proposition 6). Their auxiliary map $U$
instead appends $2$ at an even input. For the distinction between
normality questions about rational-base words and the actual
Collatz itinerary, see [Andrieu, Eliahou and Vivion, §3.3](cite:andrieu2026).

[Asli’s rotation model](cite:asli2026) gives a useful way to track
phase. [Our analysis](note:07-rotation) separates the bounded error
before repetition from the positive error on each lap of the trivial
cycle. [Soileau](cite:soileau2025) describes averages of a linear
operator. With the [constant term treated consistently](note:01-soileau),
the limit test at a single angle and weight already encodes the
whole convergence problem.

[Chamberland](cite:chamberland1996continuous) studies a real extension.
[Letherman, Schleicher and Wood](cite:letherman1999holomorphic) study
holomorphic extensions. These maps agree with the shortcut at integer
inputs. They can have very different behaviour away from the integers.
The guide’s [H1](statements.html#guide-H1) and [H2](statements.html#guide-H2)
compare the derivatives and the basin formulations.

The factorization of the trigonometric extension also
appears on the integers in [Chapter 29](Chapter29.html).
In the coordinate $4x+1$ each step [adds one before
multiplying](results.html#r-quarter-step). Its use here
only requires integer orbits.

Try the [complex explorer](../../complex-explorer/index.html).
Select **Basin boundary**, then switch between $F$ and $G$ without
changing the view. Both send $1$ to $2$ and $2$ to $1$. Near that
cycle $F$ has multiplier $3/4$ while $G$ has multiplier zero. The
multiplier is the derivative of the two-step map at the cycle. The
difference affects how nearby points approach it. The colours show
a finite numerical test. A pixel alone cannot establish convergence.

## Where else is Collatz being formalized? {#formalization}

The [Collatz Conjecture Challenge](cite:ccchallenge) tracks papers
through [formalization, audit and acceptance](https://ccchallenge.org/method).
On 13 December 2026 it listed 1 of 417 target papers as formalized,
[Böhm and Sontacchi](cite:bohm1978) ([audit](https://github.com/orgs/ccchallenge-org/discussions/5)).
It also showed 29 papers in progress and 16 formalizations ready
for audit. One paper can have several implementations. For instance,
the [Tao entry](https://ccchallenge.org/#Tao2022) listed three.

**Following a paper in Lean.** Ralf Stephan’s [Collatz Map Basics](cite:leanbasics)
has a [blueprint](https://rwst.github.io/Collatz-Map-Basics/).
His wider [lean-code collection](cite:leanrwst) includes proofs,
cited assumptions and open statements. These links give starting
points for comparing definitions with this book.

| Code | Paper and question | In this book |
| --- | --- | --- |
| [CC](https://github.com/rwst/lean-code/tree/main/CC) | [Terras](cite:terras1976) and [Everett](cite:everett1977) on parity words | [Lifting one trajectory](results.html#r-lift) |
| [BL](https://github.com/rwst/lean-code/tree/main/BL) | [Bernstein and Lagarias](cite:bernstein1996) on the coding permutation | [Finite prefixes and 2-adic starts](#lit-parity) |
| [L90](https://github.com/rwst/lean-code/tree/main/L90) | [Lagarias, §2](cite:lagarias1990cycles) on rational cycles | [Repeating a block](#lit-cycles) |
| [EVG25](https://github.com/rwst/lean-code/tree/main/EVG25) | [Eliahou and Verger-Gaugry](cite:eliahou2025digits) on base $3/2$ | [Digits of a landing](results.html#r-rational-digits) |
| [RT](https://github.com/rwst/lean-code/tree/main/RT) | [Rozier and Terracol](cite:rozierterracol2026) on paradoxical segments | [Actual descent at a return](#lit-crossing) |
| [SRS](https://github.com/rwst/lean-code/tree/main/SRS) | [Yolcu, Aaronson and Heule](cite:yolcu2023) on string rewriting | [Removing selected transitions](#lit-ranking) |

**Results about many starts.** Trevor Morris’s [tao-collatz](cite:leantao)
formalizes [Tao’s theorem](cite:tao2022) on small orbit minima
for logarithmic density one of the starts.
For [Gao’s question](cite:gao1993) in [Lagarias’s formulation, entry 68](cite:lagariasbib1),
Omar Javier Said Duran’s [gao-palomar](cite:leangao) and
[companion preprint](cite:said2026gao) concern a different event.
For a set of $n$ of natural density one, the orbits of $n$ and $n+1$
meet at the same time $k\le\log_2 n$ on the **ordinary** clock.
Two paths can meet before we know whether either reaches 1.

Our [reading note](note:10-formalizations) records the versions and
the scope of the comparison. The links describe other projects.
The proof links in our [register](statements.html) refer to this repository.
