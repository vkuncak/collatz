# Related work

A useful way to compare two Collatz results is to ask **which inputs
vary, which steps count and what is guaranteed**. A claim about almost
every start may leave out the particular orbit we are looking for. A
claim about every orbit can still supply just one visit.

For a first reading, try [Lagarias’s overview](cite:lagariasoverview2010),
which describes the subject as of 2010, and [Tao’s illustrated
lecture](cite:taoSlides). The links on author names lead to the cited
works. Superscript numbers lead to the bibliography. A reference records
a source. Only the indicated project statements have been checked in Lean.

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

## Which maximum are we trying to improve? {#growth}

[Oliveira e Silva](cite:oliveira1999) studies record holders.
[Kontorovich and Lagarias, Definitions 2.6–2.7](cite:arxiv0910.1944)
let the time vary for one input. Write that maximum excursion as
$H(x)=\sup_{t\ge0}T^t(x)$, allowing infinity. We also hold time
fixed and let the start vary over $k$-bit integers (`WordGrowth.M`).
At $k=5$, $31$ wins at time five, but $27$ beats it at time eight.
[Chapter 1](results.html#r-fixed-time) explains the exact connection.

Starting from $2^k-1$, all $k$ inputs are odd. The last output
$3^k-1$ is even. This accounts for the extra step relative to
the pure odd-to-odd convention in [Helmdach, §3](cite:zen20006877).
The shift by one gives the [sharp bound in time](results.html#r-sharp).
The additional project result is a [test for later times](results.html#r-cut)
in terms of the number of even inputs. [Coordinating the climbs](results.html#r-coverage)
then gives an increasing gain over $x^{\log_2 3}$ at almost all bit lengths.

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

Our [Lean certificate](results.html#r-verify) reaches $2^{22}$
inclusively. Rechecking one finite Boolean computation quickly
with `native_decide` helps with execution cost. The number of
residual cases still matters. The [two-path sieve](results.html#r-merge)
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

## What can a cycle word tell us? {#cycles}

With $r$ odd inputs in a cyclic word of length $N$ and $3^r<2^N$,
one can solve the affine return equation over the rationals.
[Halbeisen and Hungerbühler (1997)](cite:halbeisen1997) already
identify the maximum possible minimum over rotations and an extremal
word. Read [Fernández and Ibáñez](cite:fernandezibanez2026) alongside
this result. The [second maximum](note:02-second) and the
[separation of integer cycles](note:02-cycle-words) address
what happens away from the extremal arrangement.

[Knight](cite:knight2026) excludes nontrivial integer cycles for
a balanced class of words. In [the compressed period experiment](statements.html#note-N10),
the eighteen balanced examples check the calculation. Three
further words perturb that balance and require their own arithmetic
tests.

[Hercher](cite:hercher2023) counts local minima. Read the paper with its
[2026 corrigendum](cite:herchercorr2026). A landing counts a visit to
$20\bmod27$, which can occur inside a run. Lower bounds on the two
counts cannot simply be interchanged. See [the bound of 90 landings and
the asymptotic result](results.html#r-lap-length). [Our comparison](note:03-hercher)
also identifies where Hercher’s Lemma 9 gives a smaller-source meeting.

## When does the multiplier predict a drop? {#crossing}

A word with $h$ rises in $t$ steps has multiplier $3^h/2^t$.
The added ones contribute a positive correction whenever $h>0$.
[Rozier and Terracol](cite:rozierterracol2026) study segments
whose multiplier is below one but whose endpoint has not dropped.
[Niu’s preprint](cite:niu2026withdrawn) was withdrawn.

**[NoLean] A restricted comparison.** Under the external numerical and
logarithmic inputs in our [return calculation](note:05-returns), the
first multiplier crossing observed at a return and the first return
below the starting value coincide through the first 32 returns, if
either occurs. This does not guarantee a drop within that many returns.
The separate [power inequality](results.html#r-power-distance) makes
its hypothesis from [Rhin](cite:rhin1987) explicit in Lean.

## What would a successful rank have to do? {#ranking}

[Yolcu, Aaronson and Heule](cite:yolcu2023) encode the conjecture as
termination of a rewrite system. Our [window example](results.html#r-profile)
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

Try the [complex explorer](../../complex-explorer/index.html).
Select **Basin boundary**, then switch between $F$ and $G$ without
changing the view. Both send $1$ to $2$ and $2$ to $1$. Near that
cycle $F$ has multiplier $3/4$ while $G$ has multiplier zero. The
multiplier is the derivative of the two-step map at the cycle. The
difference affects how nearby points approach it. The colours show
a finite numerical test. A pixel alone cannot establish convergence.
