# Smaller mergers on a sufficient set

Date: 8 December 2026. This is the active main research direction.
It follows the completed endpoint component in [PR #40](https://github.com/vkuncak/collatz/pull/40),
whose verified head is `b2d61acb1f47265f2baf3d47b491ecb544c8ed94`.
The goal remains a proof for every positive integer; universal merger
coverage is not proved in this checkpoint.

## The global proof obligation

Use the shortcut map T and the set S={27k+20:k>=0}. Monks et al.,
[Theorem 6.4](https://arxiv.org/pdf/1204.3904v2#page=22), prove that
every divergent positive orbit and every nontrivial positive cycle
visits S. The [primary audit](global/PRIMARY_SOURCE_AUDIT.md) verifies
the version, exact scope, and printed pages 16, 22 and 23. A complete
19-edge potential certificate independently reconstructs the known
hitting conclusion.

The remaining global obligation is

\[
 \forall k\ge1\;\exists\ell<k,\ a,b\ge0:\quad
 T^a(27k+20)=T^b(27\ell+20),\qquad \ell\ge0.
\]

Both words must be actual trajectories. Since 20 reaches 1, strong
induction within S would prove that every S-member terminates; the
published theorem then rules out every possible counterexample.
The smaller source must remain in S. The automatic predecessor
18k+13 of 27k+20 lies outside it, and even its smallest dyadic
representative in S is too large.

## Uniform results in this checkpoint

The [arithmetic proof](arithmetic/DYADIC_LIFTS_AND_RUN_FAMILY.md)
gives the canonical smallest S-member on each dyadic ray and an
infinite family of valid smaller ancestors. For every v>=3, take

\[
 w\equiv(-1)^v\pmod4,\qquad 2^{v-2}w\equiv7\pmod9,
 \qquad w>0.
\]

Then

\[
 x=(3^v w-1)/4,\qquad y=3\cdot2^{v-2}w-1<x,
 \qquad T^v(y)=x,
\]

with exact word 1^(v-2)01 and both sources in S. These disjoint
progressions have relative natural density exactly one sixth in S. Their intersection with
each fixed repeated `111100` cylinder still has relative density
one sixth, by an exact CRT argument. This gives reductions for inputs
with arbitrarily long initial expanding returns, without asserting
that all such inputs are covered.

The [expanding-return proof](expanding/EXPANDING_RETURN_CYLINDERS.md)
gives the full cylinders for every repetition depth and all 64 next
lifts: 63 exit classes and one continuing class. It also proves five
additional merger families using actual inverse words. For example,

\[
 x=15616847+34012224t,\qquad
 y=12999359+28311552t<x,\qquad t\ge0,
\]

both lie in S and merge at F(x)=(81x+65)/64. This family is disjoint
from the preceding one-sixth family. Its full affine inverse word
is checked coefficient by coefficient, so it is a uniform statement
rather than a finite collection of successful inputs.

The [global bridge](global/SUFFICIENT_SET_GLOBAL_BRIDGE.md) also gives
the two-arm family

\[
 x=128+1296t,\quad y=20+216t<x,\quad T^4(x)=T^3(y).
\]

It demonstrates why a merger search should allow a shared future
checkpoint instead of requiring a literal forward return to S.

## An explicit common remainder

The positive progression

\[
 x\equiv20\pmod{531441}
\]

avoids the one-run family, the five displayed expanding-endpoint
families, and the two-arm family. It is compatible with arbitrarily
many initial `111100` returns. Thus those proved families have not
closed the global induction. The exact surviving classes remain
visible in the proofs and checker; no bounded coverage percentage
is extrapolated to infinite depth. Inputs in this remainder are not
asserted to be counterexamples or to lack other certificates.

## The secondary long-ascent test

The [long-ascent analysis](ascent/LONG_ASCENT_TRANSFER.md) proves the
free-digit threshold at time b for n in [2^b,2^(b+1)) with
n=-1 modulo 2^h. It reproduces the supplied time-2b counts 699/4096
at b=18 and 9518/65536 at b=24; the additional b=30 count is
146413/1048576. These are finite evidence, not a limiting theorem.

Put kappa=log_2(3). For h=floor(b/3), a direct transfer of an ambient exceptional bound
O(X^(1-D)) would require D>kappa/(2+kappa), approximately 0.4421.
The literal simultaneous-translate use of Inselmann's Lemma 2.13
requires approximately 0.8842. A uniform typical-growth set with
small enough error epsilon for the 2b deadline, and whose upper
estimate holds at every time 0<=t<=floor(log_2 m), necessarily has
D<=2epsilon/kappa, below even the former requirement. This identifies
an obstruction to that particular ambient-count argument. It does
not refute the proposed relative descent theorem or other progression
methods. A progression-specific estimate remains the useful target.

## Verification and continuation

Four primary suites pass **8,960 exact controls**, separately from
the ordinary uniform proofs and independent internal reviews. See
[REVIEW.md](REVIEW.md), [PROVENANCE.md](PROVENANCE.md), and the
[aggregate receipt](validation.json). Run:

```sh
python research_directions/sufficient-set-mergers-2026-12-08/validate.py
```

The aggregate retains all 1,010 parent report source hashes and all
28 files of the published endpoint component. It does not replay
historical research suites or Lean. The report integration adds this
work and the preserved endpoint continuation without changing prior
statement or proof blocks.

The [next research task](NEXT_SOURCE_STEP.md) focuses on the explicit
remaining S-classes. Further generic endpoint-lattice optimization
remains paused, with its source-specific gap preserved.
