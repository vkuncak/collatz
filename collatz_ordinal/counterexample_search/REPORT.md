# Structured counterexample search and pattern exclusions

Date: 6 December 2026. Active research from repository commit
`e7a099c91d4efbea08123b906bf780581668b5af`, following the report of cycles 1–12.
This component is separate from the proposed cycle-13 parser implementation.

## Outcome

**No positive Collatz counterexample was found.** The search did produce
uniform first-descent exclusions for two large classes of digit patterns,
exact filters for the remaining simple patterns, and a further infinite
obstruction to the proposed repeated-connector grammar. Selected integers
with more than ten million binary digits were followed all the way to one.
Enormous compressed candidate periods were rejected by exact arithmetic.

The work uses the shortcut map `C(n)=n/2` for even `n` and `(3n+1)/2` for odd
`n`. Executable convergence checks stop at one. A first-descent certificate
proves a finite iterate below its start; it excludes a **least** nonterminating
start but does not alone prove convergence of every member of its class.

All uniform-family results below combine paper arguments with complete finite
certificate inventories and exact replay. They are not new Lean theorems.
The experiments are selected families and samples, not an enlarged contiguous
verification interval. No literature-priority claim is made.

## 1. External bounds and necessary conditions

The conservative baseline is Bařina's published verification of all positive
integers below `2^71 = 2361183241434822606848`:
[The Journal of Supercomputing 81, 810 (2025)](https://doi.org/10.1007/s11227-025-07337-0).
The indexed primary project page reports the somewhat larger `2075*2^60`.
A separate [project report](https://collatz.talonsystems.no/) describes a
first pass through `1.5*2^72` with an unfinished independent second pass.
The principal new actual-integer batch is entirely above `2^73`.
These external verification computations were not rerun here.

If a counterexample exists, its least starting value `m` never reaches any
value below `m`. There is a further necessary condition: its orbit cannot
merge with the orbit of any smaller positive start. This coalescence condition
can exclude a candidate even when its own first descent is very late.

Hercher's [Lemma 9 and Remark 10](https://arxiv.org/html/2201.00406v3) show
that the least nonterminating start must have exactly one even step after its
initial maximal odd run. An initial even run of length at least two gives
a merger with `(m-1)/2`. For nontrivial cycles, Hercher's Corollary 29, combined
with the published verification range, requires more than `1.375*10^11`
odd terms. The compressed periods tested below respect that scale.

Coalescence excludes a least nonterminating **start**. A smaller start outside
a nontrivial cycle can enter that cycle, so the same argument does not by
itself exclude a value from being the minimum **on** a cycle. This distinction
is maintained in the cycle and finite-start searches.

Full source routing and the status of each external claim are in
[sources.json](sources.json).

## 2. Uniform exclusions of infinite digit-pattern families

### 2.1 Repeated binary motifs of width at most sixteen

Let `w` be the specified width of a binary motif and `a` its integer value.
Repeating that block `r` times produces

\[
 N_r=a\frac{2^{wr}-1}{2^w-1}.
\]

For every width `1<=w<=16` and every positive motif except the all-one motif,
every resulting integer greater than one has finite first descent. Positive
even motifs descend in one step. The stored nontrivial catalog covers
**65,519 odd motif/width descriptions**, which can describe overlapping
families. Leading zeros within the specified motif width are included.
All-one motifs produce the remaining Mersenne family `2^L-1`.

The proof mechanism is finite. Once `wr>=k`, the first `k` parity bits of
`N_r` are those of the odd-denominator rational center `-a/(2^w-1)`, because

\[
 N_r\equiv-a(2^w-1)^{-1}\pmod{2^k}.
\]

A recorded parity word has affine map `(A n+b)/2^k` with `A<2^k`. Its exact
descent threshold is `n>b/(2^k-A)`. Choose `r0` so that `wr0>=k` and the
smallest covered member exceeds this threshold. Every `r>=r0` has the same
parity prefix and a stronger descent margin. Every smaller positive
nonterminal instance is replayed separately.

The largest recorded uniform prefix has **180 shortcut steps**, and the
largest `r0` is **12**. All **7,596** smaller nonterminal checks passed;
terminal inputs equal to one are separately recorded. Arbitrary leading
binary digits may also precede a certified sufficiently long suffix, since
positive lifts preserve the residue and increase the descent margin.

### 2.2 Almost-all-one strings with a fixed defect

Consider

\[
 n=2^L-c,\qquad 1\le c\le65,535,
\]

for positive nonterminal instances. Even defects give even inputs. Among
the **32,768 odd defects**, the same method proves first descent for every
admissible exponent for **32,765** defects. Only

\[
 c\in\{1,5,17\}
\]

remain outside this particular uniform-prefix argument.

Here the stable residue is `-c mod 2^k`. Every recorded contracting prefix
therefore covers all sufficiently large exponents. All **35,384** smaller
nonterminal checks passed. The largest prefix and exponent threshold are
both **130**. The complete list of positive exponents below each threshold
starts at `c.bit_length()`; this omits no positive instance.

The three exceptions have exact negative periodic centers:

| Defect | Center | Parity period | Length | Odd steps | Multiplier |
|---:|---:|---|---:|---:|---:|
| 1 | -1 | `1` | 1 | 1 | `3/2` |
| 5 | -5 | `110` | 3 | 2 | `9/8` |
| 17 | -17 | `11110111000` | 11 | 7 | `2187/2048` |

Every prefix of the corresponding infinite parity sequence expands. Thus
no one fixed contracting prefix, or fixed bounded-prefix catalog, can settle
all positive lifts of these centers. This does not obstruct proofs whose
length depends on `L` and does not imply divergence of any positive lift.

See [pattern_search/REPORT.md](pattern_search/REPORT.md) for the complete
proofs and catalogs. Besides the component's independent verifier, a second
checker, [verify_uniform_independent.py](verify_uniform_independent.py),
recomputes coefficients and residues without importing the search code,
checks completeness of both parameter catalogs, and replays all **42,980**
finite nonterminal exceptions one elementary step at a time.
[uniform_independent_review.json](uniform_independent_review.json) records
the successful check. A separate mathematical audit is in
[reset_families/FAMILY_AUDIT.md](reset_families/FAMILY_AUDIT.md).

## 3. Sharpening the three remaining simple families by coalescence

Even exponents are excluded as least-counterexample starts in all three
families. For `c=1` this follows from Hercher's initial-even-run merger.
For `c=5,17`, an even exponent makes `n=2^L-c` congruent to two modulo three,
giving the smaller positive odd predecessor `(2n-1)/3`.

For odd exponents and `c=5,17`, the start is divisible by three and has no
smaller direct positive predecessor of any length: every backward step is
forced to double until an odd predecessor exists, and an odd shortcut step
can never output a multiple of three. Merger tests at later checkpoints
still give useful exclusions.

For example, for `L>=7`:

- `c=1` excludes `L=5 (mod 6)` by a direct `110` predecessor, and also
  `L=13 (mod 54)` by a later merger.
- `c=5` excludes `L=31 (mod 54)` through a merger with
  `(64*2^L-353)/81`, using forward word `1101` from `n` and source word
  `1111011100` from that smaller start.
- `c=17` excludes `L=29 (mod 54)` through a merger with
  `(64*2^L-1121)/81`, using forward word `111101` and source word
  `111101111100`.

The finite source catalog searched words through length 22, forward prefixes
through length 44, and at most eight uncancelled inverse powers of three.
Its normalized **70 exact merger clauses** have common exponent threshold
seven. They leave these necessary exponent classes:

| Defect | Effective modulus | Surviving classes |
|---:|---:|---:|
| 1 | 1458 | 438 |
| 5 | 1458 | 672 |
| 17 | 1458 | 673 |

Survival means only that this finite catalog did not reject the exponent.
It is not absence of every possible coalescence or evidence of divergence.
The verifier checks all symbolic coefficients, integrality congruences,
strict size bounds, exact parity guards, the resulting classification,
140 positive merger replays, and 138 even-exponent controls.
See [pattern_search/coalescence/](pattern_search/coalescence/).

## 4. Actual-integer trajectory searches

### 4.1 Samples and full convergence checks

The separate batches overlap and should not be added as if they were distinct
integers or disjoint trajectories.

| Batch | Scope | Result |
|---|---|---|
| Pattern exploration | 10,869 distinct starts at least `2^71` | Every start has exact first descent; 56 hardest samples independently replayed to one |
| Reset exploration | 901 distinct starts, 900 above `2^71` | Every start has exact first descent; largest two independently followed to one |
| Targeted odd exponents | 13,240 starts above `2^73` | Every start reaches one |
| Critical-slope prefixes | Six starts above `2^73`, with 1,000, 10,000, or 100,000 forced expanding steps | Every start reaches one; predicted prefix endpoints independently match |
| Additional large patterns | Million-digit decimal strings, million-bit lifts, and ten-million-bit negative-cycle shadows | Every tested start reaches one |

The targeted odd batch includes every odd exponent `75<=L<=10001` for
defects five and seventeen, and the same exponents excluding `L=5 (mod 6)`
for the Mersenne family, plus exponent `10000003` for all three. The stronger
70-clause catalog was analyzed separately. The batch represents
**649,586,995 shortcut steps**, counting each tested trajectory separately.
Shared tails therefore contribute repeatedly to that sum.

### 4.2 Large starts passing the bounded coalescence filter

These three exponents pass the stored catalog and exceed all cited empirical
starting-value bounds by an enormous margin. Every result below is a complete
trajectory to one, not merely a first-descent or verified-basin hit.

| Exact input | Binary digits | Shortcut steps to one | Ordinary `3n+1` steps to one |
|---|---:|---:|---:|
| `2^10000005-1` | 10,000,005 | 86,365,131 | 134,546,161 |
| `2^10000001-5` | 10,000,001 | 60,944,912 | 93,087,572 |
| `2^10000001-17` | 10,000,001 | 58,656,050 | 89,354,599 |
| `10^1000000-1` (one million decimal nines) | 3,321,929 | 19,835,304 | 30,254,084 |
| `(10^1000000-1)/9` (one million decimal ones) | 3,321,925 | 15,995,420 | 23,991,505 |

The root implementation uses GMP and exact affine parity polynomials,
composed by binary splitting. This follows the standard technique described
by [Elsenhans (2026)](https://doi.org/10.1007/s40993-026-00811-5), with an
independent C++ implementation. Long maximal odd runs and even runs also use
exact closed formulas. Explicit time, size, and step limits return unresolved
statuses; no such status remains in these completed batches.

Each macro consumes fewer than `bitlength(n)-1` steps, so its intermediate
positive values cannot reach one: every shortcut step is at least half its
input. This prevents a macro from silently overshooting the stopping point.
Small final values are replayed one step at a time. The recorded total
shortcut and odd-step counts therefore give exact stopped trajectory lengths;
the ordinary count is their sum.

The macro program was checked against elementary Python trajectories on
118 varied starts, including random inputs, all constructor forms, and
long forced prefixes. Two large reset trajectories also agree exactly with
an independent GMP maximal-phase engine. Additional elementary replays
through 100,003-bit inputs investigate the observed agreement in stopping
counts for related exponents. Fields named `descent_observed_by_step` are
upper bounds on first-descent time, and `max_checked_checkpoint_bits` is
not asserted to be the full orbit peak. Exact first descents and full peaks
for the reset cases come from the independent phase/elementary checks.

Source and results: [macro/](macro/).

## 5. Reset family: exact reduction and an infinite grammar obstruction

The report's reset family has the compact binary spelling

\[
 n_j=\frac{2^{6j+2}-13}{9}
     =\bigl((111000)^{j-1}11011\bigr)_2.
\]

After its initial phase `110`,

\[
 C^3(n_j)=2^{6j-1}-1.
\]

Its convergence question is therefore exactly the corresponding Mersenne
subsequence, input by input. This explains the forced enormous odd runs
and prevents counting the same underlying search direction twice.

At `j=131078`, the input has **786,467 bits and 236,751 decimal digits**.
Its first descent occurs after **3,012,009 shortcut steps**, and it reaches
one after **6,821,803 shortcut steps**. Its actual peak has **1,246,523 bits**.
The first descent was independently replayed one shortcut step at a time,
including its exact hexadecimal endpoint; the full convergence counts agree
between the phase and polynomial engines.

There is also a new obstruction relative to the proposed repeated-connector
grammar. For `j=6 (mod 32)`, the known two-tail/two-connector prefix reaches

\[
 Z=\frac{3^{6j+1}+13}{128}>n_j.
\]

If `j=38 (mod 512)`, the exact congruences
`3^229=2419 (mod 4096)` and `3^3072=1 (mod 4096)` imply `Z=19 (mod 32)`.
The next maximal odd/even phase is exactly **1100**, with endpoint

\[
 \frac{9Z+5}{16}=\frac{3^{6j+3}+757}{2048}>n_j.
\]

Its second even step occurs before the next alternating tail. The proposed
grammar permits extra even connectors only after tails, so increasing its
tail cap cannot admit this phase. This proves an infinite raw-language
obstruction even with arbitrarily many permitted tail/connector stages.
It does not prove public-selector failure: other direct sources and recursive
fallback may succeed. See [reset_families/REPORT.md](reset_families/REPORT.md).

## 6. Enormous compressed periods and the limit of simple pumping

For a nonempty parity word with affine map

\[
 F_w(n)=\frac{An+B}{D},\qquad A=3^s,\quad D=2^k,
\]

an exactly periodic orbit must start at

\[
 \xi=\frac{B}{D-A}.
\]

Expanding words have a nonpositive fixed point, so they cannot repeat forever
on a positive integer. More precisely, if `T=(D-A)n-B` is nonzero, the exact
number of initial parity bits agreeing with `w` repeated forever is
`v2(abs(T))`. Thus the number of complete repeated blocks is
`floor(v2(abs(T))/k)`. The affine geometric-sum identity gives a finite proof;
the result was replayed on 67,320 word/input pairs. It extends the local
countdown viewpoint of the existing report and does not establish a new
general divergence obstruction beyond the specified repeated-pattern scheme.
This parity comparison uses the unrestricted shortcut map; a visit to one
already settles the corresponding positive stopped trajectory.

For example,

\[
 2^{3r}-5\xrightarrow{(110)^r}9^r-5,
\]

but the next parity is zero, so another `110` block does not begin.
Arbitrarily long prescribed expansion is compatible with an eventual exit.

The compressed-period engine represents concatenation and repetition as a
small directed acyclic grammar and evaluates affine maps with exact outward
dyadic intervals. It rejected **21 specified huge candidate periods**:

- Eighteen balanced controls, from **217,976,794,617** to
  **139,694,794,708,741,478,486,001,936,819** shortcut steps.
- Three nonbalanced perturbations of the smallest period, each retaining
  **137,528,045,312 odd steps**.

Their positive rational cycles have all states above `2^71`, but none has
an integer fixed point. For the smallest balanced control,

\[
 110393341975658992675347<\xi<110393341975658992675348.
\]

The balanced cases are controls consistent with Knight's published
[exclusion of integer high/Christoffel cycles](https://doi.org/10.1016/j.disc.2025.114812).
They are not new literature exclusions. The three nonbalanced cases have
one, two, or three cyclic `00` pairs, distinguishing them from the balanced
word and one another. They are excluded directly by their own arithmetic
certificates, without a novelty claim.

[verify_compressed_independent.py](verify_compressed_independent.py) imports
no generator code, uses a different powering order and higher precision,
and independently verifies all 21 exclusions and their rational-orbit
lower bounds. It also verifies an elementary Farey certificate requiring
at least 72,057,431,991 odd terms at the published empirical floor. That
reproduced necessary bound is weaker than Hercher's published restriction
and is retained as a validation calculation, not an improvement.
See [theory/RESULTS.md](theory/RESULTS.md).

## 7. Remaining mathematical target

The search for a least nonterminating start among these simple repeated-digit
families has been narrowed to exponent-dependent behavior near the three
negative cycles, together with more complex patterns outside the bounded
motif/defect ranges. The exact pump-exit theorem requires
an actual divergence construction to control successive changes of pattern,
rather than prescribe one expanding block forever. The later-checkpoint
merger filters are stronger than direct-predecessor checks and leave explicit
congruence classes for further exploration.

For the certificate program, the new `1100` obstruction shows that a larger
tail count alone cannot close the raw grammar gap. A useful next language
must admit and control contracting maximal phases while the retained target
is still unmet. Nothing here proves a universal successful stage count,
universal selector coverage, or a positive counterexample.

## Reproduction and evidence map

Run from the repository root. Python 3 and a C++ compiler with GMP are needed
for the large-integer engine.

```sh
python collatz_ordinal/counterexample_search/verify_uniform_independent.py
python collatz_ordinal/counterexample_search/verify_compressed_independent.py
python collatz_ordinal/counterexample_search/pattern_search/coalescence/verify_coalescence.py
python collatz_ordinal/counterexample_search/macro/run_experiments.py large --build
python collatz_ordinal/counterexample_search/macro/verify_macro.py
python collatz_ordinal/counterexample_search/macro/run_experiments.py shadows
python collatz_ordinal/counterexample_search/macro/run_experiments.py critical
python collatz_ordinal/counterexample_search/macro/run_experiments.py odd
python collatz_ordinal/counterexample_search/macro/run_experiments.py survivors
```

The component reports document the original motif, defect, reset, coalescence,
and period generators. Full inventory certificates, primitive replay
receipts, exact endpoint files, and all trajectory records accompany them.
The [artifact manifest](artifact_manifest.json) records the files included in
this milestone. The [integrity review](verification_summary.json) checks the
component manifests, independent-verification receipts, engine source hash,
and statuses of all completed large-integer trajectory batches.
