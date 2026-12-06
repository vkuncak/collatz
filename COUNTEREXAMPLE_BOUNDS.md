# What our results imply about a divergent counterexample

Status: 6 December 2026; completed research through cycle 12, checkpoint
d9f483f41a328feb99dc73b351410ef6ab70a26a.

## Answer

We have **not established a new numerical verification record or a new
record lower bound for the smallest divergent Collatz start**. We have
expanded our structural first-descent coverage, proved exact properties
of our certificate hierarchy, and connected actual phase clipping to an
internal well-founded call graph.

"New coverage" in the cycle reports means new relative to the preceding
public selector in this repository. It does not mean that the displayed
starting integers were previously unknown to converge, or that the
family exclusions are novel relative to all published Collatz methods.

The latest recorded exhaustive interval is the cycle-1 audit of every
integer from 2 through 100,000. Later cycles did not produce a larger
complete interval certificate. This describes the recorded audit, not a
claim that our results say nothing about larger integers or that every
possible consequence of the existing certificates has been exhausted.

## 1. First descent and convergence are different pointwise claims

For the shortcut map C, a first-descent certificate at n>1 proves

\[
\exists k>0:\quad C^k(n)<n.
\]

It does not, by itself, prove that this particular n eventually reaches
1. The smaller endpoint could hypothetically have a nonterminating
orbit. A divergent orbit can have an initial descent.

The missing implication becomes valid when all smaller obligations
are also closed. If every n with 2<=n<=B has first descent, strong
induction proves that every positive n<=B reaches 1: its certificate
reaches some y<n, and the induction hypothesis applies to y.

For unrestricted coverage the same induction would prove Collatz if
every positive n>1 had first descent. Our current selectors return
explicit gaps and do not establish this universal premise.

This distinction is already stated in
[the hierarchy's relative-completeness report](collatz_ordinal/recursive_dependencies/REPORT.md)
and [the original arithmetic proof](collatz_ordinal/arithmetic/RESULTS.md).

## 2. A precise minimum-counterexample consequence

Suppose there is a positive starting value whose orbit never reaches 1.
Let m be the least such start. Then

\[
C^k(m)\ge m\qquad\text{for every }k\ge0.
\]

Otherwise, a reached value y<m would also never reach 1, contradicting
the minimality of m. Therefore m belongs to none of our valid
first-descent classes.

The same argument works if "counterexample" is restricted to an
unbounded/divergent orbit, excluding nontrivial cycles: the tail of an
unbounded orbit remains unbounded. Its least possible starting value
cannot have first descent. It also applies to the minimum value on any
hypothetical nontrivial cycle.

Consequently, our classes supply structural exclusions for a possible
least counterexample at arbitrarily large magnitudes. They do not
exclude every member from being some nonminimal divergent start,
unless convergence of its smaller endpoint is independently established.

For example, the complete class

\[
n\equiv7{,}571{,}451\pmod{2^{24}}
\]

has the certificate

\[
C^{24}(n)=\frac{3^{15}n+40{,}690{,}711}{2^{24}}<n.
\]

Its cutoff is 17, below the least positive class member. Hence no least
counterexample can lie in this class. A uniform convergence theorem for
all of its members does not follow from that one descent theorem.
[Source](collatz_ordinal/connector_tail_arithmetic/RESULTS.md)

The density approximately 9.27940813569e-8 measures a proved subset of
new first-descent acceptance relative to cycle 11. It is not the density
of all proven-convergent starts and is not an upper bound on all
divergent starts.
[Source](collatz_ordinal/connector_tail_density/DENSITY.md)

## 3. What has actually been checked numerically here

The [cycle-1 experiment record](collatz_ordinal/arithmetic/experiment_results.json)
records 99,999 checked inputs, inclusive endpoints 2 and 100,000, and
no unresolved inputs. The maximum first-descent length found was 135
shortcut steps. Together with strong induction, this supplies an
ordinary executable verification of convergence through 100,000.
The interval itself is not claimed to be a Lean-kernel computation.

The separate structural selectors have incomplete coverage even in
that small interval. For example, the current cycle-12 selector returns
a coverage gap at 703 and 927, while both lie inside the earlier
complete numerical audit. A selector gap describes a limitation of its
chosen grammar; it is not evidence of a divergent orbit.

Our lower bounds on minimum hierarchy tiers, necessary tail work, and
the intrinsic height of the arbitrary-reset abstraction concern those
specified constructions. They are not lower bounds on the numerical
size of a Collatz counterexample.

## 4. External numerical context

A conservative published benchmark is David Barina's 2025 verification
of every positive n<2^71, approximately 2.36e21. We have not reproduced
that computation, and our local interval is far smaller.
[Barina, The Journal of Supercomputing 81, 810 (2025)](https://doi.org/10.1007/s11227-025-07337-0)

That article also describes dyadic residue-class first-descent sieves
(section 3.3). Our new classes have not been benchmarked against those
existing sieves. We therefore do not claim a novel exclusion or a speed
advantage over published computational methods merely from the new
selector coverage.

This published benchmark is not presented as the latest live record.
At lookup, Barina's indexed project page reported verification below
2075*2^60, approximately 2.39e21.
[Project status](https://pcbarina.fit.vutbr.cz/)

A separate project report dated 5 December 2026 describes a completed
first-pass path-record search through 1.5*2^72, approximately 7.08e21,
while stating that its independent second pass is incomplete. This
is a reported search range, not a result independently verified here
or a peer-reviewed convergence bound adopted by this project.
[Robert Goransson's project report](https://collatz.talonsystems.no/)

None of these external computations is attributed to our work.

## 5. What would turn the framework into a numerical bound improvement?

Start from a precisely documented verified interval 1<=n<=B.
Produce a complete coverage certificate for every integer

\[
B<n\le B'
\]

with no unresolved gaps. A certificate may reach any smaller input,
rather than immediately reaching below B; strong induction closes
the entire interval when all intermediate inputs are accounted for.

A suitable implementation would combine dyadic-class certificates
with independently bounded computation for remaining inputs, record
which intervals are covered, and check that their union has no holes.
All residue guards, cutoffs, overflow/precision conditions, and stopped
execution conventions must be checked.

Before investing in a record-scale computation, measure whether our
families eliminate any candidates left by a standard published sieve,
and whether their recognition cost is worthwhile. Those comparisons
and a complete frontier interval verifier have not yet been completed.
