# The problem, the project, and how to read this guide

## The mathematical question

Start with a positive integer. If it is even, divide it by two. If it
is odd, multiply it by three and add one. The Collatz conjecture says
that repeated application eventually reaches one, from every positive
starting integer. After reaching one, the ordinary map repeats
$1,4,2,1$.

This project usually combines the odd operation with its immediately
forced division by two. Its **shortcut Collatz map** is

$$
T(n)=
\begin{cases}
n/2,&n\ \text{even},\\
(3n+1)/2,&n\ \text{odd}.
\end{cases}
$$

The conjecture is equivalent to

$$
\forall n\in\mathbb Z_{>0}\quad
\exists t\in\mathbb Z_{\ge0}\quad T^t(n)=1.
$$

For this convention, the terminal cycle is $1,2,1$. For example,

$$
3\longmapsto5\longmapsto8\longmapsto4
\longmapsto2\longmapsto1.
$$

The early values exceed the start. A proof cannot require the integer
to decrease at every individual step. It must explain why increases
cannot prevent eventual success, or replace the integer by another
quantity that decreases at appropriate checkpoints.

A positive orbit which does not reach one either eventually repeats
in a different positive cycle or never repeats. In the second case it
eventually exceeds every fixed bound: only finitely many positive
integers lie below that bound, and revisiting one would make the future
periodic. These are the two kinds of hypothetical counterexample that
a universal proof must exclude.

The project has not proved that universal conclusion. It has proved
many exact implications, infinite reduction families, exclusions of
specified candidate families, and limitations of proposed methods.
The guide makes those achievements usable without concealing the
remaining quantifiers.

## Why this is a research guide rather than a chronological report

The repository grew through several related programs. Early work
studied well-founded certificate construction, ordinary and ordinal
call ranks, named arithmetic families and formally checked interfaces.
Later work developed rational coverage, actual parity selection,
Mersenne source arithmetic, conditional endpoint exclusion and
Diophantine approximation. The latest main direction seeks smaller
mergers inside a set known to meet every possible counterexample.

Chronology is important for provenance, but it is a poor first
explanation of the mathematics. This guide starts with the common
language, explains the proof routes and their external foundations,
then develops the current sufficient-set program and the older
arithmetic program. It finishes with density and symbolic methods,
a complete repository map, and a concrete resumption protocol.

This edition follows the [605-page report](../research_report/collatz_ordinal_report.pdf). Read Chapters 4–6 here for the examples and choices of comparison. Parts VIII–XIII of the report give detailed arguments and finite certificates. [Publication details](PUBLICATION.md) identify the research and report snapshots separately.

| Question | Guide results | Report sections |
|---|---|---|
| Can a smaller start win while every recorded value grows? | S51–S54 | 86–87 |
| What is the exact exponential rate for distinct images? | D22–D23, §3.14 | 88–89 |
| Which growing steps can be skipped? | S43–S44 | 79 |
| How can an interval be checked in Lean? | S45–S46, §3.10 | 80–81 |
| How do I compute a first return to the sufficient set? | S1, S30 | 64 |
| How sparse can the landing set be? | S31–S33, D16 | 65–66, 74–76 |
| What do earlier results say? | Chapter 3, D14 | 67–69 |
| Which actual sources have smaller partners? | S34–S37 | 70–71 and §4.24 of this guide |
| How do past and future constraints interact? | D15 | 72–73 |
| How many starts reach a target, and how soon? | D17–D18 | 77–78 |
| Which prefixes could survive, and for how long? | S24–S26 | 52–56 |
| Can we choose a smaller member of the same set? | S27–S29 | 60 |
| Does a different ascent length help? | E24–E26, D11 | 57–59 |
| What holds for an individual exceptional input? | E27–E29 | 62–63 |
| Why do the affine starts usually meet? | D10 | 58 |
| What controls parity beyond the free digits? | D12–D13 | 61 |

“Complete” has two meanings in this guide. The tutorial gives a
coherent account of every project strand and the principal theorems
needed to work on it. The accompanying source and result catalogues
make every baseline file outside the guide and every compiled result statement
recoverable, including details and historical proofs too specialized
to repeat in the main narrative. The guide does not claim a new
independent verification of every inherited proof.

## Three proof routes, and their different obligations

### Descent and merger induction

If every $n>1$ eventually reaches a positive integer smaller than
$n$, strong induction proves the conjecture. One can replace forward
descent by a **merger** with a smaller source: if the trajectories of
$n$ and a smaller already solved $m$ meet, they have the same future.

The current project uses the restricted domain

$$
S=\{n>0:n\equiv20\pmod{27}\}.
$$

A published theorem of Monks and coauthors proves that every divergent
positive orbit and every nontrivial positive cycle visits this set.
Thus it suffices to prove convergence within $S$. Each induction
step must reach a solved input or merge with a smaller input whose
convergence is available in the chosen induction. A smaller
integer outside $S$ does not automatically have that property.
Chapter 4 states the exact bridge and certificate contract.

The advantage is a global objective with explicit arithmetic
witnesses. The missing theorem is an ordered cover of every remaining
source. Having infinitely many successful families is compatible with
leaving infinitely many inputs unsolved.

### Actual-source arithmetic and coefficient crossing

Let $t\in\mathbb Z_{\ge0}$ and let
$W=(w_0,\ldots,w_{t-1})\in\{0,1\}^t$ be a binary parity word
(with the empty tuple when $t=0$). Define its odd count by

$$
s(W)=\sum_{j=0}^{t-1}w_j.
$$

The branch composition associated with $W$ is an affine map

$$
T_W(z)=\frac{3^{s(W)}z+B_W}{2^t}
$$

for a uniquely determined integer $B_W\ge0$. If $W$ is the parity
word followed by a positive integer $n$ through the first $t$ shortcut
steps, then $T^t(n)=T_W(n)$. The coefficient $3^{s(W)}/2^t$ decreases
when enough even steps occur. The nonnegative offset $B_W/2^t$ must
also be controlled before coefficient contraction implies descent of
the integer itself. Chapter 2 defines $T_W$ and proves this formula.

The older Mersenne program fixes particular enormous integers and
tries to prove that their **actual** parity words acquire enough
contraction. It derives carry identities, source congruences,
height restrictions, interval exclusions and sufficient charge
bounds. The required step is to show that the actual prescribed
source meets one of those sufficient conditions. Chapter 5 explains
the exact interfaces and the wider crossing budget now available.

The advantage is pointwise arithmetic tied to a real integer. Its
additional global limitation is that the Mersenne family has no
coverage theorem comparable to the sufficient-set bridge. Even
descent for every member would need closure or a further transfer
before implying Collatz.

### Statistical and structural control

Parity coding gives exact finite distributions over complete residue
classes. Published almost-all theorems go much further, but they allow
exceptions. A prescribed sparse family, or samples whose modulus grows with the
scale, can lie inside ambient exceptional sets. Theorem D13 gives a **relative** estimate within the specified long-ascent sample.

Symbolic and rational methods pursue a different kind of control:
perhaps a surviving parity word must be too simple, too repetitive,
too arithmetically compressed, or inconsistent with an actual
positive integer. The repository proves several conditional
criteria and several obstructions to overly simple rank templates.
A successful structural argument still needs a theorem forcing every
relevant surviving trajectory into its controlled class.

These routes can support one another. They do not combine merely
because they use the same orbit notation. Every transfer must retain
the source, clock, original target, domain and hypotheses.

## Reading routes

A new researcher should read the shared language in Chapter 2 and
the literature map in Chapter 3 before selecting a technical chapter.

- **To work on the current main goal:** read Chapter 4, then the
  guarded-resolver discussion in Chapter 7 and the next-task contract
  in Chapter 9.
- **To investigate a pointwise arithmetic contradiction:** read
  Chapter 5 in order. The exact actual-source contract comes before
  the carry and lattice criteria.
- **To understand the relative descent result:** read Chapter 6,
  especially the distinction between free digits, ambient transfer
  and the proved sample-specific parity bound.
- **To investigate automated proof or ordinals:** read Chapter 7
  together with the formal-scope records in the catalogue. Identify
  which relation is being ranked before choosing a codomain.
- **To recover a forgotten result or implementation:** use Chapter 8,
  the full result catalogue, and the machine-readable source manifest.
  Historical links retain their original dates and scope.

The chapters use stable local labels such as Theorem S1 and Theorem
E1 so an agent can identify a statement without relying on a PDF page
number. The inherited result index retains the original LaTeX labels.

## Reading proof-status labels correctly

A **classical theorem** is an external mathematical result, cited to
a primary paper or author-hosted manuscript. Its use here is limited
to the stated hypotheses. A **project theorem** is established by the
project's recorded ordinary proof. An elementary proof may be repeated
in the guide; a longer proof is explicitly identified as an outline
and linked to its complete source.

A **proved conditional implication** has a proof of
$P\Rightarrow Q$, while the actual trajectory's satisfaction of $P$
may remain unknown. It is appropriate to state that implication as
a theorem. It is inappropriate to report $Q$ as established for the
source without proving $P$.

An **open target** is the next statement sought, not a theorem.
A **finite experiment** has a precisely bounded domain and can
confirm formulas, falsify a candidate or certify its finite cases.
It does not prove an unbounded assertion. A **reconstructed or
attributed result** is distinguished from a published theorem; its
dependency is the recovered proof and recorded audit, not the
authority of an informal announcement.

Formal verification has a further scope. A Lean theorem may establish
soundness of an interface, a rank of a dependency relation, or a
conditional bridge while leaving selector success unproved.
Hash preservation of a formal file is different from replaying
Lean. The source catalogue and final chapter retain these distinctions.

## The central discipline: keep the original obligation visible

At a source $x$, a search state should record:

1. The exact allowed values of $x$, including every congruence and
   parameter bound.
2. The original comparison target and the domain in which smaller
   obligations are already solved.
3. The actual forward word or the conditions guaranteeing it.
4. The current meeting point, inverse word and remaining source
   alternatives.
5. The theorem that closes the state, or the well-founded reason
   that progress through unresolved states must finish.

An expanding block can end without producing descent. A residue
class can be nonempty without containing a universal counterexample.
An inverse path can be integral without yielding a smaller member
of the induction domain. A search routine can halt while reporting
an unresolved case. Each of these facts has occurred as a useful
diagnostic in this project.

The purpose of the guide is to make those distinctions operational,
so the next researcher can spend effort on a missing mathematical
implication rather than recreate a certificate already available.
