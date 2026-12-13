---
title: "Collatz: A Research Guide and Continuation Handbook"
subtitle: "Foundations, conditional theorems, literature, and the complete project record"
author: "Collatz Research Project"
date: "13 December 2026"
lang: en
---

**Collatz remains unproved.** This guide distinguishes established results, implications with open premises, and finite evidence.

**13 December edition.** Start at §§4.39–4.40 for ordered marks and finite ordinal degree. See §§3.16 and 6.24 for related work and typical trajectories. Report Part XIV gives the proofs. The earlier finite horizon and mergers are in §§4.36–4.38.[^guide-source-snapshot]

[^guide-source-snapshot]: The guide catalogues the report checkpoint at `fd7a73bc099b11c8e57a134a18887daa99a6d1e4`.

## Reading map

1. [The problem, the project, and how to read this guide](#1-the-problem-the-project-and-how-to-read-this-guide)
2. [Shared language and elementary proof tools](#2-shared-language-and-elementary-proof-tools)
3. [Literature: what each technique supplies](#3-literature-what-each-technique-supplies)
4. [Smaller-source mergers on a sufficient set](#4-smaller-source-mergers-on-a-sufficient-set)
5. [The Mersenne, endpoint, and arithmetic program](#5-the-mersenne-endpoint-and-arithmetic-program)
6. [Density, first passage, and information about a prescribed source](#6-density-first-passage-and-information-about-a-prescribed-source)
7. [Symbolic trajectories, rational generators, and termination certificates](#7-symbolic-trajectories-rational-generators-and-termination-certificates)
8. [The project record: families, experiments, and verification](#8-the-project-record-families-experiments-and-verification)
9. [Resuming the research](#9-resuming-the-research)
10. [Complete component register](#10-complete-component-register)
11. [Report result register](#11-report-result-register)
12. [Bibliography and external-source provenance](#12-bibliography-and-external-source-provenance)

# 1. The problem, the project, and how to read this guide

## 1.1. The mathematical question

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

## 1.2. Why this is a research guide rather than a chronological report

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

This edition follows the [609-page report](../research_report/collatz_ordinal_report.pdf). Read Chapters 4–6 here for the examples and choices of comparison. Parts VIII–XIV of the report give detailed arguments and finite certificates. [Publication details](PUBLICATION.md) identify the research and report snapshots separately.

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

## 1.3. Three proof routes, and their different obligations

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

## 1.4. Reading routes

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

## 1.5. Reading proof-status labels correctly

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

## 1.6. The central discipline: keep the original obligation visible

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

# 2. Shared language and elementary proof tools

## 2.1. Maps, clocks, and stopping times

For $n\in\mathbb Z_{>0}$ define the ordinary Collatz map

$$
C(n)=
\begin{cases}
n/2,&n\text{ even},\\
3n+1,&n\text{ odd}.
\end{cases}
$$

Write $T$ for the shortcut map defined in Chapter 1. The maps $C$ and
$T$ have the same positive convergence question, but different time
counts. One odd shortcut step replaces an odd $C$ step followed by its
forced even step.

For each positive odd integer $u$, define the **odd accelerated map**
$A$ and its division count $a$ by

$$
a(u)=v_2(3u+1),\qquad
A(u)=\frac{3u+1}{2^{a(u)}}.
$$

Then $a(u)\ge1$ and $A(u)$ is odd. Fix a positive odd starting value
$u_0$. For every $i\in\mathbb Z_{\ge0}$ define

$$
u_{i+1}=A(u_i),\qquad a_i=a(u_i),
$$

and for every $j\in\mathbb Z_{\ge0}$ define the cumulative shortcut
count

$$
S_0=0,\qquad S_j=\sum_{i=0}^{j-1}a_i\quad(j\ge1).
$$

Then $u_j=T^{S_j}(u_0)$. The $i$th accelerated step takes $a_i$
shortcut steps and $a_i+1$ ordinary $C$ steps. Statements about
“time” are ambiguous unless the convention is retained.

For each $n\in\mathbb Z_{>0}$ define the shortcut total stopping time
$\tau(n)$ and first descent time $\sigma(n)$ by

$$
\tau(n)=\min\{t\in\mathbb Z_{\ge0}:T^t(n)=1\},
\qquad
\sigma(n)=\min\{t\in\mathbb Z_{\ge1}:T^t(n)<n\},
$$

with value $\infty$ if the relevant set is empty. In the example from
Chapter 1, $\tau(3)=5$ and $\sigma(3)=4$.

For $n\in\mathbb Z_{>0}$ and $t\in\mathbb Z_{\ge0}$, let $O_t(n)$
denote the number of odd values among
$n,T(n),\ldots,T^{t-1}(n)$; by convention $O_0(n)=0$. For each
$n\in\mathbb Z_{>0}$ define the first **coefficient crossing** by

$$
\omega(n)=\min\{t\in\mathbb Z_{\ge1}:3^{O_t(n)}<2^t\},
$$

again with value $\infty$ if the set is empty.

Crossing concerns the multiplicative part of the affine formula.
The additive part still has to be paid. The report's broad crossing
theorem gives an effective range in which the two notions coincide;
Chapter 5 states it precisely.

**Theorem F1 (elementary; the global descent criterion).**
The Collatz conjecture is equivalent to $\sigma(n)<\infty$ for
every integer $n>1$.

**Proof.** If all orbits reach one, each $n>1$ eventually reaches
the smaller value one. Conversely, assume finite descent for every
$n>1$ and use strong induction. The base $n=1$ is solved. For
$n>1$, choose a positive iterate $m<n$. By the induction hypothesis
$m$ reaches one, and hence so does $n$. This proves the universal
statement. $\square$

The theorem is an exact interface. It does not itself make the
descent hypothesis easier than Collatz.

## 2.2. Valuations, residues, and height

For a prime $p$ and a nonzero integer $a$, let $v_p(a)$ denote the
exponent of $p$ in the prime factorization of $a$. For nonzero integers
$a,b$, extend the notation to the nonzero rational number $a/b$ by

$$
v_p(a/b)=v_p(a)-v_p(b).
$$

When zero is included, set $v_p(0)=+\infty$. For
$n\in\mathbb Z_{>0}$, define its **odd part** by
$n/2^{v_2(n)}$. Its bit length is
$1+\lfloor\log_2 n\rfloor$. Thus $2^L-1$ has bit length $L$,
whereas an integer in $[2^b,2^{b+1})$ has bit length $b+1$.
The density chapter's $b$ is a dyadic scale exponent.

For a prime $p$, the ring $\mathbb Z_{(p)}$ consists of rationals
whose reduced denominator is not divisible by $p$. For
$r,s\in\mathbb Z_{(p)}$ and $m\in\mathbb Z_{\ge0}$, define

$$
r\equiv s\pmod{p^m}
\quad\Longleftrightarrow\quad
v_p(r-s)\ge m,
$$

with the convention $v_p(0)=+\infty$ from above.
For example, a rational with denominator a power of two has a
well-defined residue modulo every power of three. It need not be
an ordinary integer. This is the setting for the formal centers
$F^c(20)$ in Chapter 4.

For a reduced rational $a/b$ with $b>0$, a common multiplicative
height is $\max(|a|,b)$. A logarithmic or bit height takes its
logarithm. The inherited papers use both. A theorem involving a
height bound must specify which one it uses; exponentiating a
bit-height estimate changes its meaning substantially. Chapter 5
repeats the local conventions for each approximation interface.

Two congruences may be combined only after their compatibility is
checked. In particular, a binary parity cylinder and a modulus
$3^N$ condition are independent because their moduli are coprime.
This is an application of the Chinese remainder theorem, not an
independence assumption about a fixed integer's future.

## 2.3. Finite words and their exact affine maps

Fix an integer $t\ge0$ and a binary word
$W=(w_0,\ldots,w_{t-1})\in\{0,1\}^t$; for $t=0$, $W$ is the empty
word. The index $j$ records shortcut time, so the letters are listed
in chronological order. Define the **odd count** of $W$ by

$$
s(W)=\sum_{j=0}^{t-1}w_j.
$$

For $n\in\mathbb Z_{>0}$, say that $W$ is **actual at $n$** if

$$
w_j\equiv T^j(n)\pmod2
\quad\text{for every }j\in\{0,\ldots,t-1\}.
$$

Define rational branch maps on $\mathbb Q$ by
$T_0(z)=z/2$ and $T_1(z)=(3z+1)/2$. The **formal map associated with
$W$** is the ordered composition

$$
T_W=T_{w_{t-1}}\circ\cdots\circ T_{w_0},
$$

with $T_W$ equal to the identity when $t=0$. This definition is
formal: it makes sense before $W$ has been shown to be actual at any
integer source.

**Theorem F2 (elementary; affine word formula).**
Let $t\ge0$ and $W\in\{0,1\}^t$. Put $s=s(W)$. There is a unique
integer $B_W\ge0$ such that

$$
T_W(z)=\frac{A_Wz+B_W}{D_W},
\qquad A_W=3^s,\quad D_W=2^t.
$$

Starting with $(A,B,D)=(1,0,1)$, appending zero gives
$(A,B,2D)$ and appending one gives $(3A,3B+D,2D)$.
If the one positions are $d_1<\cdots<d_s$, numbered from zero,
then

$$
B_W=\sum_{i=1}^s 2^{d_i}3^{s-i}.
$$

**Proof.** The two recurrences follow by applying the corresponding
branch to $(Az+B)/D$. At an odd position $d_i$, the new numerator
term is $2^{d_i}$; each subsequent odd branch multiplies it by
three, giving the sum. The empty word starts the induction.
$\square$

Examples are

$$
T_{101}(z)=\frac{9z+7}{8},
\qquad
T_{111100}(z)=\frac{81z+65}{64},
\qquad
T_{0000}(z)=\frac z{16}.
$$

Word order is not interchangeable. The odd count determines $A_W$,
but the positions determine $B_W$. Much of the project's arithmetic
concerns exactly the information lost by retaining the count alone.

For the odd-accelerated sequence $(u_j)_{j\ge0}$ and cumulative
counts $(S_j)_{j\ge0}$ defined above, define integers $(\beta_j)_{j\ge0}$
recursively by

$$
\beta_0=0,\qquad
\beta_{j+1}=3\beta_j+2^{S_j}\quad(j\ge0).
$$

Then, for every $j\ge0$,

$$
u_j=\frac{3^j u_0+\beta_j}{2^{S_j}}.
$$

Later chapters also use a shifted source carry $C_j$ with initial
value 13. That $C_j$ is not this zero-initialized whole-orbit
intercept; its source and normalization are different.

## 2.4. Terminal integrality certifies the entire parity prefix

It is possible to test actualness without replaying every branch.

**Theorem F3 (elementary; exact parity cylinder).**
Let $t\ge0$, let $W\in\{0,1\}^t$, and let $n\in\mathbb Z_{>0}$.
Then $W$ is actual at $n$ if and only if

$$
A_Wn+B_W\equiv0\pmod{D_W}.
$$

Equivalently,

$$
n\equiv-B_W A_W^{-1}\pmod{2^t}.
$$

Consequently each word of length $t$ occurs on exactly one residue
class modulo $2^t$, and the $2^t$ words give a permutation of the
$2^t$ source residues.

**Proof.** Actual iteration gives an integral endpoint. For the
converse, split $W$ after a prefix $P$ of length $j$, with remaining
suffix $Q$. Its terminal numerator is

$$
A_Q(A_Pn+B_P)+2^j B_Q.
$$

Divisibility by $2^t$ implies divisibility of $A_Pn+B_P$ by $2^j$,
because $A_Q$ is odd. Thus every intermediate formal state is an
integer. Integrality of the next branch $z/2$ requires $z$ even,
and integrality of $(3z+1)/2$ requires $z$ odd. All branch guards
therefore hold.

The coefficient $A_W$ is odd and invertible modulo $2^t$, giving
one residue for each word. Every integer has exactly one actual
prefix, so these classes are disjoint and exhaustive. $\square$

**Corollary F4 (elementary; finite realization with odd congruences).**
Fix an odd positive modulus $M$ and a residue $a\bmod M$.
Every finite parity word $W$ occurs on one infinite positive
arithmetic progression satisfying $n\equiv a\pmod M$.
Its modulus is $M2^{|W|}$.

**Proof.** Apply the Chinese remainder theorem to the two coprime
moduli, then add positive multiples of their product. $\square$

This corollary is powerful but easy to misuse. It says that every
finite continuation is possible for **some** source. It does not
allow one already chosen source to choose its continuation. Nor
does it say that a compatible infinite collection has an ordinary
positive integer representative.

## 2.5. Descent as an exact affine inequality

Let $n\in\mathbb Z_{>0}$ and let $W\in\{0,1\}^t$ be actual at $n$.
Write $(A,B,D)=(A_W,B_W,D_W)$. Then

$$
T_W(n)<n
\quad\Longleftrightarrow\quad
(D-A)n>B.
$$

Thus $A<D$ is necessary for strict descent, and for a fixed such
word it is enough to take $n>B/(D-A)$. This proves a whole
progression after any finite exceptional range has been checked.

Put $\kappa=\log_2 3$. For $n\in\mathbb Z_{>0}$ and
$t\in\mathbb Z_{\ge0}$, define the **coefficient deficit**

$$
\Delta_t(n)=t-\kappa O_t(n).
$$

The multiplicative coefficient of the actual length-$t$ affine word
is $2^{-\Delta_t(n)}$. A positive deficit $\Delta_t(n)$ means
multiplicative contraction. It does not alone bound the normalized
offset, which depends on the order of the odd positions.

For every $n\in\mathbb Z_{>0}$ and $t\in\mathbb Z_{\ge0}$, the exact
product identity along the first $t$ shortcut steps is

$$
\log_2\frac{T^t(n)}n
=
\kappa O_t(n)-t+
\sum_{\substack{0\le j<t\\T^j(n)\text{ odd}}}
\log_2\left(1+\frac1{3T^j(n)}\right).
$$

It follows simply by multiplying the ratio at each step. It is
especially useful under a no-descent hypothesis: if every retained
state is at least a specified threshold, every additive correction
has a uniform upper bound. The density and least-counterexample
criteria later in the guide use this observation.

## 2.6. Mergers and the original target

For positive integers $x,y\in\mathbb Z_{>0}$, say that $x$ and $y$
**merge** if there exist $u,v\in\mathbb Z_{\ge0}$ such that

$$
T^u(x)=T^v(y).
$$

They then have the same
eventual behavior. The relation is symmetric and transitive:
after a shared state the future is deterministic, and two meetings
through a third trajectory can be aligned at its later meeting
time.

There are three useful special cases:

- A **forward reduction** has $v=0$: an actual iterate of $x$ is
  the smaller source $y$.
- A **direct ancestor reduction** has $u=0$: the smaller source
  $y$ reaches $x$.
- A **genuine two-arm merger** uses positive lengths on both
  arms.

For example,

$$
T^4(128)=8=T^3(20),
$$

so 128 merges with 20 even though the displayed forward segment
from 128 does not visit 20. A certificate needs actual words on
both arms, positive integer endpoints and a valid ordering
$y<x$ in the intended induction domain.

Suppose a source $x$ has first grown to $z>x$. A search finding
$y<z$ is insufficient: the obligation is still $y<x$. Losing
that original threshold is one of the most common false
simplifications of a merger argument.

The same issue applies to a restricted family. Descent of every
member of $\{N_r\}$ below itself need not prove convergence of
that family if the smaller endpoints leave it and have not
otherwise been solved. Strong induction on **all** integers can
use all smaller targets, but only if the reduction statement has
been proved for all integers. Chapter 4 explains how a sufficient
induction domain avoids this ambiguity.

## 2.7. Inverse words

The inverse operations are

$$
E(z)=2z,\qquad O(z)=\frac{2z-1}{3}.
$$

On positive integers, $E$ is always an actual even predecessor.
The odd predecessor $O$ is valid precisely when $z\equiv2\pmod3$;
its value is then a positive odd integer. Inverse words are
written in the chronological order in which they are applied
backward from the meeting point. Reversing that order gives
the corresponding forward word.

Fix an integer $d\ge0$ and a word
$J=(J_0,\ldots,J_{d-1})\in\{E,O\}^d$, listed in the order in which the
inverse operations are applied from the meeting point. Let $k(J)$ be
the number of letters equal to $O$, and define
$J(z)=J_{d-1}\circ\cdots\circ J_0(z)$, with the identity map for
$d=0$. Then there is a unique integer $C_J\ge0$ such that

$$
J(z)=\frac{2^d z-C_J}{3^{k(J)}}.
$$

Appending $E$ doubles $C_J$. Appending $O$ when the current word has
$k$ odd inversions changes the intercept to $2C_J+3^k$ and increases
the odd-inversion count to $k+1$.

**Theorem F5 (elementary; terminal inverse integrality).**
Let $J$ be a finite inverse word as above and let
$z\in\mathbb Z_{>0}$. If $J(z)$ is an integer,
every intermediate inverse state is an integer, every inverse
guard holds, and $J(z)$ is a positive actual ancestor of $z$.

**Proof.** Every intermediate formal denominator is a power of
three. If one state has negative 3-adic valuation, multiplication
by two preserves that negative valuation. Applying $O$ decreases
it by one: when $v_3(s)<0$, one has
$v_3(2s-1)=v_3(s)$. Integrality could never recover. Thus an
integral terminal state forces all intermediate states to be
integral.

Starting from a positive integer, an integral $O$ step has input
at least two and output at least one, and its output is odd.
An $E$ step has positive even output. These are exactly the
forward guards in reverse order. $\square$

The theorem validates a supplied word. It says nothing about
how to find a word that is small enough, belongs to $S$, or
exists uniformly over a source family.

## 2.8. Dyadic completion and the ordinary-integer distinction

A 2-adic integer can be described by one compatible residue
modulo $2^t$ for every $t$. Compatibility means that the residue
at precision $t+1$ reduces to the one at precision $t$. Its
binary expansion can continue indefinitely to higher powers
of two.

Ordinary nonnegative integers form only a special subset:
their binary expansions eventually have zero high digits.
Negative integers and many nonintegral rationals with odd
denominator also define 2-adic integers.

By Theorem F3, every infinite parity word determines a unique
2-adic starting point. If its one positions are
$d_1<d_2<\cdots$, the point is

$$
n=-\sum_{i\ge1}\frac{2^{d_i}}{3^i}
\qquad\text{in }\mathbb Z_2.
$$

To see the formula, invert the finite affine identity:

$$
n=\frac{2^t T^t(n)}{3^{O_t}}
-\sum_{i=1}^{O_t}\frac{2^{d_i}}{3^i}.
$$

The first term tends to zero 2-adically as $t$ grows. This is
the inverse parity coding studied by Bernstein and Lagarias;
the rational and symbolic chapter gives its more delicate
implications.

For the all-odd word, the sum gives $n=-1$. Every finite
all-odd prefix also occurs at positive integers, such as
$2^h-1$ for a prefix of length $h$. These facts are consistent:
the fixed positive sources change as the required prefix grows.

For the repeated word $111100$, the affine fixed point is
$-65/17$, and

$$
(111100)^h\text{ actual at }n
\quad\Longleftrightarrow\quad
2^{6h}\mid17n+65.
$$

A fixed positive integer cannot satisfy this divisibility for
all $h$. Allowing the word to exit and switch to another
pattern creates a new problem: the finite countdown for one
center can reset at the next. This distinction runs through
the later symbolic and endpoint work.

## 2.9. Finite arithmetic, semidecision, and uniform coverage

For a fixed pair of words, merger existence is an exact
linear Diophantine problem with congruence and inequality
constraints. Chapter 4 supplies its complete compiler.

If all finite word pairs are enumerated, a valid certificate
will eventually be found **when one exists**. This is a
semidecision procedure. Failure of every search up to some
budget proves only failure within that budget.

Uniform coverage can be established by a finite exhaustive
partition whose leaves all close, by an induction over
unbounded families, or by a complete residual transition
system whose unresolved paths are well founded. It can also
be established by proving that any infinite unresolved
branch fails to represent a positive integer, provided all
the relevant branches are accounted for.

A density-one cover does not imply a complete cover. A
well-founded recursion that is allowed to return “unresolved”
does not imply successful certificate construction. A finite
quotient graph can admit paths that have no positive-integer
realization. These are mathematical differences, not
implementation details.

Core sources for this chapter are the report's
[dyadic foundations](../research_report/sections/background_dyadic.tex),
[guarded descent](../research_report/sections/guarded_descent.tex),
[arithmetic reductions](../research_report/sections/arithmetic_reductions.tex),
and the later
[generalized certificate proof](../research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md).
For the classical conjugacy, see
[Bernstein and Lagarias](https://websites.umich.edu/lagarias/doc/bernstein.pdf).

# 3. Literature: what each technique supplies

## 3.1. How to use this survey

The literature is organized around proof obligations, rather than around a chronological list of papers. For each method, ask which domain it controls, whether its quantifier is pointwise or statistical, whether its parameters are fixed or growing, and what would transfer its conclusion to the present source. Those four questions prevent most of the misleading shortcuts encountered during this project.

Primary papers, author manuscripts and publisher records were checked for this guide on 9 December 2026. This was a targeted survey, not a claim to have independently verified every proof in the literature. The complete inherited bibliography is retained in the bibliography appendix and in [references.bib](references.bib); additional references are marked there. The report's bibliography includes recent author-posted and AI-assisted research notes. Their presence is a record of provenance, not an endorsement or a substitute for a recovered proof.

On 12 December we added [nine reading notes](../research_directions/related-work-notes-2026-12-12/README.md). The links below lead to proofs, version comparisons and reproducible calculations. In particular, the shrinking phase target, the counterexamples to universal bit balance and the estimates restricted to our landing class are deductions for this project. We distinguish them from the claims in the papers.

Lagarias's [1985 survey](https://doi.org/10.1080/00029890.1985.11971528), [annotated bibliographies](https://websites.umich.edu/lagarias/3x%2B1.html), and [overview](https://arxiv.org/abs/2111.02635) remain useful entry points. The overview uploaded in 2021 describes the state of the subject as of 2010; its upload date should not be read as a date of comprehensive revision. For this project the useful historical sequence is: parity cylinders and stopping times; inverse trees and sufficient sets; rational coding and Diophantine restrictions; density and affine probability; and machine-checkable termination certificates.

## 3.2. Parity coding, stopping time and the least representative

Terras's [1976 paper](https://doi.org/10.4064/aa-30-3-241-252) and Everett's [1977 paper](https://doi.org/10.1016/0001-8708(77)90087-1) are the classical sources behind finite parity coding and density-one finite stopping time. A finite parity word specifies one residue class modulo a power of two. Counting words therefore counts integers uniformly over complete binary residue systems. Chapter 2 proves the coding identity directly; Chapter 6 explains the density deduction and the restricted range over which a prescribed initial ascent still leaves free binary digits.

These results make a large finite search intelligible. They also explain why a very small exceptional set can be persistent: the least positive representative of a cylinder can be small relative to the affine offset even when all sufficiently large representatives descend.

Lagarias's 1985 Theorem E makes that distinction particularly sharp at a first coefficient crossing. Under its length hypothesis, the possible failure is confined to the least positive representative of the associated cylinder. The [project's detailed audit](../research_directions/related-work-dyadic-holomorphic-2026-12-08/LAGARIAS_1985.md) verifies that the selected Mersenne source is exactly that representative whenever its first crossing exists. The theorem therefore identifies the exceptional location that the project must control. It does not remove it.

This is a recurring transfer issue. A theorem of the form “all sufficiently large integers in each cylinder” can be correct and powerful while leaving one prescribed integer in every changing cylinder unresolved. The threshold, modulus and source must be compared in the same statement.

## 3.3. Sufficient sets and an induction domain with global relevance

Kenneth Monks's [2006 sufficient-set paper](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf) proves that every nonconstant arithmetic progression of positive integers is sufficient in a merger sense: every positive source has an orbit meeting an orbit from the progression. That is a global bridge, but not a decreasing induction rule inside the progression.

Monks, Monks, Monks and Monks, [Theorem 6.4](https://arxiv.org/pdf/1204.3904v2), prove the stronger specific fact used here: every divergent positive orbit and every nontrivial positive cycle visits

$$
S=\{x>0:x\equiv20\pmod{27}\}.
$$

Chapter 4 states the exact implication and supplies an elementary reconstruction of the relevant modular argument. The subsequent smaller-$S$ merger theorem is a project formulation of strong induction using that coverage result. Its open premise is a reduction for every member of $S$.

The practical distinction is visible already at $x=27k+20$. Its smaller predecessor $18k+13$ is outside $S$. A database of such predecessors does not discharge even one restricted induction obligation unless an additional closure argument brings the source back into the proved domain. The useful literature contribution is the coverage theorem; the new work must provide the well-founded reduction.

**Which visits can a row contain?** [Williams](https://arxiv.org/abs/2607.01718v1) writes an odd state as $x+1=\lambda 2^a3^b$ with $\gcd(\lambda,6)=1$. For fixed $\lambda$ and $k=a+b$, an odd step trades one factor of 2 for one of 3. Include the intermediate even states of the ordinary map. An even visit to $S=20+27\mathbb Z_{\ge0}$ requires $\lambda2^k\equiv2\bmod9$, an odd one requires $\lambda2^k\equiv5\bmod9$, and each type has only one possible position. Thus a row contains at most one visit.

The [row calculation](../research_directions/related-work-notes-2026-12-12/04-williams.md) gives an explicit first return on $i\equiv1\bmod4$ and $i\equiv14\bmod16$ for $x=27i+20$. These cover $5/16$ of all indices. Write $z=\lambda3^k-1$ at the end of the odd run and $s=(z/2)\bmod2$. Then $4F(i)+3=\lambda3^{k+s-3}$. More generally, among uniformly sampled starting indices the limiting fraction with $3^j\mid4F(i)+3$ is at least $(69855/69056)2^{-j}$ for fixed $j\ge1$. Successive visits along one orbit need a separate argument. The [companion note](../research_directions/related-work-notes-2026-12-12/04-crowns.md) checks the prime and waiting-time claims.

## 3.4. Inverse trees, regular languages and complete certificates

Three sources give complementary tools.

**Stérin, [Binary expression of ancestors in the Collatz graph](https://arxiv.org/pdf/1907.00775v4).** For a fixed integer descendant and exactly $k$ odd steps, with arbitrary even steps, the binary expansions of its ancestors have a finite regular representation. This suggests symbolic operations on inverse words instead of a fixed depth-first enumeration. The number of odd inversions remains a parameter; a regular representation at each fixed budget is not a uniform bound on the budget. The guide uses this as an implementation lead, not as an implemented or terminating global solver.

**Exact counts and first passage.** [Monks et al., Theorem 4.1](https://arxiv.org/pdf/1204.3904v2#page=7) bound the odd inverse moves needed to reach a progression. Wirsching studies ancestor counts at fixed odd and even lengths ([Lagarias, entries 184 and 186](https://arxiv.org/pdf/math/0309224#page=69)). [Daudin and Pierre, Theorem 4](https://arxiv.org/pdf/1801.07678v3) use the discrete logarithm that determines the remaining exponent. [D20](../research_directions/shifted-runs-2026-12-12/COUNTS.md) combines a prescribed starting progression with an exact odd count and **every** sufficiently late first arrival time. The earlier progression theorem already suffices for existence once a whole progression is known. The new refinement controls both clocks. It does not give a lower bound competitive with inverse-tree counts as a function of the size cutoff.

**Applegate and Lagarias, [Lower bounds for the total stopping time of $3x+1$ iterates](https://arxiv.org/pdf/math/0103054).** Complete prefix codes and tree certificates give a rigorous way to account for all branches of a combinatorial construction. Their application establishes infinitely many long stopping trajectories. The transferable design principle is to record a complete cover with checkable leaves. Their theorem does not itself provide smaller-$S$ mergers. A proposed implementation must prove its own leaf semantics and its own coverage.

**Krasikov and Lagarias, [Bounds for the $3x+1$ problem using difference inequalities](https://arxiv.org/pdf/math/0205002).** For a fixed positive target not divisible by three, inverse-tree counting yields at least $X^{0.84}$ ancestors up to $X$, once $X$ is sufficiently large for that target. This is a strong counting theorem. The sufficient-set project instead needs a prescribed moving target to possess an appropriate ancestor below the original source, or a two-arm merger. Uniformity in the target, congruence membership and strict size cannot be supplied by the fixed-target count alone.

**What is counted in the inverse tree?** [Liu](https://arxiv.org/abs/2512.13760v2) claims a lower bound with exponent $0.3227$ for odd starts reaching 1. This is weaker even after allowing for parity. Stripping powers of two from the classical count costs at most $1+\lfloor\log_2 X\rfloor$ inputs per odd part. The [inverse calculation](../research_directions/related-work-notes-2026-12-12/08-liu.md) gives a constant-factor transfer and identifies a failure of uniqueness in Liu's Lemma 3.1. Both exponents 8 and 10 encode the same free digit and give the distinct starts 85 and 341.

Keeping both choices gives something useful at a **specified level**. Start backwards from $1$ through $5$, and then choose each allowed exponent by its positive rank $u$ among the exponents giving an odd predecessor prime to 3. Two choices per six imply $v\le3u+1$. The $\binom{2t}{t}$ rank lists of length $t$ with sum at most $2t$ give distinct starts of exact Syracuse level $t+1$ below or equal to $5(128/3)^t$. For a moving target in $S$, see the uniform consequence of the Krasikov and Lagarias inequalities following D17.

The [sequence-existence supplement](../research_directions/sequence-existence-literature-2026-12-08/README.md) connects these sources to a precise compiler: two fully specified words give exact congruence and interval conditions for a valid merger. Chapter 4 proves its completeness for a fixed pair of words. The remaining research question is how to choose and cover unbounded word families. A finite automaton can compress a search language; it does not automatically certify that every required source belongs to a successful part of that language.

## 3.5. Dyadic conjugacy, rational cycles and word complexity

Bernstein and Lagarias's [1996 conjugacy paper](https://websites.umich.edu/lagarias/doc/bernstein.pdf) identifies the shortcut dynamics on $\mathbb Z_2$ with binary shifting through the parity map. The inverse series used in this project is classical. The project retains the distinction between rationality of a parity code and rationality of the corresponding state: a rational state need not be assigned an eventually periodic code without the separate periodicity conjecture. Bernstein's [1994 paper](https://cr.yp.to/papers/231.pdf) uses a different clock; the [repository review](../research_directions/related-work-dyadic-holomorphic-2026-12-08/BERNSTEIN_1994_1996.md) records the normalization.

Lagarias's [1990 rational-cycle paper](https://doi.org/10.4064/aa-56-1-33-53) gives the natural setting for completing a finite parity word periodically. The completion is a rational fixed point of the word's affine map. It still has to satisfy the exact source congruence to describe the source being studied. Its numerator-distribution statements carry modulus restrictions; they cannot be transferred unchanged to ternary source conditioning. See the [full project audit](../research_directions/related-work-dyadic-holomorphic-2026-12-08/LAGARIAS_1990.md).

Laarhoven and de Weger's [de Bruijn graph description](https://arxiv.org/pdf/1209.3495) explains the finite modular graphs: the binary coding gives a finite graph rich enough to realize every finite word. A surviving path in every modular quotient consequently need not identify a positive ordinary integer. Chapter 7 makes that completion-versus-realization distinction explicit.

For word restrictions, Morse-Hedlund complexity and Fine-Wilf periodicity are useful structural tools. Their use must specify whether the object is a binary parity word, a valuation word, a fixed morphic image or a finite list of repeating blocks. These are different languages. The [symbolic source review](../research_directions/sequence-existence-literature-2026-12-08/PARITY_AND_SYMBOLIC_METHODS.md) is the project's navigation point for the relevant comparisons.

Dubickas's [On integer sequences generated by linear maps](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/on-integer-sequences-generated-by-linear-maps/C40C0C07FEC20797475BB2899C436C9A) concerns complexity for rounding-generated expanding sequences. Such results require an exact reduction to the stated rounding system. They are not generic Collatz parity bounds. Conversely, the project's stronger rational-orbit factor-complexity statements carry explicit nonperiodicity and source hypotheses. Chapter 7 states those conditions rather than citing “high complexity” as a contradiction by itself.

**The extremal parity word.** At fixed length and number of ones, assign to each circular word the least rational cycle value over its rotations, in the range $3^r<2^N$ for $r$ ones in $N$ steps. [Halbeisen and Hungerbühler (1997), Lemmas 4 and 5](https://doi.org/10.4064/aa-78-3-227-239), give the maximum and the evenly spaced word attaining it up to rotation. This covers [Fernández and Ibáñez, Theorem 7.3](https://arxiv.org/abs/2607.24844v1). The [comparison](../research_directions/related-work-notes-2026-12-12/02-christoffel.md) supplies the ordering step and explains why the exact bound keeps its floors.

For an integer cycle, the gap to the [second maximum](../research_directions/related-work-notes-2026-12-12/02-second.md) alone tells little about the word. Using the logarithm estimate specified in the [separation proof](../research_directions/related-work-notes-2026-12-12/02-cycle-words.md), the Hamming distance $H$ from **every** rotation of the extremizer satisfies $\liminf H/\sqrt N\ge1/\sqrt{\log_2 3}$ along any sequence of positive integer cycles with least periods $N\to\infty$. Repeating one word would invalidate the least-period argument. The [subsequent separation proof](../research_directions/shifted-runs-2026-12-12/MECHANICAL.md) combines this comparison with the finite complexity window to make the quotient $H/\sqrt N$ tend to infinity. D21 explains the additional hypotheses and the separate finite calculation.

## 3.6. Coefficient crossing and paradoxical segments

Rozier and Terracol's [Paradoxical behavior in Collatz sequences](https://arxiv.org/html/2502.00948v5), published in *Discrete Mathematics* 349 (2026), studies segments starting at $n>2$, of positive length $j$, with coefficient $3^q/2^j<1$ but endpoint at least the start. Their Theorem 3.2 proves that a source $n\ge2$ with infinite first-descent time produces infinitely many such segments starting at numbers $2^kn$.

**Theorem L1 (published conditional bridge; Rozier-Terracol).** If only finitely many such paradoxical segments starting above $2$ exist, counted by starting value and length, then Collatz holds.

**Proof.** A counterexample has a least value greater than $2$ on its forward orbit. Starting there gives infinite first-descent time. The cited theorem then supplies infinitely many paradoxical segments. This contradicts the premise. $\square$

Their finiteness assertion remains a conjecture. This paper is relevant to the project's offset problem, but it does not prove that every source has a first coefficient crossing. Chapter 5 retains the separate existence and size conditions in the project's safe crossing budget.

**Two endpoints in the landing class.** [Niu's preprint](https://arxiv.org/abs/2605.13886) was withdrawn for overlap on 20 May 2026. Use [Terras and Rozier and Terracol](../research_directions/related-work-notes-2026-12-12/05-paradoxes.md) for the underlying results. In our application start at $x\in S$ and accumulate shortcut time $P$ and odd count $K$ across returns. Through the first **32 actual returns**, the first return with $3^K<2^P$ coincides with the first return below $x$ if either occurs. The [proof and external numerical inputs](../research_directions/related-work-notes-2026-12-12/05-returns.md) allow unbounded time between visits. There is no guarantee of a crossing in 32 returns.

A [pointwise equivalent of Collatz](../research_directions/related-work-notes-2026-12-12/05-finiteness.md) allows a different finite bound at every $n\in S$. Only finitely many paradoxical segments with both endpoints in $S$ may pass through that particular $n$, counting different lengths separately. This places the finiteness requirement on the segments through one point at a time.

A recent additional lead is Elias De Jesús's [first-crossing manuscript](https://hexagonmath.org/2611.00459v4), with author-described independent checks and AI-assisted provenance. It proposes constraints from odd-run lengths, least realizers and repetition. It has not undergone journal peer review or formal verification, according to its provenance statement. The guide records it as a lead requiring a complete proof and dependency audit, and imports none of its numerical claims as established project results. A useful audit would compare its realizer inequality with Chapter 5's source-size budget before pursuing another parallel version of the same argument.

## 3.7. Density, first passage and the cost of conditioning

Tao's [almost-all theorem](https://arxiv.org/html/1909.03562v7) states that for every function $f(n)\to\infty$, the minimum of a Collatz orbit is at most $f(n)$ for a set of starting values of logarithmic density one. The published article is *Forum of Mathematics, Pi* 10 (2022), e12; the corrected version 7 is dated 16 July 2026. Its first-passage and $3$-adic smoothing machinery is relevant to offset distributions. The theorem does not identify every exceptional integer or give a relative estimate inside a growing-modulus sample.

Inselmann's [2024 preprint](https://arxiv.org/html/2402.03276v3) gives quantitative natural-density control of orbit growth and a progression transfer in Lemma 2.13. The latter is particularly close to the project's shifted family $3^ha-1$. Chapter 6 carries out the exponent comparison. It shows that the inherited all-time ambient estimate has incompatible exponents for the proposed $h=\lfloor b/3\rfloor$, time-$2b$ test. This rules out one direct application of that estimate, not all relative-density arguments.

The important project lesson is more general than these two papers. A proof averaging over free parity words, over all residues, over a composition ensemble, or over starting integers is a proof for a specified probability space. Conditioning on a complete source can collapse an apparently rich ensemble to a single word. Chapter 6 gives the exact collapse identity and formulates a relative tail estimate on the intended sample. That estimate is a research objective, not a consequence of ambient density.

A fixed nonconstant arithmetic progression has positive density, so it cannot be entirely contained in a zero-density exceptional set. The dangerous samples here have growing modulus or form a prescribed sparse sequence. This distinction matters when interpreting “almost all” results.

**The dyadic interval.** [Ramzy](https://arxiv.org/abs/2310.13930v1) asks how many starts in $(M,2M]$, $M=2^n$, reach $[1,M]$. The almost-all conclusion follows already from Allouche and Korec. A bound on the minimum by $x^\theta$ for almost all $x$ and any one fixed $\theta<1$ suffices, since $(2M)^\theta<M$ eventually. Inselmann's estimate above even gives descent at shortcut time $n$ for almost all such starts.

The [word counts](../research_directions/related-work-notes-2026-12-12/09-ramzy.md) separate three ways of certifying an odd start. [Ramzy’s 2026 follow-up, Theorem 9.3](https://doi.org/10.5281/zenodo.20811787), addresses the 2023 coefficient conjecture. The test $3^{o_j}<2^{j-1}$ for the odd count in a prefix $j\le n$ guarantees $T^j(x)<M$ by [Ellison’s Theorem 3](https://www.numdam.org/item/STNB_1970-1971____A10_0.pdf#page=6) and a small finite check. Some starts reach the interval without ever passing this test by time $n$. Others have a one-step predecessor in the interval. These last two conditions can overlap. At $n=10$ the path $795\to1193\to1790\to895$ exhibits both. Among the starts failing the coefficient test, all four combinations have order $2^{nH_2(\log_3 2)}/n^{3/2}$, even within $20\bmod27$, where $H_2$ is binary entropy.

**Balance over starts and along an orbit.** For the odd-to-odd map let $a=v_2(3x+1)$. The classical independent geometric law for finite lists of $a$ under odd $2$-adic Haar measure already gives equal weights to the two cases $9,25\bmod32$ in [Chang's question (16)](https://arxiv.org/abs/2603.25753v1). See [Kontorovich and Miller, §5.1](https://arxiv.org/abs/math/0412003) for the corresponding density law on units and Tao's Remark 1.10 for the Haar law.

The universal balance proposed there fails for any tolerance below $1/2$. On complete trajectories ending at 1, **any finite string** of the two labels can occur, with every sampled input in $S$. The [construction](../research_directions/related-work-notes-2026-12-12/06-chang.md) concatenates valuation lists $(2,1)$ for 25 and $(2,1,1,1,3)$ for 9. Choosing the last odd input as $(4^k-1)/3$ with $k$ in a suitable congruence class realizes the whole prefix. It matters that the sample may be arbitrarily long. This says nothing about asymptotic frequencies on a hypothetical infinite escaping orbit.

A valid pointwise criterion uses the mean of $\min(a,3)=1+[x\equiv1\bmod4]+[x\equiv5\bmod8]$, continuing the odd orbit at 1. Collatz is equivalent to requiring its limsup to exceed $\log_2(16/5)$ for every odd start. On a successful orbit the mean tends to 2. On an orbit avoiding 1 every odd image is at least 5 since it is prime to 3. Multiplying the successive ratios $(3+1/x)2^{-a}$ bounds the limsup even for the untruncated mean by $\log_2(16/5)$. An equivalent one-bit question appears in the same note. Sample a shortcut parity if one of the previous two inputs was odd. Must the limiting upper fraction of even samples be at least $1/2$ for every odd start? The proof of equivalence leaves this inequality open.

## 3.8. Diophantine approximation and finite complexity

The affine identities produce powers of two and three, rational approximants and small differences. Several classical tools can therefore apply, but only after their hypotheses have been matched.

Linear forms in logarithms, including the effective estimates of [Rhin](https://doi.org/10.1007/978-1-4757-4267-1_11) and the $p$-adic work of [Yu](https://www.numdam.org/article/CM_1994__91_3_241_0.pdf), separate nonzero combinations of logarithms of fixed algebraic numbers. One must first expose a nonzero form whose real or local smallness follows from the actual source. A large valuation of an arbitrary changing cofactor is not automatically such an estimate. The project's chronological, periodic-block and cofactor analyses track these distinctions explicitly.

Evertse, Schlickewei and Schmidt's [finite-rank unit-equation theorem](https://annals.math.princeton.edu/2002/155-3/p04) bounds the number of nondegenerate solutions to a linear equation in a multiplicative group of finite rank, in terms of rank and dimension. Nondegeneracy excludes vanishing proper subsums. New prime divisors or an increasing number of terms can change the applicable group or dimension. Chapter 5 records both the usable finite-complexity reduction and the reason a raw long product is insufficient.

Bilu's [Subspace Theorem exposition](https://arxiv.org/pdf/0907.2098) explains how simultaneous small linear forms can force points into finitely many proper subspaces. The project develops a fixed-coordinate interface to that method. “Fixed” is substantive: coordinates, places, dimension and coefficient growth cannot be enlarged after seeing each candidate without paying for the change. A good approximation statement at a moving collection of coordinates is not yet the theorem's input.

The project's Paper 173 material comes from an external research note whose detailed argument was reconstructed in the repository. It is treated here by its recovered finite-complexity and fixed-coordinate statements, with their hypotheses and exact source links. Its presence supplies no unconditional complexity bound for the current actual source. Likewise, the Thue-Morse, Padé and automatic-word investigations provide exclusions for their stated families; they do not establish that an arbitrary counterexample must belong to one of them.

## 3.9. Automated termination and exact symbolic computation

Yolcu, Aaronson and Heule's [An Automated Approach to the Collatz Conjecture](https://arxiv.org/pdf/2105.14697), published in 2023, gives a mixed-base rewriting system whose termination is equivalent to Collatz and investigates automated proofs for related systems. The equivalence is an exact translation of the difficulty, not a proof that a generic termination prover will succeed. Their work also documents barriers for particular matrix-interpretation classes.

The earlier rewrite analysis tested substring counts up to length five. [R10](../research_directions/shifted-runs-2026-12-12/WINDOW_RANK.md) now excludes every fixed length, even with the valuation tests of R6. The relevant notion from combinatorics on words is $k$-abelian equivalence. Here the additional difficulty is to connect equal profiles by actual Collatz steps.

Chapter 7 places the project's ordinal and rational-generator architecture next to this approach. It distinguishes a total certificate checker, a total approximating search, sound successful outputs, and universal successful coverage. These are separate assertions. The project's formal developments prove useful arithmetic and well-founded recursion facts, but the coverage premise is still open.

For future computation, exact integer or rational arithmetic should remain the certificate layer. SAT, SMT, integer programming, regular-expression algebra or automata can suggest or compress candidates. Their output becomes mathematical evidence only after the source guards, positivity, domain membership, strict target inequality and complementary cases have been checked. A solver's “unsatisfiable” answer also needs its actual bounded encoding and assumptions preserved. This is a research design recommendation based on the project's proof contracts, not a claim that a new solver pipeline has already been implemented.

## 3.10. Finite computation and cycle restrictions

Barina's [2025 verification paper](https://doi.org/10.1007/s11227-025-07337-0) reports complete convergence verification below $2^{71}$. The author maintains a [live project dashboard](https://pcbarina.fit.vut.cz/), but the stable published bound is the reproducible reference used here. A verified interval supplies base cases for an induction theorem; it does not supply the induction step.

### Why the cutoffs differ by 49 bits

Verifying an interval means accounting for every start. One need only find a first drop or a meeting with the trajectory of a smaller positive start. Strong induction supplies the rest. [Roosendaal](https://www.ericr.nl/wondrous/techpage.html) describes both tests and [Barina 2021, §4, footnote 4](https://doi.org/10.1007/s11227-020-03368-x) credits him for the merger improvement. A start already removed by the descent sieve can still serve as a smaller witness. At depth 34, comparing only surviving residues discovers five equal-time mergers. Comparing every earlier residue finds 27,431,196.

The [2025 paper, §§3–5](https://doi.org/10.1007/s11227-025-07337-0) uses four economies.

1. Count trailing zero bits of $n+1$ to process a run of odd inputs and of $n$ to process a run of even inputs. The familiar identity $2^a u-1\mapsto3^a u-1$ is the odd half of this algorithm.
2. Use a binary sieve repeatedly across blocks. After $k$ steps the high bits enter only through the common multiplier $3^{o_k}$. The CPU can advance many lifts of the same low bits together.
3. Skip $2,4,5,8\bmod9$, each with a smaller predecessor. This is already the rule in [our checker](../lean/Collatz/Prefix.lean). Moving to 27 gives no additional initial exclusions in Barina's table. The necessary cycle visit at $20\bmod27$ concerns a different set of points.
4. Send independent intervals to parallel workers, compact the masks, check overflow and redo exceptional arithmetic exactly. The checksum of a work unit helps check execution. It does not prove a Lean theorem.

Here is a [controlled comparison](../research_directions/certified-prefix-2026-12-12/COST.md). Keep the same Boolean sieve, the same bound $2^{22}$ and the same 400-step tail budget.

| What ran | Time on this interval |
|---|---:|
| Previously recorded kernel proof, whole module build | 87 s |
| `native_decide` with cached imports | 332 ms |
| `native_decide` with the compiled checker loaded | 9.44 ms |
| Single-threaded C++ translation with overflow checks | 1.77 ms |

The medians cover five tactic calls and 51 control runs. Excluding startup, imports and compilation, loading compiled code sped up the tactic by a factor of 35. The compiled tactic took 5.3 times as long as C++. The [optional native example](../lean/CheckPrefixNative.lean) prints its extra axiom. The [kernel proof](../lean/prefix_merge_verification.txt) remains independent of this experiment.

Barina's Tables 8–9 report 220.0285 seconds per $2^{40}$ starts on a CPU core and 4.2248 seconds on a GPU. The within-worker optimizations improve the respective baselines by factors of 25.65 and 3.05. Both baselines already group runs. Counting every start covered, the quoted GPU rate is about 585 times the rate of the compiled Lean tactic on our small interval. This cross-machine ratio mixes algorithm, hardware and input width.

**The time budget matters just as much.** To cover $2^{71}$ at $2^{40}$ starts per work unit takes $2^{31}$ units. At 4.2248 seconds per unit this amounts to 287.5 GPU-years. The analogous estimate at $2^{64}$ is 2.25 GPU-years. The actual heterogeneous project reported 12,395 CPU-years and 159 GPU-years. The interval ratio of $2^{49}$ compares a short proof experiment with that entire project. There is no basis for reading it as a language slowdown.

### What can safely be reused

[Angeltveit 2026, §§2–4](https://arxiv.org/abs/2602.10466v1) adds one source bit at a time and uses bit vectors to look beyond the last unknown bits. An intermediate $y\equiv2\bmod3$ has predecessor $(2y-1)/3$. Compare this predecessor with the **original** start. If the lookahead starts with halvings, the state inherited from the previous block matters. Carry the residue or wait until an odd step determines it. The author's [November correction](https://github.com/vigleik0/collatz/commit/414cf394bedfd7739afd2430988b77bb0687fff5) describes false exclusions caused by assuming an even incoming run of halvings.

There is a separate pitfall in [Ansari 2025, Lemma 3.1, p. 478](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf#page=8). In the ternary digits of $(x-3)/4$, removing only the pair $(2,2)$ from nine possibilities leaves eight. Requiring each digit to be zero or one leaves four. Thus $F_{n+1}=F'_n\setminus A'$ fails already for $n=1$ and $x=27$, since $(27-3)/4=(20)_3$. This invalidates that proof of the proposed extension. The smaller-source induction in §2 remains valid. The [later worker](https://github.com/xbarin02/collatz/blob/e98d0294a7ff77e783907e307a80e83b92f4a164/src/rs-worker/rs-worker.c) enumerates the same family. The published $2^{71}$ result predates it.

### Large individual inputs and cycle bounds

Elsenhans's [2026 paper](https://doi.org/10.1007/s40993-026-00811-5) studies verification for extremely large random integers, including billion-digit inputs. Testing large individual inputs is different from testing every integer in an interval. The near-linear complexity conclusion has an explicit quantitative-Collatz assumption. It should not be used as an unconditional bound on the present source's stopping time.

Hercher's [cycle paper](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html), together with its [14 June 2026 corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf), excludes nontrivial cycles with at most 91 local minima under its stated computational input. Knight's [2026 high-cycle paper](https://doi.org/10.1016/j.disc.2025.114812) excludes a particular extremal class of cycles. Neither result excludes every positive cycle or a divergent positive orbit. The distinct meanings of “cycle length,” “number of odd terms,” “number of local minima” and “high cycle” must survive any comparison.

The [four counts](../research_directions/related-work-notes-2026-12-12/03-hercher.md) distinguish Hercher's $m\ge92$ from the project's $J\ge90$ under their respective external inputs. The former counts cyclic occurrences of 01 in the shortcut word, the latter visits to $20\bmod27$. In $40\to20\to10\to5\to8$, the visit is at 20 and the local minimum at 5. A separate connection to Hercher's Lemma 9 occurs immediately after S27.

## 3.11. Real and complex extensions

Chamberland's [cosine interpolation](https://chamberland.math.grinnell.edu/papers/3x_1996.pdf) and the [Letherman-Schleicher-Wood holomorphic construction](https://doi.org/10.1080/10586458.1999.10504402) embed the integer dynamics in entire functions. Schleicher's [survey, Question 8.12 and Remark 8.13](https://www.math.stonybrook.edu/~bishop/classes/math627.S13/DynamicsEntireOverview.pdf), identifies the relevant wandering-domain implication for a specified extension. These statements depend on the selected extension: agreeing at every integer does not determine its derivatives or its other complex orbits.

The project's [holomorphic audit](../research_directions/related-work-dyadic-holomorphic-2026-12-08/HOLOMORPHIC_EXTENSIONS.md) and [explorer](../complex-explorer/README.md) preserve exact formulas, an instructive family of arbitrarily large nonreal points that return to zero, and numerical limitations. Chapter 8 records the conditional proof route. A picture of basins or a large modulus excursion does not certify an integer orbit's permanent escape or convergence.

**A single Fourier observation.** [Soileau](https://arxiv.org/abs/2310.06090v2) moves the coefficient of $z^m$ to $z^{C(m)}$ for the ordinary map $C$, starting at $(1-cz)^{-1}$. Keeping the constant term, the limiting Cesàro value at $z=-1$ is $1+c/(3(1-c))$ under Collatz. For any one fixed $0<c<1$, this value already implies Collatz. An orbit avoiding 1 needs an asymptotic lower fraction of odd inputs at least $1/\log_2(20/3)>1/3$, since its odd steps grow by at most $10/3$. Its sign average therefore falls strictly below the cycle average. Positive weights prevent cancellation. The [proof](../research_directions/related-work-notes-2026-12-12/01-soileau.md) also characterizes the $O(1/N)$ rate by weighted hitting times.

**A circle rotation with positive error.** For the ordinary map, [Asli's preprint](https://arxiv.org/abs/2601.04289v1) uses $\{\log_6(x+1/5)\}$. The increment modulo one is $\log_6 3+\log_6(1+1/(5x+1))$. Each circuit of $1,4,2$ adds $\log_6(4/3)>0$ to the real error sum. This refutes the bound in Theorem 4.3, recast as Conjecture 3.1 in the [journal article](https://doi.org/10.56947/amcs.v34.812). On segments with no repetitions the sum **is** uniformly bounded by orbit sparsity. Along any escaping orbit it converges, hence the phases are equidistributed. This offers no control over the frequencies of the actual parity bits.

The [shortcut version](../research_directions/related-work-notes-2026-12-12/07-rotation.md) gives a computable sufficient set. With $L(x)$ the binary length and $\|\cdot\|$ distance to an integer, take
$$
 A=\left\{x\ge1:\left\|\log_3\frac{4x+1}{5}\right\|\le\frac{12}{L(x)}\right\}.
$$
Every shortcut orbit enters $A$ within $2\lfloor x^{1/4}\rfloor$ steps. The proof uses a rational approximation to the rotation and restarts after a drop below $\sqrt x$. The set has $O(X/\log X)$ members up to $X$. The phase does not certify descent from those members. For earlier logarithmic methods see [Lagarias and Soundararajan](https://arxiv.org/abs/math/0509175) and [Castañeda, §3.1](https://arxiv.org/abs/1910.08497v2).

## 3.12. Which meaning of sufficiency is needed?

Suppose every trajectory merges with the trajectory of some member of $B$. Convergence on $B$ then suffices. A stronger statement says a divergent trajectory or a nontrivial cycle actually **visits** $B$. It implies another visit on every tail. Monks et al. [distinguish both properties](https://arxiv.org/pdf/1204.3904v2#page=16) and reserve strong sufficiency for the additional backward condition on irrational parity paths.

Theorem 2.1 of Monks et al. already gives density-zero sufficient sets. For instance, starting at $2^{18n}(20+27n)$ and halving $18n$ times reaches the original progression. Even though the selected starting points lie in that progression, the other trajectory may meet only their later iterates. The distinction matters when computing a return.

**Which density?** [Theorems 4.9–4.10 of Yolcu, Aaronson and Heule](https://arxiv.org/pdf/2105.14697v3#page=34) force visits to each class modulo 4 and each of $2,3,4,6\bmod8$ on every nonconverging ordinary trajectory. Each class modulo 8 has density $1/8$. S33 instead gives a single computable target of density zero that every such trajectory must visit infinitely often. The ordinary map retains every shortcut visit. [Tao’s Theorem 1.3](https://arxiv.org/pdf/1909.03562v7#page=3) counts **starts** whose minimum falls below a growing threshold. Many starts can share one landing, and a hypothetical exceptional orbit still has to visit the target.

An explicit reverse path shows why the backward requirement fails for the whole class $20\bmod27$. Start at 19 and double to reach residue 2 following

$$
19\to11\to22\to17\to7\to14\to1\to2\pmod{27}.
$$

At that value $y$, residues 2 or 29 modulo 81 allow the odd predecessor $(2y-1)/3$ in class 1 or 19 modulo 27. At residue 56 double twice first, then take the odd predecessor, reaching 14 modulo 27. Repeat from the appropriate suffix. No value is $20\bmod27$. The starts of the blocks grow strictly. Eventual periodicity with $q>0$ odd inversions in a period of length $p$ would multiply differences by $2^p/3^q$ at each repetition. Integrality forces the original difference to vanish, impossible here.

Terras's stopping-time theorem gives density zero for values that never drop below their starting point. Every tail avoiding 1 has such a minimum. The [comparison with other formal projects](../research_directions/sparse-formalization-2026-12-12/LITERATURE.md) records a sharper count on future minima and a conditional frequency result for a different target. The specific contribution of S32–S33 is a computable nested test on actual landings. D14–D16 explain subsequent modifications and sharper counts. No priority claim follows from this comparison.

## 3.13. A practical reading order

For the primary research direction, read Monks et al. first, then the exact compiler in Chapter 4, then Stérin and complete tree certificates. Compare the early-clock obstruction of Theorem S26 with the later comparison in Theorems S27–S29. Theorem S30 gives a constructive proof of cycle sufficiency.

For the secondary analytic direction, begin with the finite parity argument and the exact sample in Chapter 6. Read Inselmann's transfer lemma and Tao's first-passage framework with that sample's modulus and size written alongside every estimate. Theorems D12–D13 supply the relative estimate via the Subspace Theorem. The earlier ambient obstruction remains relevant to other transfers.

For the older endpoint program, read the first-crossing identity, source-cylinder theorem and all remaining hypotheses in Chapter 5 before optimizing a lattice or invoking a Diophantine theorem. The next useful input has to connect actual-source behavior to the missing small-height witness or otherwise prove original-target descent.

Across all three directions, the literature supports strong local tools. The unresolved step is to organize those tools into a reduction that cannot indefinitely avoid success while retaining the actual integer and its original obligation.

## 3.14. Two clocks for meetings with a smaller source

Meeting a smaller start is an old sieve principle. Bařina credits
Roosendaal for it. [Frosio Roncalli](https://doi.org/10.5281/zenodo.25063798)
states the odd-map induction criterion with arbitrary times for
the two paths. [Leen](https://zenodo.org/records/23268751/files/collatz-synchronization-rates.pdf)
studies synchronization at equal shortcut times and odd counts.
For S51 the paths agree in twice the odd count minus the elapsed
shortcut time. The two counts separately may differ.

For fixed odd count, [Alhawarat and Schimmelpfennig, Theorem 3.8](https://doi.org/10.5281/zenodo.24998185)
give the interval $[0.8956628798,0.9613731257\ldots]$ for the root
of their distinct-image statistic. [Leen, Theorems C and 6.1](https://doi.org/10.5281/zenodo.23268832)
establishes the needed entropy dimension for geometric division
counts. **D22 connects the results and attains the upper endpoint.**
The [critical law](https://rstation.ai/problems/collatz/papers/135/v1)
can still be singular. Full entropy dimension alone gives no
positive fraction of infinite inverse paths. D23 solves the
different counting problem for first balance records.

For word constructions, [Lee](https://doi.org/10.5281/zenodo.24912676)
can prescribe an interior word with all ancestors above a given
threshold, and separately obtains long paths from a minimum ancestor.
The [survival estimate stated in rStation 178](https://rstation.ai/problems/collatz/papers/178/v1)
would already imply qualitative occurrence of each fixed word on
some least record path. S53 gives a linear length, a full progression
and an exact tail test by a separate argument. For precise
hypotheses see the [comparison of sources](../research_directions/inverse-competition-2026-12-13/LITERATURE.md).
The rStation items are agent-authored manuscripts. The comparisons
here concern the versions cited and make no claim of priority.

## 3.15. Which part of a winning path was already known?

There are three different questions about getting to the same
state. Fixing the odd count and minimizing divisions is the
problem in [Frosio Roncalli, Theorem 6.1](https://doi.org/10.5281/zenodo.25063798).
If odd count and division count are $h,t$, S55 fixes $2h-t$.
Removing one odd input then requires saving two divisions.
[Leen, Lemma 2.3](https://doi.org/10.5281/zenodo.23268751)
gives a useful way to synchronize two prescribed paths. Our
question also quantifies over the other starting value.

There is already a powerful comparison across arrival times.
[Alhawarat and Schimmelpfennig, §4 and Proposition 6.8](https://doi.org/10.5281/zenodo.24998185)
use an infinite correction product on a nonrepeating trajectory.
Minimizing the resulting charge gives prefix comparisons for the
cost $2^t/3^h$. A shorter equal-balance path would reduce that
cost by a factor $3/4$ per saved odd input. S55 gets a finite
deadline relative to the winning source, includes a tie rule and
allows repeated cycle laps, for which the infinite product diverges.
D25 uses the earlier charge to count dates of entry at one exact
value. The improvement depends on the variation over the dates.

[Manuscript 178/v1](https://rstation.ai/problems/collatz/papers/178/v1)
counts survival to a specified date, excluding every smaller visitor.
Its Theorem 1 supplies the matching lower estimate with the floor
in D24. [Manuscript 207/v1](https://rstation.ai/problems/collatz/papers/207/v1)
uses copies $b+2^t$ at a deadline $t$. S56 constructs sparse
indices for which both minima persist past their own bit length.
See the [comparison with hypotheses](../research_directions/optimal-prefixes-2026-12-13/RELATED.md)
for the distinction between clock restrictions and source restrictions.
The manuscript references here are version-specific. We make no
claim of priority.

## 3.16. Ordinal size and running time

[Kirby and Paris](https://doi.org/10.1112/blms/14.4.285)
give the classical example of a hydra. Cutting off a head can
cause a branch to regrow in several copies, yet the usual tree
label decreases. A node with children of ranks $\alpha_i$ receives
the sum of $\omega^{\alpha_i}$ in decreasing exponent order.
This treats siblings as unordered. Any proposed encoding of the
shortcut would need to explain the order of parity bits and prove
a comparison on actual returns. The analogy supplies no lower
bound on the logical strength of Collatz.

For fixed-length tuples the basic deadline argument of S60 is
[Berardi, Oliva and Steila, Lemma 3.3](https://arxiv.org/pdf/1407.4692#page=13).
[Steila and Yokoyama, Corollary 6.6](https://arxiv.org/pdf/1512.08622#page=14)
covers more general termination arguments. [Schmitz, Theorem 3.3](https://arxiv.org/abs/1407.5896)
relates lengths of controlled descents to ordinal hierarchies.
At unbounded finite degree, abstract examples can already take
Ackermannian time. Our application asks how often a tuple must
fail on the actual shortcut returns, and how sparse the test
states can be while retaining a bound on total time. See
[the formal scope and prior work](../research_directions/optimal-prefixes-2026-12-13/TUPLES.md).

# 4. Smaller-source mergers on a sufficient set

Our starting point for explicit certificates is the progression

$$
S=\{27k+20:k\ge0\}.
$$

Every divergent positive orbit and every nontrivial positive cycle must visit this set. Consequently it would suffice to prove that every member of $S$ converges. The proposed induction is particularly concrete: for each $x\in S$ other than the checked base $20$, find a smaller $y\in S$ whose actual orbit meets the orbit of $x$.

The common meeting point can be larger than both sources. A successful certificate therefore need not exhibit a forward descent from $x$. This freedom is essential: a long initial ascent can coexist with a short certificate from a smaller ancestor, and a genuine two-arm merger can succeed when the orbit of $x$ never returns to another member of $S$ before reaching $1$.

This chapter develops the entire sufficient-set program, including results incorporated into the report and later supplements. Its main distinction is between **constructing infinitely many valid families** and **covering every source in a family**. The project has substantial results of the first kind and an exact theorem describing the limitations of one recursive construction. It does not yet have a complete smaller-source cover.

We use the shortcut map $T$, not the odd-only accelerated map. A merger certificate is

$$
x,y\in S,\qquad 0<y<x,\qquad T^a(x)=T^b(y),\qquad a,b\ge0,
$$

with both arms actual integer trajectories. An inverse word is written in its application order from a known later point, using

$$
E(z)=2z,\qquad O(z)=\frac{2z-1}{3}.
$$

Reversing an integral inverse word and replacing $E,O$ by $0,1$ gives its forward parity word. These conventions fix the orientation of every certificate below.

## 4.1. The global bridge and the induction domain

**Theorem S1 (published theorem, with an elementary reconstruction; sufficiency of $20\bmod27$).** Every divergent positive shortcut-Collatz orbit and every nontrivial positive cycle contains a member of $S$.

**Source.** Keenan Monks, Kenneth G. Monks, Kenneth M. Monks, and Maria Monks, *Strongly sufficient sets and the distribution of arithmetic sequences in the $3x+1$ graph*, [Theorem 6.4, arXiv:1204.3904v2](https://arxiv.org/pdf/1204.3904v2), printed pages 22–23, with definitions on printed page 16. The theorem states forward sufficiency and cycle sufficiency. It does not assert that every convergent orbit visits $S$, or supply all three properties in the paper's definition of strong sufficiency. The cycle $1\to2\to1$ does not visit $S$.

**Proof by the repository's finite-potential reconstruction.** Suppose an infinite positive trajectory avoids $S$ and $\{1,2\}$. It eventually becomes coprime to $3$: from a multiple of $3$, successive even divisions eventually reach an odd number, and its next odd shortcut step is coprime to $3$. Coprimality then persists.

Consider the two branch maps modulo $27$. After residue $20$ is removed, residue $10$ has no incoming edge among the remaining units; $5$ can be entered only from $10$, and $16$ only from $5$. These residues can therefore be discarded from a sufficiently late tail. Both branches at $13$ lead to $20$. At $26$, the even branch leads to $13$ and the odd branch returns to $26$. A positive orbit avoiding $20$ cannot enter this loop and stay odd forever: $j$ consecutive odd steps require $2^j\mid n+1$, impossible for every $j$ at fixed positive $n$.

The eventual tail consequently lies in

$$
V=\{1,2,4,7,8,11,14,17,19,22,23,25\}.
$$

Assign $f=2$ on $\{1,7,19,25\}$, $f=1$ on $\{2,11,14,23\}$, and $f=0$ on $\{4,8,17,22\}$. The retained edges are explicit below; a dash means that the edge leaves $V$.

| Residue $r$ | $f(r)$ | Even successor | Odd successor |
|---:|---:|---:|---:|
| 1 | 2 | 14 | 2 |
| 2 | 1 | 1 | 17 |
| 4 | 0 | 2 | — |
| 7 | 2 | 17 | 11 |
| 8 | 0 | 4 | — |
| 11 | 1 | 19 | 17 |
| 14 | 1 | 7 | 8 |
| 17 | 0 | 22 | — |
| 19 | 2 | 23 | 2 |
| 22 | 0 | 11 | — |
| 23 | 1 | 25 | 8 |
| 25 | 2 | — | 11 |

Direct substitution verifies, on every one of these 19 colored edges $r\to r'$,

$$
2\epsilon-1\le f(r)-f(r'),
$$

where $\epsilon$ is the input parity. Telescoping over $t$ steps containing $o$ odd inputs gives $2o-t\le2$. Since the tail avoids $1$ and $2$, each odd input is at least $3$, so its multiplicative increase is at most $5/3$; an even step multiplies by $1/2$. Thus

$$
T^t(n)\le n\frac{(10/3)^o}{2^t}
\le\frac{10n}{3}(5/6)^{t/2}\longrightarrow0.
$$

This contradicts positive integrality. An orbit entering a nontrivial cycle or diverging would supply precisely such an infinite tail if it avoided $S$. $\square$

**Interpretation.** The graph argument supplies a global hitting theorem. It does not make the successive visits to $S$ decrease. The independent reconstruction, its exact edge checks, and the primary-source audit are in [the global bridge](../research_directions/sufficient-set-mergers-2026-12-08/global/SUFFICIENT_SET_GLOBAL_BRIDGE.md) and [the source audit](../research_directions/sufficient-set-mergers-2026-12-08/global/PRIMARY_SOURCE_AUDIT.md).

For a constructive version, Theorem S30 gives an explicit rank, a terminating first-return algorithm and its Lean proof. A visit to $S$ need not itself be smaller than the starting point.

**Theorem S2 (proved implication; strong induction within $S$).** Suppose that for every integer $k\ge1$ there exist $0\le\ell<k$ and $a,b\ge0$ such that

$$
T^a(27k+20)=T^b(27\ell+20).
$$

Then every positive integer reaches $1$.

**Proof.** The base path is

$$
20\to10\to5\to8\to4\to2\to1.
$$

Strong induction on $k$ proves convergence of every member of $S$: the smaller member converges, and determinism transfers convergence through the common checkpoint. If any positive integer failed to converge, repetition of a state would produce a nontrivial cycle; without repetition, its orbit would eventually leave every finite set and diverge. Theorem S1 would place a convergent member of $S$ on that nonconvergent orbit, a contradiction. $\square$

**Interpretation.** The hypothesis is open. Conversely, Collatz would imply it, because every $x>20$ in $S$ would merge with $20$ at $1$. Its value is therefore a precise, arithmetic certificate contract, not a claim that the universal problem has become automatically easier.

The same argument can be phrased using a least nonconvergent member of $S$. Such an $x$ would exceed $20$ and could not merge with any smaller member of $S$. It need not be odd: halving can leave the induction domain.

**Theorem S3 (proved implication; general sufficient domains).** Let $R\subseteq\mathbb N_{>0}$ be a set such that convergence of every member of $R$ implies Collatz. Let $K$ be an independently proved convergent set, and let $\rho:R\to W$ take values in a well-ordered set. Suppose every $x\in R$ either merges with a member of $K$, or merges with a $y\in R$ satisfying $\rho(y)<\rho(x)$. Then Collatz holds.

**Proof.** Well-founded induction on $\rho(x)$ proves convergence of every $x\in R$. Use the assumed sufficiency of $R$. $\square$

The rank cannot be defined using an unproved total stopping time. An outside-$S$ target is permissible if it is already known to converge, or if another proved transfer brings it to an $S$-member below the original source. The size or rank comparison must survive that transfer.

There is freedom in choosing $R$. Kenneth M. Monks proves that every nonconstant positive arithmetic progression is merge-sufficient: see [*The sufficiency of arithmetic progressions for the $3x+1$ conjecture*, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf). Thus proving convergence of one entire such progression would suffice globally. Reducing its members to smaller targets elsewhere in $S$ still leaves those targets as obligations; one has not obtained a closed induction on the smaller progression. The distinction between reachability sufficiency and order-sensitive reductions also appears in [Ansari, Definition 1.3, Theorem 2.1, and Remark 2.1](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf).

The elementary negative control should remain in every search. For $x=27k+20$,

$$
u=(2x-1)/3=18k+13<x,\qquad T(u)=x.
$$

Its possible residues modulo $27$ are $13,4,22$, never $20$. Counting this automatic predecessor as an induction step would falsely declare success for every source.

## 4.2. Canonical dyadic normalization and survivor constraints

**Theorem S4 (proved; the least $S$-member on a dyadic ray).** For every positive $u$ coprime to $3$, there is a unique $j(u)\in\{0,\ldots,17\}$ with $2^{j(u)}u\equiv20\pmod{27}$. Write $u=2^v o$ with $o$ odd and define

$$
\pi(u)=2^{j(o)}o.
$$

Then $\pi(u)$ is the least positive $S$-member on $\{2^t o:t\ge0\}$, merges with $u$, and satisfies

$$
\pi(2^t u)=\pi(u),\qquad \pi(u)\le2^{17}o.
$$

For $x\in S$,

$$
\pi(x)=x/2^{18\lfloor v_2(x)/18\rfloor}.
$$

**Proof.** The powers of $2$ modulo $27$ are the 18 distinct units, with period $18$. The admissible exponents on the odd ray are consequently $j(o)+18t$, $t\ge0$, and the least is $j(o)$. Both $u$ and $\pi(u)$ reach $o$ by even divisions. For $x=2^v o\in S$, $v\equiv j(o)\pmod{18}$, which gives the formula. $\square$

**Interpretation.** An arbitrary merging source $u$ can be normalized to $\pi(u)$, but the useful comparison is $\pi(u)<x$, not merely $u<x$. If $3\mid u$, its dyadic ray never meets $S$. For the automatic odd predecessor above, the exponents are respectively $17,5,11$, so

$$
\pi(u)\ge32u>x,
$$

because $32u-x=549k+396>0$. Dyadic normalization does not repair that false induction step. Full proofs and the lift table are in [Dyadic lifts and the run family](../research_directions/sufficient-set-mergers-2026-12-08/arithmetic/DYADIC_LIFTS_AND_RUN_FAMILY.md), Lemma 1 and Proposition 2.

**Theorem S5 (proved conditional constraints; a least-$S$ counterexample).** If $x$ is the least nonconvergent member of $S$, then $\pi(x)=x$ and $v_2(x)<18$. Every iterate $z=T^t(x)$ satisfies

$$
\pi(z)\ge x,\qquad \operatorname{oddpart}(z)\ge x/2^{17}.
$$

The same conclusions hold for any positive merging source $z$ coprime to $3$.

**Proof.** All iterates of $x$ remain coprime to $3$. If $\pi(z)<x$, minimality makes $\pi(z)$ converge, so its merger with $x$ makes $x$ converge. Combine $\pi(z)\ge x$ with Theorem S4. Applied to $x$, the explicit formula for $\pi(x)$ excludes $v_2(x)\ge18$. $\square$

These are valid guards for a search restricted to hypothetical least counterexamples. They are not monotonicity of $\pi$ along arbitrary trajectories. A useful consequence retains the affine additive correction. For a fixed hypothetical least counterexample $x\in S$, define $n_j=T^j(x)$ for $j\ge0$, use $O_t(x)$ from Chapter 2 for the number of odd inputs before shortcut time $t$, and put $\kappa=\log_2 3$. The exact product identity and $n_j\ge x/2^{17}$ give

$$
\log_2(n_t/x)
=\kappa O_t(x)-t+
\sum_{\substack{j<t\\n_j\text{ odd}}}
\log_2\left(1+\frac1{3n_j}\right)
\le\kappa O_t-t+\frac{2^{17}t}{3x\ln2}.
$$

Hence the inequality

$$
t-\kappa O_t(x)>17+\frac{2^{17}t}{3x\ln2}
$$

would contradict Theorem S5 by forcing $n_t<x/2^{17}$. What is missing is a theorem forcing such drift on every surviving source. The bounded residue correction in $\pi$ does not itself create that drift.

## 4.3. Exact arithmetic for complete fixed-word certificates

**Theorem S6 (proved; inverse endpoint integrality supplies every guard).** Let $d\ge0$ and let $J\in\{E,O\}^d$ be an inverse word containing exactly $k$ occurrences of $O$. Let $C_J\ge0$ be its affine intercept, so

$$
J(z)=\frac{2^d z-C_J}{3^k}.
$$

For every positive integer $z$, the terminal value $J(z)$ is integral if and only if every intermediate value in the prescribed inverse word is integral. In that case all intermediate states are positive and the reversed forward word is actual.

**Proof.** Appending $E$ doubles $C$; appending $O$ at current odd count $k$ replaces it by $2C+3^k$. At a first failed odd inversion the reduced denominator contains $3$. Thereafter a nonintegral value $u/3^j$, with $3\nmid u$, becomes either $2u/3^j$ or $(2u-3^j)/3^{j+1}$. Neither operation cancels the denominator. Thus terminal integrality prevents every earlier failure. An integral $O$ applied to a positive integer has input at least $2$, positive odd output, and reverses an odd shortcut step; $E$ creates an even positive predecessor. $\square$

A fixed forward word similarly is actual at an integer source exactly when its formal endpoint is integral. If a prefix of length $j$ has numerator $A_Px+B_P$, then the full numerator is

$$
A_Q(A_Px+B_P)+2^jB_Q,
$$

where $A_Q$ is odd. Divisibility by the full power of two forces divisibility of every prefix numerator by $2^j$. Integrality of the next branch enforces its stated parity. This result concerns the complete specified word; one sample or an equality of formal rational expressions is not a universal guard certificate.

**Theorem S7 (proved; complete compiler for a fixed pair of words).** Fix forward parity words $U,V$, with affine triples

$$
T_U(x)=\frac{Ax+B}{D},\qquad
T_V(y)=\frac{Cy+E}{F},
$$

where $A,C$ are powers of $3$ and $D,F$ powers of $2$. All pairs $x,y\in S$ satisfying $0<y<x$, both actual words, and $T_U(x)=T_V(y)$ form either the empty set or one arithmetic progression in the plane restricted to an integer interval or ray. The same conclusion is effectively computable after any additional source congruence.

**Proof.** Intersect the two parity cylinders with $S$ by CRT, obtaining unique positive representatives $0<a<27D$, $0<b<27F$ and

$$
x=a+27Di,\qquad y=b+27Fj,\qquad i,j\ge0.
$$

The merger equation becomes

$$
27DF(Ai-Cj)=D(Cb+E)-F(Aa+B).
$$

If the right side is not divisible by $27DF$, there is no solution. Otherwise denote the quotient by $Q$. Put $g=\gcd(A,C)$. If $g\nmid Q$, again there is none. In the remaining case write $A'=A/g$, $C'=C/g$, $Q'=Q/g$. Choose

$$
i_0\equiv Q'(A')^{-1}\pmod{C'},\qquad
j_0=(A'i_0-Q')/C',
$$

with $0\le i_0<C'$; when $C'=1$, use $i_0=0$. All integer solutions are

$$
i=i_0+C'v,\qquad j=j_0+A'v,\qquad v\in\mathbb Z.
$$

The inequalities $i,j\ge0$ give lower bounds on $v$. The condition $x-y\ge1$ is linear and contributes a lower bound, upper bound, no restriction, or an inconsistency. Their intersection is the asserted interval or ray. After shifting its first parameter to zero, write $x=x_0+d_xv$, $y=y_0+d_yv$. An additional source congruence $x\equiv r\pmod m$ is the linear congruence $d_xv\equiv r-x_0\pmod m$; its gcd test gives no solutions or one parameter class, which is intersected with the existing interval. Every step is reversible, proving completeness. $\square$

**Interpretation.** Completeness here quantifies over sources for the fixed words. Enumerating all word pairs is only a semidecision procedure for a particular source: a witness is found if one exists, while indefinite failure says nothing. The implementation and ordinary proof are [the generalized certificate compiler](../research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md) and [sequence_certificates.py](../research_directions/sequence-existence-literature-2026-12-08/sequence_certificates.py).

For a known actual source word followed by a formal inverse arm, a useful direct interface is $y=(Ax+B)/D$, $D>0$, with exact test

$$
Ax+B\equiv20D\pmod{27D},\qquad 0<Ax+B<Dx.
$$

The congruence simultaneously certifies integrality and target membership. It does not replace the source-word cylinder.

## 4.4. Infinite families that really satisfy the contract

**Theorem S8 (proved; the one-run ancestor family).** Let $v\ge3$ and $w>0$ be integers satisfying

$$
w\equiv(-1)^v\pmod4,
\qquad 2^{v-2}w\equiv7\pmod9.
$$

Then

$$
x=\frac{3^vw-1}{4},\qquad y=3\cdot2^{v-2}w-1
$$

belong to $S$, satisfy $0<y<x$, and have $T^v(y)=x$ with exact word $1^{v-2}01$. Their union over $v$ has relative natural density $1/6$ in $S$.

**Proof.** The first condition makes $x$ integral; $4x\equiv-1\pmod{27}$ gives $x\in S$. The second gives $y+1\equiv21\pmod{27}$. For $h=v-2$ and $0\le i\le h$,

$$
T^i(y)=3^{i+1}2^{h-i}w-1.
$$

The inputs for $i<h$ are odd. The last state is exactly $2\pmod4$, so an even step followed by an odd step gives $(3^vw-1)/4$. Finally,

$$
x-y=\frac{3(3^{v-1}-2^v)w+3}{4}>0.
$$

The two congruences select one class $w=w_v\pmod{36}$, with representatives $35,13,11,1,23,25$ as $v\equiv3,4,5,0,1,2\pmod6$. The source progression is

$$
x=x_v+3^{v+2}t,\quad
x_v=(3^vw_v-1)/4,
$$

and its relative density in $S$ is $3^{1-v}$. The classes are disjoint because their exact valuations $v_3(4x+1)=v$ differ. The finite sum through $V$ is $1/6-1/(2\cdot3^{V-1})$. All remaining classes lie in $3^{V+1}\mid4x+1$, a progression whose relative density in $S$ is $3^{2-V}\to0$. This bounds the infinite tail and proves the density claim. $\square$

For a given $x\in S$, this family has the exact test

$$
v=v_3(4x+1),\quad w=(4x+1)/3^v,
\qquad 2^{v-2}w\equiv7\pmod9.
$$

The first class is the peer's calibration:

$$
216t+209\to324t+314\to162t+157\to243t+236.
$$

It reduces the larger source $243t+236$ to the smaller merging source $216t+209$, and covers one ninth of $S$. The density $1/6$ is a density of valid reduction rules, not a density estimate for counterexamples.

A genuine two-arm family, already in the report, is

$$
x=128+1296t,\qquad y=20+216t,\qquad
T^4(x)=8+81t=T^3(y),\quad t\ge0.
$$

The words are $0000$ and $001$. The first source is divisible by $16$; the second follows even, even, odd inputs. Both sources lie in $S$ and $x-y=108+1080t>0$. At $t=0$, the orbit of $128$ runs through powers of two and never visits another $S$-member, yet it merges with $20$ at $8$. Literal smaller-$S$ forward returns would miss this valid certificate.

Another scope control works arbitrarily close to $20$ in the ternary metric. For every $N\ge3$ and $t\ge1$,

$$
x=20+256\,3^Nt,\qquad y=20+192\,3^Nt,
\qquad T^8(x)=T^6(y)=1+9\,3^Nt.
$$

The respective words are $00100010$ and $001000$, with affine maps $(9x+76)/256$ and $(3y+4)/64$. Their exact binary residues and strict size are immediate. These sources do not have the expanding prefix considered next.

## 4.5. Expanding returns, exact exits, and the original remainder

**Theorem S9 (proved; the complete repeated-return cylinders).** Put

$$
F(x)=\frac{81x+65}{64},\qquad W=111100.
$$

A positive integer has initial word $W$ exactly when $x\equiv15\pmod{64}$. For $x\in S$, this is a first return to $S$ and $F(x)>x$. More generally, for an integer $h\ge0$, $W^h$ is actual exactly when $64^h\mid17x+65$. If $t_h\in\{1,\ldots,16\}$ represents $15\,64^{-h}\pmod{17}$, every positive $S$-source with this prefix is

$$
x_h(u)=\frac{27\,64^h(t_h+17u)-65}{17},\qquad u\ge0,
$$

with endpoint

$$
F^h(x_h(u))=\frac{27\,81^h(t_h+17u)-65}{17}.
$$

**Proof.** Substituting $x=64v+15$ gives the intermediate values

$$
96v+23, 144v+35, 216v+53, 324v+80, 162v+40, 81v+20,
$$

so the word and endpoint are actual. Endpoint integrality forces the same source residue. Its residues modulo $27$, starting in $S$, are $20,17,26,26,26,13,20$, proving first return. The identity

$$
17F(x)+65=(81/64)(17x+65)
$$

gives the repeated-word criterion inductively. Since $x\in S$, write $17x+65=27\,64^ht$; integrality of $x$ gives $t\equiv t_h\pmod{17}$, yielding the parameterization. $\square$

The sequence $t_h$ has period four, with values $15,9,2,8$. The next repetition requires $t_h+17u\equiv0\pmod{64}$. Thus there is exactly one continuing residue of $u\pmod{64}$ and 63 exits. Classified by $v_2(t_h+17u)=0,1,2,3,4,5$, the exits number $32,16,8,4,2,1$. The continuing parameters are

$$
u=a_h+64v,\qquad
a_h=(64t_{h+1}-t_h)/17,
$$

with period-four values $33,7,30,56$. This is a complete congruence partition, without a mixing assumption.

For every fixed $h$, the one-run family of Theorem S8 occupies exactly relative density $1/6$ within this repeated-word cylinder: its ternary progression and the dyadic cylinder intersect by CRT, and the same disjoint-sum/tail argument applies. This concerns the initial source. Every integer endpoint $z=F(x)$ with $x\in S$ instead satisfies

$$
v_3(4z+1)=5,\qquad (4z+1)/3^5\equiv1\pmod9,
$$

and fails the one-run criterion. Indeed $3^7\mid17z+65$, while

$$
17(4z+1)=4(17z+65)-3^5.
$$

Division by $3^5$ gives the displayed unit; the criterion at $v=5$ requires unit $2$. Endpoint valuation alone therefore does not create a repeated opportunity to use this family.

**Theorem S10 (proved; five additional endpoint-merger classes).** Let $k=(x-20)/27$. Suppose $x\in S$ has the indicated initial $W^h$ and $k\equiv r\pmod{19683}$. The following five cases give

$$
y=(16384x-c)/19683\in S,\qquad 0<y<x,
$$

by the indicated inverse word from $F^h(x)$:

| $h$ | $r$ | $c$ | Inverse word |
|---:|---:|---:|---|
| 1 | 7594 | 38051 | `OEOOOEEEEOOEOEOOOOOO` |
| 1 | 7767 | 40211 | `OEOOOEEEEOOEOOOEOOOO` |
| 1 | 11669 | 39779 | `OEOOOEEOEEEOEOOOOOOO` |
| 1 | 18435 | 25955 | `OEOOEEEEOEOOEOOOOOOO` |
| 2 | 10285 | 22499 | `OEOOOEEEEOOEOEEOOEOOOOOOOO` |

**Proof.** Compose each displayed inverse word with $F^h$. Its exact affine expression is the stated one. Substituting $x=27k+20$ makes the listed congruence exactly the condition $y\equiv20\pmod{27}$, including integrality. Theorem S6 supplies the actual inverse arm from the actual endpoint. For $x\ge20$ the numerators are positive, and $16384<19683$, $c>0$ give strict size. $\square$

The first class has the complete parameterization

$$
\begin{aligned}
x&=15616847+34012224v,\\
F(x)&=19765073+43046721v,\\
y&=12999359+28311552v.
\end{aligned}
$$

These identities and coefficientwise guards are recorded in [Expanding return cylinders](../research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md), Theorem 2. The same note contains a bounded exhaustive inverse search whose extra ternary budget is $D$, odd budget $4h+D$, and even budget restricted by possible coefficient decrease. It checks whole-cylinder size, including the least source, and retains the unused source classes. The finite counts are:

| $D$ | Classes $3^D$ | Direct search $h=0$ | Expanded counts: $h=1,\ 2,\ 3\text{–}6$ |
|---:|---:|---:|---|
| 6 | 729 | 154 | 154, 154, 154 |
| 8 | 6561 | 1541 | 1541, 1541, 1541 |
| 10 | 59049 | 14425 | 14439, 14442, 14442 |
| 12 | 531441 | 134532 | 134954, 135052, 135054 |

The final entry in each row is the count separately at each of $h=3,4,5,6$. The plateau is a finite observation, not a theorem for larger $h$; excluded classes are not proved to lack other mergers.

An exact common remainder was retained:

$$
x\equiv20\pmod{3^{12}}.
$$

It misses the five displayed classes, the one-run family, and the displayed even two-arm family. Writing $x=20+3^{12}t$ gives

$$
4x+1=81(1+26244t),
$$

so its one-run valuation is $4$ and unit is $1\pmod9$, whereas the criterion requires $4$. Every repeated-word depth still intersects this remainder in an infinite progression by CRT.

## 4.6. Direct-ancestor barriers and a further residual family

**Theorem S11 (proved; odd-inversion barrier near the least member).** Let $N\ge3$, $x>0$, and $x\equiv20\pmod{3^N}$. A direct inverse word ending at a member $y\in S$ and using at most $N-3$ odd inversions satisfies $y\ge x$, irrespective of its number of even inversions.

**Proof.** Write $J(x)=\alpha x-\beta$, with $\alpha=2^d/3^k>0$, $\beta=C/3^k\ge0$. Since $k+3\le N$, $J(x)-J(20)$ is an integer multiple of $27$. Thus $J(20)$ is an integer in $S$, and Theorem S6 makes it positive. Hence $J(20)\ge20$ and $20\alpha-\beta\ge20$, so $\alpha\ge1$. As $x\ge20$,

$$
J(x)-x=(\alpha-1)(x-20)+J(20)-20\ge0.
$$

$\square$

Any finite list of direct inverse words therefore fails to supply a smaller-$S$ ancestor throughout some progression $20\pmod{3^N}$. CRT can also prescribe arbitrarily long expanding prefixes there. The theorem does not constrain two-arm words, as the examples in Section 4.4 demonstrate.

**Theorem S12 (proved; no finite-base proof using only direct ancestors).** Let $B\subset S$ be finite and individually convergent. It is impossible that every $x\in S\setminus B$ has a smaller $y\in S$ with $T^d(y)=x$ for some $d\ge0$.

**Proof.** Strong induction would put every member of $S$ on a forward orbit of some member of $B$. Each such orbit is finite because it reaches the cycle $\{1,2\}$. Their finite union cannot contain infinite $S$. $\square$

With base $20$, the issue already occurs at $47$: its only smaller $S$-member is $20$, whose orbit misses $47$. A complete finite-base strategy must use forward movement or genuine two-arm mergers somewhere. An infinite independently proved base family is outside the theorem's hypothesis.

On the first residual progression $20\bmod3^{12}$, Theorem S11 requires at least ten odd inversions for any direct smaller-$S$ ancestor. The following construction supplies an unbounded family on a proper subset.

**Theorem S13 (proved; a variable-length family in the first remainder).** Let

$$
P=\mathtt{OEOOOEEEOEOEOOEEEOE}.
$$

For integers $r\ge9$, $t\ge0$, $w>0$ satisfying

$$
17+2^{19}t=3^{r-2}w,\qquad2^rw\equiv7\pmod9,
$$

the source $x=20+3^{12}t$ has the smaller $S$-ancestor $y=3\,2^rw-1$, with $T^{19+r}(y)=x$.

**Proof.** Direct composition gives

$$
P(x)=\frac{2^{19}x-1470946}{3^9}
=27(17+2^{19}t)-1=3^{r+1}w-1.
$$

It is positive integral, so the whole prefix is actual. The next $j$ odd inversions give $2^j3^{r+1-j}w-1$, $0\le j\le r$. The terminal congruence supplies $S$ membership. Eliminating $w$ gives

$$
y=\frac{2^{19+r}x-(1451263\,2^r+3^{9+r})}{3^{9+r}}.
$$

At $r=9$ its slope is below one because $2^{28}<3^{18}$, and each increment of $r$ multiplies it by $2/3$. The offset is strictly negative. $\square$

For each $r$, the exact parameter class is

$$
t\equiv(7\,3^{r-2}2^{-r}-17)2^{-19}\pmod{3^r}.
$$

Different $r$ give disjoint valuations. The arbitrary-source test is $b=v_3(17+2^{19}t)\ge7$ and $2^{b+2}(17+2^{19}t)/3^b\equiv7\pmod9$. The entire deeper progression $x\equiv20\pmod{3^{13}}$ fails it because $b=0$. Dropping the size budget is invalid: $r=8,t=383$ gives $x=203541923<211544831=y$. See [Residual inverse family](../research_directions/sufficient-set-residuals-2026-12-08/arithmetic/RESIDUAL_INVERSE_FAMILY.md) for the base path and full progression coefficients.

## 4.7. Descending refinements of all 63 exits

**Theorem S14 (proved; one descending refinement in every exit).** Let $N\ge3$, $h\ge1$ be integers, and let $w\ne111100$ be any six-bit word. Let $r_w$ be its endpoint residue modulo $27$ from a starting residue $20$. Choose the unique $d_w\in\{4,\ldots,21\}$ with $20\,2^{d_w}\equiv r_w\pmod{27}$, and set

$$
j=\lceil h/52\rceil,\qquad k=18j+d_w.
$$

The conditions $x\equiv20\pmod{3^N}$ and actual word $W^h w0^k$ define one nonempty progression modulo $3^N2^{6h+6+k}$. Every source in it satisfies $T^{6h+6+k}(x)\in S$ and $0<T^{6h+6+k}(x)<x$.

**Proof.** All $r_w$ are units, because both shortcut branches preserve coprimality to $3$; order $18$ of $2$ gives $d_w$. Exact parity coding and CRT give the asserted actual source progression.

Put $a=81/64$. Retaining the additive term,

$$
F^h(x)/x=a^h+\frac{65}{17x}(a^h-1)
\le\frac{81}{68}a^h-\frac{13}{68},
$$

because $x\ge20$. The integer inequality $81^{53}<68\,2^{330}$ implies $a^{52}/2^{18}<68/81$, so $F^h(x)<2^{18j}x$. Also $T^6(z)\le(729/64)(z+1)-1<16z$ for $z\ge20$. The six-bit exit endpoint is therefore less than $2^{18j+4}x\le2^kx$. The final actual even run gives strict descent and residue $r_w2^{-k}=20\pmod{27}$. $\square$

**Interpretation.** Requiring the extra $k$ zeros selects exactly one of $2^k$ binary lifts of each exit class. The relative density of these selected refinements within the 63 exits is

$$
\frac1{63}\sum_{w\ne111100}2^{-18\lceil h/52\rceil-d_w},
$$

which tends to zero as $h$ grows. A nonempty refinement of every exit is not a cover of every exit. The simpler actual word $W^h0^{18\lceil h/52\rceil}$ also gives a smaller-$S$ return. Keeping the extra even run fixed at 18 does not: $81^{53}>2^{336}$ makes every actual $W^{53}0^{18}$ source finish above itself.

The common remaining cylinders became

$$
x\equiv20\pmod{3^{13}},\qquad
\text{initial word }W^h0000011.
$$

The immediate even run has exactly five steps, and the next bit after the six-bit exit is odd, so these sources miss the imposed long-even-run rules. For $h\ge15$ they stay strictly above their original start through time $6h+7$: $3^{60}>2^{95}$ gives $F^h(x)>32x$, so even the five following halvings remain above $x$. This finite-prefix statement does not imply nonconvergence or preclude an earlier smaller-source merger. The complete exit analysis is [Post-exit return cylinders](../research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md).

## 4.8. A recursive construction at every ternary depth

The next construction supplies valid families inside arbitrarily deep neighborhoods of $20$. Its exact coverage theorem then shows why this does not solve every source in those neighborhoods.

Start at depth $N=3$ with $P_3=EE$, $D_3=2$, and $P_3(20)=80=27U_3-1$, so $U_3=3$. At each step append $OE^v$, choosing $v=0,6,12$ according as $U_N\equiv0,2,1\pmod3$. The exact recursion is

$$
U_{N+1}=\begin{cases}
2U_N/3,&U_N\equiv0\pmod3,\\
(128U_N-7)/3,&U_N\equiv2\pmod3,\\
(8192U_N-455)/3,&U_N\equiv1\pmod3,
\end{cases}
$$

and $D_{N+1}-D_N=1,7,13$, respectively. The prefix has $k_N=N-3$ odd inversions. Put

$$
r_0(N)=\max(3,2D_N-3k_N).
$$

**Theorem S15 (proved; recursive selected families).** For every integer $N\ge3$ the recursion is defined, $D_N\le2+13(N-3)$, and on $x=20+3^Ns$, with integer $s\ge0$,

$$
P_N(x)=27(U_N+2^{D_N}s)-1
$$

is an actual positive inverse prefix. If integers $r\ge r_0(N)$ and $w>0$ satisfy

$$
U_N+2^{D_N}s=3^{r-2}w,\qquad w>0,\qquad2^rw\equiv7\pmod9,
$$

then $y=3\,2^rw-1$ belongs to $S$, $0<y<x$, and $T^{D_N+r}(y)=x$.

**Proof.** If a base value is $Z=27U-1$, its possible residues modulo $81$ are $80,53,26$. Applying $O$ gives residues $26,8,17$ modulo $27$, respectively. Multiplication by $2^0,2^6,2^{12}$ restores residue $26$. These are precisely the displayed updates, and every base inverse step is positive integral.

For the whole source progression, after $i$ recursive odd inversions the perturbation of the base is $2^{D_{3+i}}3^{N-i}s$. Before each next odd inversion it remains divisible by $3$, so the same guard holds; at $i=N-3$ the perturbation is $27\,2^{D_N}s$. This proves actualness and the prefix identity. Each stage adds at most 13 steps.

The prefix endpoint under the hypotheses is $3^{r+1}w-1$. Its next $j$ odd inverse values are $2^j3^{r+1-j}w-1$, $0\le j\le r$, proving positivity, actualness, and the target formula. Write $P_N(x)=(2^Dx-C)/3^k$, $C\ge0$. The complete expression is

$$
y=\frac{2^{D+r}x-\left(2^rC+3^k(3^r-2^r)\right)}{3^{k+r}}.
$$

The offset is strictly negative. From $r\ge2D-3k$ we obtain $2(D+r)\le3(k+r)$ and therefore

$$
2^{2(D+r)}\le8^{k+r}<9^{k+r}=3^{2(k+r)}.
$$

Its slope is below one, proving strict size. $\square$

For fixed $N,r$, the hypotheses select exactly

$$
s\equiv(7\,3^{r-2}2^{-r}-U_N)2^{-D_N}\pmod{3^r}.
$$

The source progression has step $3^{N+r}$ and the target step is $27\,2^{D_N+r}$. It is nonempty and infinite. The choice $r_*=4+23(N-3)$ always works as a sufficient budget and yields selected certificates of length at most $6+36(N-3)$, with $4+24(N-3)$ odd inversions. These bounds concern the selected class; they are not bounds for a certificate at every source.

For a fixed depth $N\ge3$ and a specified integer parameter $s\ge0$, define $H=U_N+2^{D_N}s$, $b=v_3(H)$, and $w=H/3^b$. The exact eligible-family test is

$$
b+2\ge r_0(N),\qquad2^{b+2}w\equiv7\pmod9.
$$

There are always fixed-$N$ leftovers with $b=0$. Different depths can describe the same certificate: $N=3,r=4$ and $N=4,r=3$ both give $EEOOOO$ and

$$
x=1154+2187v,\qquad y=911+1728v.
$$

The inadmissible choice $N=3,r=3$ instead includes $x=587$, $y=695>x$, so membership alone cannot replace the budget.

Every selected ternary progression intersects every finite binary word by CRT. For $N\ge13$, choosing the word $W^h0000011$, $h\ge15$, gives sources with a direct smaller ancestor while their own orbit stays above the source through $6h+7$. For fixed $N,r$, the direct certificate's length is independent of $h$. Moving its meeting point to the exit lengthens the smaller source's arm by the intervening forward steps. These statements and full source coefficients are in [Recursive prefix families](../research_directions/recursive-sufficient-set-2026-12-08/arithmetic/RECURSIVE_PREFIX_FAMILIES.md).

**Theorem S16 (proved; complete fixed-source coverage of the eligible recursive constructor).** Let $x\in S$, $x>20$, and $M=v_3(x-20)$. Among all depths and all eligible appended runs of Theorem S15, success occurs if and only if the single deepest test $N=M$ succeeds. Explicitly, set

$$
s=(x-20)/3^M,\quad H=U_M+2^{D_M}s,\quad b=v_3(H),\quad r=b+2.
$$

The test is $r\ge r_0(M)$ and $2^rH/3^b\equiv7\pmod9$. Every successful depth gives the same complete inverse word and the same target. If $3\mid U_M$, every eligible depth fails.

**Proof.** Put $e_N=v_3(U_N)$ and $M_N=N+e_N$. First,

$$
e_N\le r_0(N)-3.
$$

Indeed, the formal affine map $P_NO^{r_0(N)}$ has slope below one and negative offset, so its value at $20$ is below $20$. If $e_N\ge r_0(N)-2$, that same value is an actual positive integer $3\,2^{r_0(N)}w-1\ge23$, a contradiction.

At any successful depth, the valuation of $H_N=U_N+2^{D_N}s$ is $r-2>e_N$. Therefore $v_3(s)=e_N$ and

$$
v_3(x-20)=N+e_N=M_N.
$$

If $e_N>0$, the next update is $U_{N+1}=2U_N/3$, appending only $O$ and decreasing $e_N$ by one. If $e_N=0$, $M_N=N$ and the next $M$ is at least $N+1$. Thus $M_N$ is nondecreasing, and a nonempty interval on which $M_N=M$ ends at $N=M$.

Suppose depth $N$ succeeds and put $d=M-N=e_N$. Along those $d$ updates,

$$
P_M=P_NO^d,\quad D_M=D_N+d,\quad k_M=k_N+d,\quad
H_M=(2/3)^dH_N.
$$

The forced run at $M$ is $r'=r-d$, with unit $w'=2^dw$. The preceding bound gives $r'\ge3$; also $2D_M-3k_M=2D_N-3k_N-d$, so $r'\ge r_0(M)$. Its unit test is unchanged and $P_NO^r=P_MO^{r'}$. This proves the collapse. The converse is immediate. If $3\mid U_M$, the source parameter $s$ is a unit, so $H$ is a unit and its forced run is $2<r_0(M)$.

Finally, depths $N>M$ cannot rescue the source even if one attempts to use the prefix beyond its prescribed progression. The affine identity gives

$$
P_N(x)+1=
\frac{3^NU_N+2^{D_N}(x-20)}{3^{N-3}}.
$$

Its valuation, if the prefix is integral, is $M-N+3<3$. An appended run $O^r$, $r\ge3$, ending in $S$ would require that valuation to equal $r+1\ge4$, since $v_3(y+1)=1$. This is impossible. $\square$

**Interpretation.** “A family at every depth” does not give infinitely many independent attempts for one source. On a constant-$M$ interval, increasing depth merely moves odd inversions from the appended run into the prefix. The theorem quantifies over all eligible run lengths, not merely the convenient $r_*$.

The recurrence gives

$$
D_{17}=118,\qquad
U_{17}=50648833853554746743572187667\equiv3\pmod9.
$$

Consequently every source with

$$
v_3(x-20)=17
$$

fails the entire eligible EE-seeded constructor. This is an infinite exclusion theorem for that construction. It does not exclude other inverse words, shorter runs outside the stated sufficient budget, or forward/two-arm mergers.

The annulus consists of two classes $x\equiv20+u3^{17}\pmod{3^{18}}$, $u=1,2$. Either class intersects any prescribed finite binary word in one infinite progression. In particular the unresolved stress sources can have $W^h0000011$ for any $h\ge15$. Full details are in [Exact source coverage](../research_directions/recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md), Theorem 2 and Corollaries 3.1–3.2.

## 4.9. Six calibrated returns on the excluded annulus

The later calibration chose the least positive source for each $h\in\{15,16,53\}$ and $u\in\{1,2\}$ satisfying the exact annulus unit condition and initial word $W^h0000011$. It followed at most 5,000 actual steps, stopping at the first smaller-$S$ return or an earlier meeting with the orbit of $20$.

All six first events were smaller-$S$ forward returns; none was an earlier meeting with the orbit of $20$. The target arm was therefore empty.

| $(h,u)$ | Return time $t$ | Odd inputs $o$ | Extra binary depth $t-(6h+7)$ |
|---|---:|---:|---:|
| $(15,1)$ | 120 | 75 | 23 |
| $(15,2)$ | 128 | 80 | 31 |
| $(16,1)$ | 117 | 72 | 14 |
| $(16,2)$ | 123 | 75 | 20 |
| $(53,1)$ | 397 | 249 | 72 |
| $(53,2)$ | 460 | 290 | 135 |

**Theorem S17 (proved extension of six finite certificates; complete progression for each recorded word).** Let $(x_0,y_0)$ be any of these recorded source/return pairs, and let its word have length $t$ and odd count $o$. For every integer $v\ge0$,

$$
X=x_0+3^{18}2^tv,\qquad
Y=y_0+3^{18+o}v
$$

satisfy the same actual word, the same source annulus unit, and $T^t(X)=Y\in S$, $0<Y<X$.

**Proof.** The source increment is divisible by the complete parity modulus and by $3^{18}$. Its endpoint increment is exactly $3^{18+o}$, preserving target membership. Every recorded base has $0<y_0<x_0$ and the exact integer inequality $3^o<2^t$. These two comparisons prove strict size for all $v\ge0$. $\square$

Each family covers one of $2^{t-(6h+7)}$ binary refinements of its original input class. “First return” applies only to the six least sources; the other lifts have a return by that time. No trajectory after the first certificate was needed, and convergence of the smaller target was not established by this calibration alone. Exact integers, words, and progression coefficients are in [the calibration note](../research_directions/annulus-forward-mergers-2026-12-08/TWO_ARM_ANNULUS_CALIBRATION.md) and [calibration.json](../research_directions/annulus-forward-mergers-2026-12-08/calibration.json).

## 4.10. Coordinates that preserve the original source

**Theorem S18 (proved; normalized coordinates for any expanding block).** Let a nonempty word $V$ have affine map $(Az+B)/D$, where $A>D$, and put $g=A-D$. For $h\ge1$ and positive integer $x$, the word $V^h$ is actual exactly when $D^h\mid gx+B$. In that case

$$
q=(gx+B)/D^h>0,\qquad
x=\frac{D^hq-B}{g},\qquad
T^{h|V|}(x)=\frac{A^hq-B}{g}.
$$

**Proof.** Affine iteration gives

$$
T_{V^h}(x)=\frac{A^h(gx+B)-BD^h}{gD^h}.
$$

Both $A$ and $g$ are odd and hence invertible modulo $D^h$, a power of two. Terminal integrality is therefore equivalent to the displayed divisibility, and the forward integrality argument preceding Theorem S7 supplies every guard. $\square$

For fixed $x$, the number of repetitions is at most $\lfloor v_2(gx+B)/|V|\rfloor$. Infinite repetition by one ordinary integer would require $gx+B=0$, the negative rational fixed point. Arbitrarily long finite realizations obtained by varying $x$ do not produce one positive infinite realization.

**Theorem S19 (proved; exact coordinates for the annulus and the exit).** Fix an integer $h\ge1$ and $u\in\{1,2\}$. The positive sources in the exact annulus unit class with actual word $W^h0000011$ correspond exactly to positive integers $q$ satisfying

$$
\begin{aligned}
64^hq&\equiv65\pmod{17},\\
81^hq&\equiv33\pmod{128},\\
64^hq&\equiv405+17\,3^{17}u\pmod{3^{18}}.
\end{aligned}
$$

Their source and post-exit endpoint are

$$
x=\frac{64^hq-65}{17},\qquad
z_h=\frac{9\,81^hq+2135}{2176}.
$$

Moreover $v_3(q)=4$. Writing $q=81r$ gives

$$
x=\frac{81\,64^hr-65}{17},\qquad
z_h=\frac{3^{4h+6}r+2135}{2176},\qquad3\nmid r,
$$

with complete guards

$$
\begin{aligned}
r&\equiv5\,64^{-h}\pmod{17},\\
r&\equiv33\,81^{-(h+1)}\pmod{128},\\
r&\equiv(5+17\,3^{13}u)64^{-h}\pmod{3^{14}}.
\end{aligned}
$$

**Proof.** Apply Theorem S18 with $(A,B,D,g)=(81,65,64,17)$. The seven-step exit has affine map $G(z)=(9z+160)/128$ and cylinder $z\equiv96\pmod{128}$. Substituting the block endpoint gives the second congruence; source integrality gives the first and the exact annulus gives the third. CRT applies because the three moduli are coprime. The third condition has exact valuation four, since $405=5\cdot81$ and the additional term is divisible by $3^{17}$. Divide it by $81$ and substitute $q=81r$ to obtain the formulas and guards. $\square$

In particular,

$$
v_3(2176z_h-2135)=4h+6.
$$

The guard dependence on $h$ has period $8\cdot3^{12}=4251528$: the relevant orders are $4$ for $64\pmod{17}$, $8$ for $81\pmod{128}$, and $3^{12}$ for $64\pmod{3^{14}}$, the last following from $v_3(64^j-1)=2+v_3(j)$. The size factors $64^h$ and $81^h$ do not repeat. These coordinates simplify exact residue bookkeeping while retaining the original target $x$; descent below $z_h$ alone is insufficient. See [Generalized certificates, Sections 3–4](../research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md).

## 4.11. Necessary budgets and the role of ancestor languages

**Theorem S20 (proved necessary conditions; post-prefix length and odd budgets).** Suppose the positive integer $x$ has actual prefix $W^h$, with integer $h\ge1$. If $0<y<x$ is an integer, $d,t\ge0$ are integers, and $T^d(y)=T^{6h+t}(x)$, then

$$
81^h<2^{6h+t+d},\qquad t+d\ge\lfloor h/3\rfloor+1.
$$

If the longer prefix $W^h0000011$ is actual, put $z_h=T^{6h+7}(x)$. If $T^d(y)=T^\sigma(z_h)$ for an integer $\sigma\ge0$ and the $y$-arm has $k$ odd inputs, then

$$
2^\sigma(3/2)^k>
A_h,\qquad A_h=\frac{3^{4h+2}}{2^{6h+7}}.
$$

**Proof.** Every positive step satisfies $n/2\le T(n)\le2n$, while $F^h(x)>(81/64)^hx$. Comparing the two arms gives the first strict inequality. Since $(81/64)^3>2$, the integer length bound follows.

For the second assertion, $z_h=A_hx+B_h$ with $B_h>0$. Odd steps satisfy $T(n)+1=\frac32(n+1)$ and even steps satisfy $T(n)+1\le n+1$. Hence

$$
T^d(y)+1\le(3/2)^k(y+1)\le(3/2)^kx.
$$

On the other arm, $T^\sigma(z_h)+1>z_h/2^\sigma>A_hx/2^\sigma$. Combine the bounds. $\square$

The immediate post-exit meeting requires at least three odd inputs when $h=15$ or $16$, and at least 25 when $h=53$. Fixed odd budget and fixed extra forward delay cannot cover unbounded $h$, even with unrestricted even runs. These conditions do not restrict an earlier meeting during the original expanding stretch.

Stérin's [*Binary expression of ancestors in the Collatz graph*, Theorem 1](https://arxiv.org/pdf/1907.00775v4) constructs a regular language for the ancestors of a fixed descendant $z$ with exactly $k$ odd operations and arbitrarily many even operations. Intersecting it with the regular conditions $y\equiv20\pmod{27}$ and $0<y<x$ gives an exact emptiness test for fixed $(x,z,k)$. A finite union handles a bounded odd budget. It neither chooses a successful meeting point nor proves a sufficient budget for every source.

The displayed construction has $2^k3^{k(k-1)/2}$ branches and alphabetic width $O(2^k3^{k(k+1)/2})$. At $k=25$, indiscriminate expansion is not a promising next experiment. This is a cost of the explicit construction, not a complexity lower bound on every implementation. Small complete pilots, lazy filtering, and reusable source families may be useful. The project has specified this language intersection, but has not implemented a uniform ancestor-language engine or proved its eventual success. See [Inverse and sufficient sets](../research_directions/sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md).

## 4.12. Rational centers, refined anchors, and the early search

The normalized endpoint has increasing ternary agreement with a fixed rational number. This is useful uniform guard information. It is not yet a mechanism forcing a smaller ancestor.

**Theorem S21 (proved assessment lemma; uniform inverse guards).** Let $z$ be a positive integer and let $a$ be rational with denominator coprime to $3$. Suppose $v_3(z-a)\ge m$ for an integer $m\ge0$. Let $J(z)=(2^dz-C)/3^k$ be an inverse word with $k+3\le m$. Then $J(z)\equiv20\pmod{27}$ if and only if $J(a)\equiv20\pmod{27}$. Here the rational congruence includes $3$-adic integrality. When it holds, $J(z)$ is an actual positive $S$-ancestor of $z$.

**Proof.** Their difference is $2^d3^{-k}(z-a)$, divisible by $27$ in the $3$-adic sense. For the integer input $z$, the only possible denominator of $J(z)$ is a power of $3$. Its $3$-adic integrality therefore makes it an ordinary integer. Apply Theorem S6. $\square$

For the common post-exit center $a=2135/2176$ and $k+3\le4h+6$, its uniform guard is the finite congruence

$$
H:=2135\,2^d-2176C
\equiv20\cdot2176\cdot3^k\pmod{3^{k+3}}.
$$

Set $\eta=H/3^k$. Exact subtraction from the original source gives

$$
2176(x-J(z_h))=
\left(81\,2^{6h+7}-2^d3^{4h+6-k}\right)r-8320-\eta.
$$

The intercept $\eta$ can be negative and must be retained. The ratio of leading coefficients is

$$
\rho=2^{d-6h-7}3^{4h+2-k}.
$$

For $\rho<1$, checking the exact size inequality at the least admissible $r$ in a class proves it throughout that class. The stronger condition $\rho\le1/2$, $h\ge1$ suffices for all $r\ge1$: the coefficient difference is at least $81\,2^{6h+6}$, whereas

$$
\eta\le2135\,2^d/3^k
\le\frac{2135}{3^{4h+2}}2^{6h+6}<3\,2^{6h+6}.
$$

Thus the difference exceeds $78\,2^{6h+6}-8320>0$. The candidate $k=4h+3$, $d\le6h+7$ with the guard would have $\rho\le1/3$. Its odd excess is just one, so Theorem S26 rules it out on the full stress classes for $h\ge15$.

**Theorem S22 (proved conditional criterion; an early-clock uniform reduction).** Fix an integer $c\ge1$. Let $a_c=F^c(20)$. Consider all positive integers $x$ with $v_3(x-20)=17$ and actual prefix $W^c$. Let an inverse word $J$ have $k\le4c+14$ odd inversions and total length $d$, and suppose $J(a_c)\equiv20\pmod{27}$. Put

$$
s=J(a_c),\qquad \rho=2^{d-6c}3^{4c-k}.
$$

If $\rho<1$ and

$$
\rho(x_{\min}-20)+s<x_{\min},\qquad x_{\min}=20+3^{17},
$$

then every such source has the actual smaller-$S$ ancestor $J(F^c(x))$ of $F^c(x)$. The same conclusion holds when $\rho=1$ and $s<20$. A sharper test can use the least admissible CRT source in each unit class instead of $x_{\min}$.

**Proof.** The full annulus gives

$$
v_3(F^c(x)-F^c(20))=4c+17.
$$

Theorem S21 supplies uniform integrality, positivity, and $S$ membership. Affine composition gives

$$
J(F^c(x))=\rho(x-20)+s.
$$

For $\rho<1$, the difference from $x$ decreases as $x$ increases, so its negative value at the lower bound proves strict size. The equality-slope case has constant displacement $s-20<0$. $\square$

**Interpretation.** One successful fixed $c$ and word would handle every stressed prefix with $h\ge\max(c,15)$, using an earlier meeting point. Theorem S26 below rules out such a word on the full stress classes. The center $F^c(20)$ need not be an actual iterate of $20$: it is an affine rational anchor. Actualness belongs to $x$ and its proved prefix.

The fixed center $a_*=-65/17$ gives only $v_3(F^c(x)-a_*)=4c+4$, hence the weaker guard range $k\le4c+1$. In particular a word with $k=4c+1$, $d\le6c$, and $J(a_*)\equiv20\pmod{27}$ would have $\rho\le1/3$ and be smaller, since

$$
J(F^c(x))=\rho(x+65/17)+J(a_*)
<\tfrac13(x+65/17)<x.
$$

The refined anchor retains thirteen extra ternary digits. Similarly the post-exit anchor $G(F^h(20))$ has precision $4h+19$, allowing uniform guards through $k\le4h+16$, compared with $k\le4h+3$ at $2135/2176$.

The December 9 pilot explored inverse words through length 30. At $-65/17$, it retained 8,912 states at depth 30 and found 1,999 terminal-$S$ records over all depths, none with a contracting coefficient at its smallest supported early clock. Equality was the original reverse cycle $(EEOOOO)^c$, returning $x$ unchanged.

The refined-center pilot used $c=1,\ldots,5$, full guard range $k\le4c+14$, and the same length bound. Terminal-$S$ counts were $1991,1983,2002,1998,1999$, respectively. None had $\rho<1$. All equality-slope records had $J(a_c)=20$, so none gave a decreasing displacement. Both exact-annulus CRT bases were prepared for the size check, but no strict-contraction candidate reached it.

These are exact nonfindings for the specified clocks, lengths, and uniform one-word scope. They do not exclude finer ternary partitions, larger clocks, longer words, nonperiodic word families, or later mergers. The checked driver and receipt are [bounded_center_probe.py](../research_directions/strategy-assessment-2026-12-09/bounded_center_probe.py) and [bounded_center_probe.json](../research_directions/strategy-assessment-2026-12-09/bounded_center_probe.json); proofs and exact search scope are in [POST_REPORT.md](../research_directions/strategy-assessment-2026-12-09/POST_REPORT.md) and [the review](../research_directions/strategy-assessment-2026-12-09/REVIEW.md).

The simplest repeating center macro supplies no additional gain: $OOEEEEE(EEOOOO)^h$ applied at the exit just reconstructs $x$. A small exact rational-center check found 16 admissible seven-letter inverse prefixes from $2135/2176$. Of their terminal centers, only $-65/17$, $1/17$, and $71/17$ are periodic under the natural shortcut map on rationals with odd denominator. Their cycles have length/odd-count pairs $(6,4)$, $(7,2)$, and $(31,18)$. The two positive cycles have expanding inverse multipliers; the negative cycle reproduces the original density. This limits the obvious closed-macro construction, not all source-dependent inverse arguments.

## 4.13. What a complete resolver must prove

The arithmetic above can close individual leaves of a search. A proof needs a precise statement that every initial source reaches a closed leaf, or that every infinite unresolved branch fails to represent a positive integer.

A source-preserving resolver should retain the original $x$ or its exact parameter domain, the actual accumulated forward word or block coordinate, ternary and binary guards, the entire remaining parameter range, and the original target inequality. A split into residue classes must retain every nonempty alternative. A leaf can close by an independently proved convergent base, an actual merger with such a base, or a smaller-$S$ certificate satisfying the exact compiler conditions.

**Theorem S23 (proved implication; complete resolver criterion).** Suppose every $x\in S$ belongs to an initial resolver domain. Suppose its transitions preserve the actual-source meaning of states, cover every source represented by each nonterminal state, and leave no unresolved terminal state. Suppose every terminal certificate proves convergence independently or supplies an actual merger with an $S$-member smaller than the original source $x$. Finally suppose no infinite resolver path represents one fixed positive source. Then Collatz holds.

**Proof.** Fix $x\in S$. Coverage and sound transitions preserve a resolver path for that source; termination and the no-dead-end condition produce a valid terminal certificate. Well-founded induction on the ordinary size of the source now proves convergence of every member of $S$, as in Theorem S2. Theorem S1 finishes the argument. $\square$

Termination is a premise, not a consequence of having finite local operations. A well-founded rank can establish it, but a system permitting weak transitions must also exclude an infinite path consisting only of weak transitions. Theorem R9 in Chapter 7 states and proves that general weak/strict transition criterion. Conversely, requiring a finite complete cover of every infinite-adic branch can be stronger than necessary: it is also legitimate to prove that all infinite unresolved branches are unrealizable by ordinary positive integers. The exact valuation countdown for repeated $111100$ is one example of such an exclusion. No forcing theorem presently reduces every unresolved Collatz branch to that one word or to an already controlled symbolic class.

The original objective of covering both annulus classes at a fixed early clock is impossible by Theorem S26 below. The global objective remains Theorem S2 or an appropriate closed-domain variant of S3. We now derive restrictions on a least counterexample and a smaller source that succeeds on an explicit family at every depth.

## 4.14. Which prefixes can a least counterexample have?

An actual orbit supplies a different test at every time. Suppose $x$ is the least nonconvergent member of $S$. Write $U$ for the first $t$ parities, $k$ for its odd count and $z=T^t x$. A competing word $V$ of length $d$ with $l$ odd inputs has formal map $T_V(y)=(3^l y+B_V)/2^d$. Its **terminal address** is $T_V(20)$ modulo $3^{l+3}$, with powers of two inverted modulo this power of three. Matching the address of $z$ makes the inverse start an integer in $S$ by Theorem S6. Minimality then forces $y\ge x$.

**Theorem S24 (the correction product and a shortest word).** On a single positive shortcut orbit the product of $1+1/(3v)$ over any set of distinct odd states $v$ coprime to three and at least $3\cdot2^{69}$ is below $5/4$. Suppose the $t$ inputs in $U$ are distinct and its odd inputs satisfy this height hypothesis. If $T_V(20)\equiv z\bmod 3^{l+3}$, then

$$
\frac{3^l}{2^d}<\frac54\,\frac{3^k}{2^t}.
$$

Among all words with $k$ odd inputs and the address of $U$, the actual word is shortest. Among these shortest words it uniquely maximizes the numerator offset.

**Why the product matters.** Bounding every correction by a constant slightly larger than one would introduce an uncontrolled power of $t$. Instead, [report §52](../research_report/sections/december_least.tex) bounds the sum of their logarithms by $21/100$ over the whole set. In each interval of $3\cdot2^j$ consecutive integers, sort states by the odd count during the next $j$ steps. Each word allows at most two starting units. Each fixed count puts the endpoints in a shorter interval when the multiplier is small. Take the better of the word count and the recursive interval bound. At most $j$ states immediately preceding cycle entry need removal to make $T^j$ injective, charged once over all counts. The [exact recurrence and tail estimate](../research_directions/survivor-constraints-2026-12-12/SHORTEST.md) prove the uniform bound. The height hypothesis may be kept explicit, or deduced for a counterexample from the published verification below $2^{71}$ discussed in Chapter 3.

Now $x\le y\le 2^dz/3^l$, while the product gives $z<(5/4)x3^k/2^t$. These two inequalities prove the claim. With $l=k$, shortening the word by even one step gains a factor two. At tied length a larger offset lowers $y$. Equal offsets force $y=x$, whose actual word is unique. The test must hold at **all** eligible prefixes of the same source.

## 4.15. Why an early meeting cannot cover the stress classes

Return to $W=111100$ and put $A=6h+7$. The exact annulus has two units, specified by

$$
X_u=20+u3^{17},\qquad x\equiv X_u\pmod{3^{18}},\qquad u=1,2.
$$

Assume $h\ge15$ and the actual prefix $W^h0000011$. A smaller-$S$ meeting means $T^a x=T^b y$ with $0<y<x$ and $y\in S$. A bound on $a$ leaves $b$ unrestricted.

**Theorem S25 (density with no bound on the incoming arm).** On any infinite positive progression with a fixed actual word of length $A$ and odd count $B$, the relative natural density admitting a smaller-$S$ meeting through time $A$ exists and is computable. Extend each meeting to time $A$ on the source. For each inverse word of length $d$ with $k$ odd inversions at the resulting endpoint, write $y=\rho x+\beta$, where $\rho=2^{d-A}3^{B-k}$. Retain $\rho<1$, or $\rho=1$ and $\beta<0$. The answer is the increasing limit of finite unions of the resulting integrality and membership congruences in the progression parameter.

**Why infinite incoming lengths are legitimate.** The fixed-pair compiler alone only proves the finite part. In a block $H\le x<2H$ with $H=2^m$, count distinct endpoints from $y\le2H$ after at least $\lfloor m/4\rfloor$ steps. Up to height $4H^{1+1/2000}$ there are $O(mH^{0.995})$ of them by the [late endpoint lemma](../research_directions/survivor-constraints-2026-12-12/LATE.md). The map from $x$ to its endpoint is injective. Shorter words cost at most $2^{m/4}$ in rounding errors. For positive excess $q=k-B$, the sum of the remaining congruence weights at $q$ is bounded by a progression-dependent constant times $((8/3)^{8/5}/5)^q$. The base is strictly below one. This controls the discarded tail while finite unions handle overlaps exactly.

**Theorem S26 (delay even after more odd steps).** Fix $h,u$ as above and prescribe $n\ge0$ more odd steps. One may further fix any finite binary continuation. For **every** meeting through $a\le A+n$,

$$
o_b(y)-o_a(x)\ge \max\{21,v_3(x-X_u)-2\}.
$$

The relative natural density of sources with any such meeting is strictly below $\delta_1=0.009$ for unit one and $\delta_2=0.024$ for unit two. With no further continuation the same upper bounds hold as upper limits in $[2^m,2^{m+1})$ for varying $h+n\le m/2000$ with $h\ge15$.

**How to use the bound.** For $n=0$, [§§53–55](../research_report/sections/december_density.tex) use the two small anchors $X_u$ to force excess and then count the permitted inverse congruences using S25. At the first $4h+2+15$ odd inversions from the padded exit the depth must already be at least $A+27$. [The extended calculation](../research_directions/affine-coalescence-2026-12-12/DELAYS.md) treats all $n$ by removing the odd run in the inverse calculation. The finite center, anchor and residue tables are proof inputs. They are documented in the [survivor](../research_directions/survivor-constraints-2026-12-12/CHECKS.md) and [delay](../research_directions/affine-coalescence-2026-12-12/CHECKS.md) checks.

Fix $h$ and any proposed deadline $f(h)$. Choose $n$ so that $A+n\ge f(h)$. S26 leaves infinitely many integers without a meeting by that deadline. Even at $h=15$ the moving bound gives infinitely many inputs needing more than $\lfloor\log_2(x)/2000\rfloor$ source steps, with infinite waiting allowed. Thus the premises of S22 cannot hold on the full family.

There is a useful check in the opposite direction. If $h\ge45$ and we count **all** $2^{6h}$ refinements after the exit, a fraction of at least $1-e^{-0.03h}$ have a smaller-$S$ meeting by $12h+7$. Indeed $x>64^h$, the exit value is below $(81/64)^h x$, and $R\le3.3h$ odd inputs in the next $6h$ steps suffice. Lift the endpoint into $S$ by at most 17 doublings. The ratio to $x$ is below $2^{18}3^{7.3h}2^{-12h}<1$. Hoeffding's inequality gives the stated fraction. An all-odd refinement can remain exceptional at each $h$. This explains how high coverage and unbounded delays coexist.

## 4.16. Choose a smaller source before looking at the continuation

**Theorem S27 (a comparison for every repetition count).** For $h\ge1$ and any $x\in S$ with actual prefix $W^h0000011$, define

$$
p=(9x-103)/16,\qquad Z=T^A x,\qquad Y=T^{A-4}p.
$$

Then $0<p<x$, $p\in S$ and $Z=3Y+2$. There is no annulus restriction.

**Proof.** The companion $v=(x-14)/3$ has residue 43 modulo 64 when $x$ has residue 15. Its word $110101$ sends it to $(81v+101)/64=(F(x)-14)/3$. This preserves the relation across each expanding block. Four steps from the initial $v$ give $p$. Its formula proves positivity and strict size, and $9\cdot20-103\equiv16\cdot20\bmod27$ proves membership. At the exit the source and companion residues are 96 and 70 modulo 128. The words $0000011$ and $0110000$ send the states $r$ and $(r-14)/3$ to $(9r+160)/128$ and $(3r-32)/128$. Substitution gives $Z=3Y+2$. $\square$

Write $n=v_2(Z+1)=v_2(Y+1)$. Both paths take $n$ odd steps, preserving the relation. The new companion $Y_n$ is even. There are exactly two possibilities.

| $Y_n$ | Source continuation | Pair two steps later, source first |
|---|---|---|
| $4k+2$ | $1^n00$ | $3k+2,\ 3k+2$ |
| $4k$ | $1^n01$ | $9k+2,\ k$ |

For example, the first row follows by halving $12k+8$ twice and applying one even and one odd step to $4k+2$. The actual equality is $T^{A+n+2}x=T^{A+n-2}p$. The original clocks differ by four.

The merger in the first row is [Hercher's Lemma 9](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf#page=5) applied to $u=2Y+1$ with $k=n+1$. Indeed $T(u)=Z$ and $u$ has $k$ odd steps followed by two halvings. His identity gives $T^{k+2}u=T^{k+1}Y$. The [comparison](../research_directions/related-work-notes-2026-12-12/03-hercher.md) separates this identity from S27's construction of a smaller $p$ in the same section. The second row has only one halving on the source arm, so that lemma gives no merger there.

**Theorem S28 (waiting after an exact run).** Fix $h,n$ and any ternary class refining $20\bmod27$. On the resulting progression with exactly $n$ additional odd steps, the fraction missing $T^{A+n+t}x=T^{A+n-4+t}p$ has relative natural density between $c/\sqrt t$ and $C/\sqrt t$ for $t\ge1$, with absolute positive constants. Exactly half succeed at $t=2$.

**Proof.** With ternary modulus $3^a$, the source step is $3^a2^{A+n+1}$, since the first even input is fixed. Thus $P=Y_n/2$ runs with odd step $3^{a+4h+1+n}$. Its parity gives the two rows equally often. After one step the pair is $3P+1,P$. Apply Theorem D10 in Chapter 6 to the remaining $t-1$ steps. On a failed binary class the nonzero affine difference vanishes at most once, contributing zero density at fixed $t$. The first-step pair is distinct. $\square$

On an interval of $M$ successive parameters the failure fraction is $O(t^{-1/2}+2^t/M)$. On the annulus with $h\ge15$, let $\mu$ be the earliest possible source clock over **all** smaller members of $S$. Subtracting S26 gives relative density at least $1-\delta_u-C/\sqrt t$ for $A+n<\mu\le A+n+t$, and at least $1/2-\delta_u$ for $t=2$. No independence is needed.

## 4.17. Why the remaining pair is a global problem

Write $a\sim b$ if the two trajectories intersect at any two nonnegative times. For $k=2$, the remaining pair $2,20$ reaches one after one and six steps respectively. Both converge, yet the two-cycle keeps them out of phase forever. [Two actual annulus examples](../research_directions/affine-coalescence-2026-12-12/BRIDGE.md) show the same effect at $h=15$.

**Theorem S29 (unrestricted intersection).** Each of the following statements is equivalent to Collatz.

1. $k\sim9k+2$ for every positive $k$.
2. $v\sim3v+2$ for every positive $v$.

**Proof.** Convergence implies the first statement. Starting from $v,3v+2$, strip their common initial odd run. The two rows above prove that the first statement implies the second.

Assume the second and choose the least nonconvergent positive $m$ coprime to three. Such a unit would exist if Collatz failed, by taking one odd step. It must be odd and greater than one. If $m=3v+2$, then $v$ is smaller and nonconvergent. If $3\mid v$, use the smaller unit $2v+1$ mapping to $m$ instead. In the remaining case $m\equiv1\bmod3$, put $v=(2m-2)/3$. Now $3v+2=2m$, so $v$ is nonconvergent. Its odd part $z$ is at most $v/2$ because $v$ is even. The unit $(3z+1)/2\le m/2$ contradicts minimality again. $\square$

For any fixed clock bound $D$, take $k$ in the positive multiples of $2^D$. Through time $D$, one arm only halves, while the other has a positive constant term $T^t(2)$. Each time pair can give equality for at most one $k$. Thus a finite list of time pairs cannot suffice. The [global equivalence](../research_directions/affine-coalescence-2026-12-12/GLOBAL.md) concerns every positive $k$. The stress program can keep the exact restrictions on $k$ inherited from $x$, or switch to another smaller member of $S$. This is why the restriction to actual sources matters.

## 4.18. A first-return map on the cycle visits

A visit to $S$ need not be a return. Take $x=20$. It goes to $10,5,8,4,2,1$ and never visits $S$ again. On the other hand,

$$
47\to71\to107\to161\to242\to121\to182
$$

goes from one member of $S$ to another in six steps. Neither example requires a nontrivial cycle. The issue is how to decide when to stop searching without a known period.

**Theorem S30 (Lean-verified first returns).** Every positive $x$ reaches $\{1\}\cup S$ in at most $R(x)$ shortcut steps for the rank below. From $x\in S$, take one step before running the search. This gives the first **positive** return or a proof that there is no return, within $1+R(Tx)$ steps. On visits belonging to nontrivial positive cycles the result is always a member of the same cycle in $S$. The resulting self-map preserves periodicity. Conversely any positive loop of the return evaluator gives a nontrivial shortcut cycle.

**Proof.** For residues with $f=2,1,0$ in the table in Section 4.1 use $R(x)=48x,28x,16x$ respectively. For residues $5,10,16$ use $64x$, and for multiples of three use $128x$. Use $1,0,2+v_2(x+1)$ at residues $13,20,26$ respectively. These last three ranks are bounded by $4x$ for positive $x$.

Outside the last three residues, let $w,w'$ be the current and following weights, using 4 as an upper weight for the last three. Checking residues modulo 54 gives $w'<2w$ on even steps and $5w'<3w$ on odd steps. For odd $x>1$ we have $T(x)\le5x/3$. Thus the rank strictly decreases. Residue 13 leads to 20. At 26 an even step leads to 13, and an odd step keeps the residue but removes one factor of two from $x+1$. The rank therefore decreases until a stop.

Reaching one precludes any later visit to $S$. A nontrivial cycle cannot reach one. Its next visit occurs at or before any given positive period. Subtracting this first gap from the period and repeating recovers all visits. Conversely the positive gaps along a return loop add to a shortcut period. The trivial cycle never visits $S$. $\square$

**Using the formalization.** The [Lean 4.37.0-rc1 project](../lean/README.md) proves the conclusion of S1 for both time conventions. The proof of `reaches_one_iff` justifies compressing the ordinary map. The type `CycleVisit` carries the hypotheses that a point lies on a nontrivial shortcut cycle and belongs to $S$. The function `enter` finds the first visit from any point of such a cycle. The function `cycleStep` maps `CycleVisit` to itself. Proofs are erased during execution.

For concrete inputs use `next?`, the evaluator that requires no period witness. It rejects inputs outside $S$. On $S$ it returns `none` exactly when there is no later visit. A positive loop of `jumps` exists exactly when a nontrivial shortcut cycle exists, by [the formal loop theorem](../lean/Collatz/Loops.lean). A single successful return says nothing about periodicity.

```lean
import Collatz
open Collatz
#eval next? 47    -- some 182
#eval gap 47      -- 6
#eval next? 20    -- none
#eval jumps 2 74  -- none, since 74 returns to 20
```

The rank may increase on leaving $S$. It bounds the time to **one** decision. It gives no bound on the number of successive visits before convergence. Finding an actual member of `CycleVisit` would itself settle the conjecture negatively. See [report §64](../research_report/sections/december_return.tex) and the [Lean checks](../lean/verification.txt).

## 4.19. From a visit to an index

Theorem S30 lets us work entirely with natural numbers again. In the rest of this chapter, $F$ denotes the **landing index map**. This convention is local, since some earlier examples used $F$ for a particular affine branch. Write

$$
P(k)=27k+20,\qquad F(k)=\left\lfloor L(P(k))/27\right\rfloor,
$$

where $L$ stops at the next member of $S$ or at 1. We combine a landing at 20 with termination at 1. Both give the absorbing index 0. Keep `indexStep?` if the distinction matters.

| Start $k$ | $P(k)$ | Shortcut steps | $L(P(k))$ | $F(k)$ |
|---:|---:|---:|---:|---:|
| 7 | 209 | 3 | 236 | 8 |
| 8 | 236 | 6 | 101 | 3 |
| 3 | 101 | 12 | 20 | 0 |
| 0 | 20 | 6 | 1 | 0 |

**Proposition S31 (what survives compression).** Every positive start converges if and only if every index reaches zero. Any positive cycle of $F$ lifts to a nontrivial shortcut cycle, and conversely every nontrivial shortcut cycle gives such an index cycle. On a branch returning to $S$ in $g$ steps with $o$ odd inputs we have

$$
 F(2^g m+a)=3^o m+b,\qquad m\ge0,
$$

for the appropriate residue $a$ and output $b$.

**Reason.** First enter $S$ or finish at 1. A positive index loop concatenates actual words. Conversely, sampling at all visits around a cycle returns to the same index. For the formula, increase the original input by $27\cdot2^g$. After $i$ steps the difference is $27\cdot2^{g-i}3^{o_i}$. Every earlier parity and tested residue agrees. A path ending in $S$ cannot first hit 1. See [the index development](../lean/Collatz/Index.lean) and [report §65](../research_report/sections/landing_index.tex).

## 4.20. A test on more and more ternary digits

Six indices modulo 27 correspond to six values modulo 729. For example $k=6$ represents $182$. Let $R$ be the union of the shortcut classes $182,263,425,506,668,722\bmod729$. Every trajectory avoiding 1 visits $R$ infinitely often by [the six-class rank](../lean/Collatz/Six.lean). What more can we demand of a visit?

**Theorem S32 (the nested theorem in Lean).** There are explicit lists $A_d$ of distinct residues modulo $3^d$, $d\ge3$, with

$$
 A_3=\{6,9,15,18,24,26\},\qquad A_{d+1}\bmod 3^d\subseteq A_d.
$$

For each fixed $d$, every $F$-orbit avoiding 0 visits $A_d$ infinitely often. On a positive cycle **one position passes every depth**. Moreover $|A_d|\le729(3^d)^{19/20}$.

| Depth $d$ | 3 | 4 | 6 | 8 | 10 | 13 |
|:---|---:|---:|---:|---:|---:|---:|
| Modulus | 27 | 81 | 729 | 6,561 | 59,049 | 1,594,323 |
| Survivors | 6 | 15 | 69 | 348 | 2,177 | 31,516 |

**How to run the test.** Start at $27k+20$ in $R$. To construct a possible history backwards, either double $v$ or, when $v\equiv2\bmod3$, replace it by $(2v-1)/3$. Both choices undo an actual step. After $j$ choices including $o$ odd inversions, keep the node only if it is coprime to 3 and

$$
 200j-317o\le P_{\rm tab}(v\bmod729).
$$

The [fixed table](../lean/Collatz/Sparse/Potential.lean) has maximum 502. The goal is $d-3$ odd inversions. Thus a finite search of depth $\lfloor(317(d-3)+502)/200\rfloor$ suffices. At depth three the search succeeds immediately. One more odd inversion costs one extra ternary digit. Dividing by three loses that digit, and the remaining six digits of the shortcut value suffice for the table. Truncating a successful history proves nesting.

**Why visits are guaranteed.** Score a forward segment by $317o-200j$. Above 16,384 this score dominates 200 times the base-two logarithm of the actual gain, with a strictly positive margin at every odd step. Lean checks convergence below this threshold directly. Thus the score eventually exceeds any fixed threshold along a trajectory avoiding 1. At a visit to $R$ with the largest score seen so far among such visits, the table bounds the negative score of every incoming suffix. That very trajectory supplies the inverse choices. Restart on each tail. For a finite cycle, if every position failed at some depth, the maximum of those depths would exclude them all. This proves the common-witness claim without any bound on cycle length.

The count uses the other end of a parity word. A word with $h=d-3$ odd inputs fixes one endpoint modulo $3^h$. It allows at most $3^6$ lifts to the full modulus. The length budget bounds the number of words by a binomial coefficient. [Report §66](../research_report/sections/landing_sparse.tex) explains the exact integer estimate and [§69](../research_report/sections/landing_ballot.tex) uses the restriction on every suffix for a sharper ordinary proof.

## 4.21. One decidable set and its first return

Choosing a larger depth once and for all leaves a periodic set of positive density. To get density zero, choose the depth **at the current visit**. Define

$$
 D(k)=\max(3,\lfloor\log_3 k\rfloor),\qquad
 \mathcal A=\{k:k\bmod3^{D(k)}\in A_{D(k)}\},
$$

with $D(0)=3$.

**Theorem S33 (adaptive visits in Lean).** An index orbit avoiding zero visits $\mathcal A$ infinitely often, even if it must also pass any one prescribed depth at the same visit. In every interval of $H$ consecutive indices the number of candidates is at most $4374H^{19/20}$. The Collatz conjecture is equivalent to convergence just on $\mathcal A$.

**Reason.** After $o$ odd steps the value is at most $2^o x$ from start $x$. Since $\log_3 2<1$, late records have enough history to pay for their own depth. For the interval estimate take $d=\lfloor\log_3 H\rfloor$. Above $3^d$ a candidate projects into $A_d$, and each residue occurs at most three times. Below $3^d$ use successive ternary shells and sum the geometric bounds. Handle $H<27$ by counting everything.

The [Lean theorem](../lean/Collatz/Sparse.lean) gives a strictly positive time $O(d+\log(x+1))$ in shortcut steps to 1 or a simultaneous visit from **every** positive start. The bound excludes the work of evaluating the predicate. There is no bound here on how many returns a cycle may have. Let $G$ be the first positive $F$-return to $\mathcal A$ or zero.

```lean
import Collatz.Sparse
open Collatz Collatz.Sparse

#eval A 3                          -- [6, 9, 15, 18, 24, 26]
#eval decide (Ad 4 42)             -- true
#eval adaptive_hits.gap 20149203   -- 3 steps of F
#eval sparseStep 20149203          -- 168099
```

The table counts candidate indices. It gives no visit frequency and no reason to expect that every state on a hypothetical cycle passes the test.

## 4.22. How a smaller adaptive partner works

For induction within $\mathcal A$, returning to a smaller member of $S$ is insufficient by itself. We need a smaller **adaptive** index or another proof of termination. Here is a family where the smaller partner can be chosen in advance.

**Theorem S34 (actual adaptive descents).** Let $d\ge3$ and restrict to

$$
 3^d\le k<3^{d+1},\qquad
 3^{\lceil349d/700\rceil+19}\mid 4k+3.
$$

Then $a=(k-6)/9$ and $k$ are both adaptive, with $0<a<k$. At least $\Omega(X^{351/700})$ indices below $X$ have a certified strict descent under $G$ in exactly two $F$ steps. Arbitrarily long runs of increasing $G$ steps also occur.

**Worked comparison.** Write $y=27a+20$, so $x=27k+20=9y+2$. The high ternary valuation supplies two inverse doublings and a long string of odd inversions. A [finite certificate](../research_directions/sparse-descent-2026-12-12/adaptive/inverse_budget.cpp) verifies how to finish both histories for every lift. If $y=46+64m$ then $x=416+576m$. The shortcut words `011100` from $y$ and `000001` from $x$ have the same first landing $20+27m$. Its index is $19\bmod27$, so both adaptive searches continue. If the next word is $1^r00$ with $6\le r\le10$, then the common endpoint $z$ satisfies

$$
 4z+1=(3/2)^r(21+27m),\qquad z<15(21+27m)<x .
$$

The score increase on the smaller arm is $117r-649>0$. Extending its successful history proves that $z$ is an adaptive visit. These are fixed binary conditions in a ternary progression and therefore account for a positive proportion there. The progression has order $3^{351d/700}$ members. See [report §70](../research_report/sections/landing_partners.tex) for the proof and the complementary increasing runs. The estimate for this progression alone leaves other adaptive classes open.

**A different adaptive partner.** Still in S34, suppose $x\equiv227\bmod4096$. Then $c=(9k-69)/128$ is a smaller adaptive index. For $w=27c+20=(9x+517)/128$ one has $T^{12}x=T^5w$ and $G(k)=G(c)$. There are inputs in this class for which the original partner $y$ takes time proportional to $\log x$ to meet $x$, even if the two step counts can differ. The [proof and examples](../research_directions/adjacent-runs-2026-12-12/PARTNERS.md) explain how to certify the new index and rule out an earlier adaptive visit on either path.

## 4.23. What a least failure in the full progression must look like

**Theorem S35 (four initial halvings).** For every positive $u$ coprime to three, some $y\in S$ satisfies

$$
 T^t u=T^j y,\qquad t\le5,\quad j\le11,\quad y\le48u+26.
$$

The coefficient 48 and then the offset 26 are sharp over finite families of word pairs. Consequently the least nonconverging $x\in S$, if it exists, satisfies $v_2(x)\le4$.

**How to use the bound.** The odd part of every merging unit is also a failing input. Apply the table to that odd part and use minimality to get $x\le48\,\mathrm{oddpart}(u)+26$. For $v_2(x)=5$ the odd part is $4\bmod27$, where the table improves the slope below 32. At $v_2(x)=4$, write $x=16u$. Only eleven classes of $u\bmod2187$ survive and $u\equiv-1\bmod256$. This argument uses minimality in all of $S$.

The [proof and checker](../research_directions/sparse-descent-2026-12-12/inverse/README.md) explain a remaining difficulty. Prescribe $u\equiv224\bmod3^{39}$ and $u\equiv-1\bmod2^H$. For every $H\ge1$, less than $3.34\%$ in relative natural density admit a smaller $S$ merger by source time $4+H$, even allowing an arbitrarily long incoming arm. Later meetings remain possible. See [report §71](../research_report/sections/landing_unit.tex).

## 4.24. How one landing eliminates the four-halving case

**Theorem S36 (descent or an earlier image).** For $x\in S$ divisible by 16, there exists $y\in S$, $0<y<x$, with $L(x)=y$ or $L(x)=L(y)$, where $L$ stops at the next visit to $S$ or to 1. Equivalently for induction, every $k\equiv4\bmod16$ satisfies

$$
 F(k)<k\quad\text{or}\quad
 F(k)=F(j)\ \text{for some }j<k,\quad j\not\equiv4\bmod16 .
$$

**Example.** $F(25940)=31164$ increases. Yet $F(2161)=31164$ too. The original starts $700400$ and $58367$ first land at $841448$ after 14 and 12 shortcut steps. Convergence of the smaller index settles the larger one.

**Why this works.** For exactly four halvings write $x=16u$ with $u$ odd and $u\equiv8\bmod27$. Write $u+1=2^r w$ with $w$ odd and put $A=3^r w$. The neighboring starts $(u-1)/2$ and $2u+1$ have initial odd runs of lengths $r-1$ and $r+1$. Extend each run by two steps. One of them must agree with the original.

$$
\begin{aligned}
 A\equiv1\bmod4 &\implies T^{r+2}u=T^{r+1}((u-1)/2)=(A-1)/4,\\
 A\equiv3\bmod4 &\implies T^{r+2}u=T^{r+3}(2u+1)=(3A-1)/4.
\end{aligned}
$$

These are two applications of [Hercher's Lemma 9](../research_directions/related-work-notes-2026-12-12/03-hercher.md). Each odd step multiplies the input plus one by $3/2$. The longer run ends with two halvings, the shorter with a halving and an odd step. During the odd steps the inputs stay at $8\bmod9$, then the first halving gives $4\bmod9$. Neither is a stop. On the original path the last three residues are $26,13,20\bmod27$, so the meeting point is the first landing.

The [inverse tables](../research_directions/adjacent-runs-2026-12-12/README.md) reach $u$ directly from a smaller member of $S$ or supply smaller starts for **both** neighbors, without intermediate stops. For exactly five halvings the next odd step already lands below $x$. For six or more, the second table reaches $x/64$ directly. Both tables check affine expressions on 27 progressions. The unbounded part is $r$. Waiting two steps past the actual run resolves the fixed-time obstruction of S35.

If $F(k)\ge k$, take the least index $j$ with the same image. Were $j$ in the deleted class, the result just proved would give a still smaller representative. Thus $j<k$ lies outside it. By [the Lean proof](../lean/Collatz/FourHalves.lean), convergence on the remaining 15 classes is equivalent to Collatz. A least failure in $S$ can have at most three initial halvings. A cycle might still visit the deleted class.

**Theorem S37 (three initial halvings).** Suppose the least failure in $S$ is $x=8u$ with $u$ odd. Put $a=u$ if $u\equiv63\bmod64$, or $a=(3u+1)/4$ if $u\equiv169\bmod512$. One of these two cases must occur. With $a+1=2^r w$ and $w$ odd, $r$ is at least 6 or 7 respectively, $3^r w\equiv3\bmod4$, and

$$
 L(x)=z_0,\qquad z_i=(3^{r+1-2i}w-1)/4,\qquad
 0\le i\le\lfloor(r+1)/2\rfloor .
$$

Every positive $z_i$ for $i\ge1$ converges by minimality. In the first case $9z_0+2$ converges too. The [ordinary proof](../research_directions/adjacent-runs-2026-12-12/THREE.md) applies the adjacent-run comparison at successive positions and supplies smaller sources for the companions. The two congruence classes account for $1/32+1/256$ of odd $u$. At each exact length the condition on $w$ halves that proportion. Thus the necessary conditions retain $9/512$ of the exact three-halving case. This is a density of candidates for a least failure.

The same method gives [a sharper bound for arbitrary units](../research_directions/adjacent-runs-2026-12-12/BOUND.md). In S35 one can replace $y\le48u+26$ with $3y\le128u+28$ by allowing up to $\max(5,v_2(u+1)+2)$ steps from $u$ and a variable incoming time. The note specifies the separate sharpness hypotheses.

## 4.25. Omitting every positive multiple of four

The [Lean split](../lean/Collatz/ThreeHalves.lean) verifies the two cases of S37, including the exact valuation $v_3(4z_0+1)=r+1$. The [classification of first landings](../research_directions/three-halvings-2026-12-12/FIBERS.md) shows why S36 does not extend directly. Each candidate in these rows is already the **smallest** source in $S$ for its first landing. How can we still omit both rows?

Two sources with the same image have identical futures after one step. We can settle one of them by proving convergence of the other, even when the other is larger. We need an order in which the replacement comes first.

**Theorem S38 (bounded replacement).** Let $k>0$. Each row below gives a set of indices to omit. For any $k$ in that set, either $F(k)<k$ or there is an index $j$ outside it with $F(j)=F(k)$ and the indicated bound.

| Omitted indices | Bound on $j$ | Example attaining the bound |
|---|---|---|
| $k\equiv4\bmod8$ | $4k+3$ | $F(492)=F(1971)=789$ |
| $4\mid k$ | $24k+19$ | $F(2872)=F(68947)=6135$ |

For the first row, write $27k+20=8u$ with $u$ odd. An [adjacent-run comparison and nine inverse classes](../research_directions/three-halvings-2026-12-12/RANK.md) give a source $y$ in $S$ with the same landing and $8\nmid y$, $y\le4(8u)+21$. The [stronger form](../lean/Collatz/DeleteEight.lean) also guarantees that $4\mid y$ implies $y<8u$.

For the second row write $x=27k+20$. If $16\mid x$, use S36. If $8\mid x$ but $16\nmid x$, use the stronger form above. In either case we can apply strong induction to any smaller replacement still divisible by four. This avoids multiplying the bounds.

The new case is $x=4u$ with $u$ odd and $u\equiv5\bmod27$. Look at the parities starting at $u$. For example, $11$ leads to $(9u+5)/4$. Doubling six times and applying the odd inverse gives $y=96u+53=24x+53$. The paths from $x$ and $y$ meet before an earlier stop is possible. The prefixes $101$ and $1001$ give a descent and a replacement respectively. The last possibility, $1000$, leads to $v=(3u+1)/16\equiv1\bmod81$. Here the block $10$ can repeat. It sends $v-1$ to $3(v-1)/4$, so the block cannot repeat forever above 1. The [exit table](../research_directions/three-halvings-2026-12-12/TWO.md) and [Lean proof](../lean/Collatz/DeleteFour.lean) give descent or a source $y$ with $4\nmid y$ and $y\le24x+53$. On indices this is $24k+19$.

**Why the order matters.** In the second row give an omitted index rank $24k+20$ and every other index rank $k$. Both a descent from an omitted index and its replacement strictly decrease rank. This proves that convergence on the three nonzero classes modulo four suffices. It leaves open which index would be the least failure in numerical order. In fact [an exhaustive inverse calculation](../research_directions/three-halvings-2026-12-12/TWO_SHARP.md) shows that throughout $k=2872+27648m$, $m\ge0$, the image increases and the smallest allowed replacement equals $24k+19$.

**Theorem S39 (compressed landing).** Keep zero and the three nonzero classes modulo four. To compute $N(k)$, follow $F$ while the current index is omitted and its image is smaller. If an omitted index remains, replace it by the least retained source of its image. S38 makes this a bounded search. Put $R(k)=N(F(k))$. Then $R$ takes values in the retained set and

$$
 \exists t\ge0,\ R^t(k)=0
 \quad\Longleftrightarrow\quad
 \exists t\ge0,\ F^t(k)=0 .
$$

Reaching zero takes at most as many iterations of $R$. For example $29\to16\to4\to0$ becomes $29\to0$. The search within a step can cost more. The two maps also agree on the existence of positive cycles.

Here are the two directions of the [Lean argument](../lean/Collatz/Retained.lean). Each original step projects either to equality of the normalized indices or to a step of $R$. A positive period has at least one step that does not decrease, so it projects to a positive period of at most the original length. Conversely, a replacement can leave the original trajectory, but its $F$ successor is on it. Iteration gives $F(R^t(k))=F^j(k)$ for some $j>t$. Thus convergence under $R$ implies convergence under $F$, and the $F$ successor of an $R$-periodic point is $F$-periodic. There is no upper bound on possible cycle lengths from this argument.

### Returning to numerical order

For either row of S37 allow a smaller source to take arbitrarily many steps to reach $z_0$. Even this [larger search](../research_directions/three-halvings-2026-12-12/THREE_COVER.md) covers less than $36.1\%$ and $42.5\%$ of the respective rows for each fixed $r$. To go further, follow the original path beyond $z_0$. Combining an incoming search with a test at **every** shortcut step through 256 leaves less than one in 326,800 of the S37 candidates in relative natural density. The [count](../research_directions/three-halvings-2026-12-12/JOINT.md) uses the Chinese remainder theorem separately for each row. Both still admit arbitrarily long odd runs.

For verification through $K$, the same note gives a computable sublinear list of additional retained starts above $K$ and at most $24K+19$. For $0\le k<10^6$ the list is empty after testing through 155 steps. The remaining 750,000 retained positive inputs still need to be verified.

## 4.26. From the remaining even indices to one binary class

We still stop at the first positive visit to $20\bmod27$ or to 1. The new congruence concerns the **source index** $k$ of $x=27k+20$. If $k\equiv2\bmod4$, then $x=2u$ with $u$ odd. This was the last even case after S38. Its solution gives a choice of source even for odd $k$.

**Theorem S40 (one class for every nondecreasing step).** For every $k>0$ with $F(k)\ge k$ there is a $j$ with

$$
 j\equiv83\pmod{128},\qquad F(j)=F(k),\qquad
 j\le\begin{cases}144k+115 & k\text{ even},\\
                   192k+147 & k\text{ odd}.\end{cases}
$$

For example, $F(30)=F(4435)=87$. For every $k=142+192m$, $m\ge0$, we have $F(k)=180+243m>k$ and the [least odd source of this image](../research_directions/odd-landing-2026-12-12/ONE_SHARP.md) is $144k+115$. Even with all odd indices available, the bound is sharp. With $4\mid k$, a [different choice of odd source](../research_directions/odd-landing-2026-12-12/EVEN.md) still gives the smaller bound $24k+19$ of S38.

### Why a long run helps

Let $z=L(x)\ge x$. Suppose the original trajectory visits $26\bmod27$ before $z$, and write $n$ for that first visit. Each odd step there stays in 26. The first halving leads to 13 and one more step lands at 20. To compare the two paths we can therefore work backwards from $n$, even if the remaining run is arbitrarily long.

Use the following integer weights $P$ for the residues.

| $P$ | Residues modulo 27 |
|---:|---|
| 27 | 1, 7, 10, 16, 19, 25 |
| 21 | 4, 22 |
| 18 | 2, 5, 11, 14, 23 |
| 14 | 20 |
| 12 | 8, 17 |
| 8 | 26 |

Starting at $x/2$ for even $x$, the quantity $P(v\bmod27)(v+1)$ cannot increase before a stop or first arrival at 26. Check each step on $v=i+54m$ by comparing the constant and the coefficient of $m$. The [Lean proof](../lean/Collatz/OddSource.lean) checks the entire table. At $x/2$ the weight is 27. A direct return without visiting 26 would force $28(z+1)\le27(x+2)$, impossible for $x\ge47$ and $z\ge x$. At 26 we obtain

$$
 16(n+1)\le27(x+2).
$$

While $n\equiv80\bmod81$, replace it by $(2n-1)/3$. This smaller odd predecessor still has residue 26 modulo 27 and reaches the old point in one step. At the resulting $u$, either $u\equiv53\bmod81$ or $u\equiv26\bmod81$. In the first case take $v=u$. In the second, the adjacent-run comparison gives $v=(u-1)/2$ or $v=2u+1$ when $u$ is odd. When $u\equiv2\bmod4$, use $2u+1$. The case $4\mid u$ would give $z=u/4<x$. All choices give $v\equiv53\bmod81$ with the same eventual landing and $v+1\le2(n+1)$.

Now set $y=(128v-1)/3$. The shortcut path from $y$ has prefix $1000000$, reaching $v$ through residues $17,22,11,19,23,25,26$. No earlier visit intervenes. Thus $L(y)=z$, and

$$
 y+43=\frac{128}{3}(v+1)\le144(x+2).
$$

Writing $v=81m+53$ gives $y=27(128m+83)+20$. This proves the even case. For odd $x$, a start with $11$ reaches $n$ with $4(n+1)=9(x+1)$. A start with $100$ reaches 11 modulo 27 and satisfies the same potential bound used after an initial halving. The only other start is $101$, which lands directly at $z=(9x+7)/8$. Use $v=4z\equiv53\bmod81$ there. In each case $y\le192x+149$, yielding the odd bound. See also the [proof from the target](../research_directions/odd-landing-2026-12-12/UNIVERSAL.md).

## 4.27. An inverse formula and a smaller sufficient set

**Theorem S41 (exact image).** On $j=128m+83$ the map $F$ is a bijection onto $f\not\equiv1\bmod3$. For an output in this range, recover $j$ by a short computation.

1. Set $t=4f+3$. While $3\mid t$, replace $t$ by $2t/3$.
2. If $t\equiv1\bmod3$, halve $t$ once.
3. Return $j=128\lfloor t/3\rfloor+83$.

For example, $f=87$ gives $351\to234\to156\to104$. Thus $m=34$ and $j=4435$. No interval search or evaluation of a second trajectory is needed.

To see why this works, write $3m+2=2^\lambda w$ with $w$ odd. The seven-step prefix from S40 ends at $27(3m+2)-1$. There are $\lambda$ odd steps and then parities $0,b$ for $b\in\{0,1\}$. Hence

$$
 4F(j)+3=3^{\lambda+b}w .
$$

Since $3\nmid w$, step 1 leaves $2^{\lambda+b}w$. Step 2 removes precisely the extra factor $2^b$. Conversely, for $3\mid 4f+3$ the two adjacent exponents offer exactly one choice giving residue 2 modulo 3. Otherwise the only allowed exponent is zero and we need $f\equiv2\bmod3$. The last parity is forced by $4f+3\equiv3\bmod4$. See the [formal inverse](../lean/Collatz/ClassImage.lean).

**Theorem S42 (retaining only needed images).** Write

$$
 D=\{f:\exists k>0,\ k\le f=F(k)\},\qquad
 H=\{j:j\equiv83\bmod128,\ F(j)\in D\}.
$$

Convergence under $F$ on $H$ is equivalent to Collatz. The set $H$ consists of 111 disjoint arithmetic progressions of total natural density

$$
 \frac{131231}{47775744}=0.00274681227\ldots
$$

among the indices. By S40 and S41 there is exactly one representative in $H$ for each target in $D$. Give a retained index rank $j$, and an omitted positive index rank $192j+148$. Either a descent or its representative decreases rank. The [Lean implementation](../lean/Collatz/SingleClass.lean) verifies sufficiency and the unique choice for each target. The count has an ordinary proof. The [earlier predecessor test](../research_directions/index-restrictions-2026-12-12/MINIMUM.md) gives 134 ternary classes for $D$. The [exact calculation](../research_directions/odd-landing-2026-12-12/TIGHTER.md) pulls those classes back through the formula in S41 and proves that the least period of $H$ is $429981696$.

For a finite cutoff $K$ the replacements may exceed $K$. Testing for a smaller source at every shortcut step gives a [sublinear list of extra starts](../research_directions/odd-landing-2026-12-12/WINDOW.md). Among the first million indices 2,747 belong to $H$. By 252 steps the extra list is empty. Convergence on the retained starts remains a separate obligation.

### Running the compressed map

Use the normalization of S39 with any of the three choices of positive indices. Keep all odd indices, keep $83\bmod128$, or keep $H$. Use S41 at omitted nondecreasing inputs. In each case the resulting map preserves convergence from each input and existence of positive cycles. It may replace an original visit by an off-orbit source of the same successor. The restrictions describe an induction order. They do not force a cycle to visit $H$.

For the middle choice, encode $128m+83$ by $m+1$ and keep zero as zero. The resulting map `SingleClass.G` is defined on the natural numbers. For instance the compressed steps $339\to1107\to1875$ become $3\to9\to15$. The [examples](../lean/CheckOdd.lean) give executable tests and the axiom audit.

There is also an [odd source for every target](../research_directions/odd-landing-2026-12-12/ODD.md), even for outputs $1\bmod3$. A [formal right inverse](../lean/Collatz/OddSection.lean) takes at most 25 shortcut steps and four odd steps back to the target. Both budgets are optimal. Other choices give the [optimal size in terms of the target](../research_directions/odd-landing-2026-12-12/SHARP_ODD.md) or [many predecessors at prescribed scales](../research_directions/odd-landing-2026-12-12/SPARSE.md). In particular, arbitrarily sparse odd selections are possible when we allow arbitrarily large sources.

## 4.28. Why shifting the index helps for one run

**Proposition S43 (an exact growing branch).** For $q>0$ write $A(q)=8q-1$ and $B(q)=1536q-45$. For either compression of S40–S42, with step $R$ on the original index coordinates,

$$
F(A(q))=F(B(q))=9q-1,\qquad R(B(8q))=B(9q).
$$

The path from $27A(q)+20$ has parities $101$. The inverse in S41 gives $B(q)$ as the retained representative. Since $F(B(8q))=A(9q)$, normalization replaces this omitted growing source by $B(9q)$.

Write $j+45=2^a3^b w$ with $\gcd(w,6)=1$. The identity $8(R(j)+45)=9(j+45)$ changes the coordinates to $(a-3,b+2,w)$. The sum $a+b$ drops even as the index grows. This is where the [coordinate idea of Williams](../research_directions/related-work-notes-2026-12-12/04-williams.md) helps. The shift comes from this particular branch.

One can skip exactly $r$ such steps from $B(8^r u)$ when $8\nmid u$. At a switch the sum can increase. For example both compressions take $339$ to $1107$, raising the sum from 8 to 9. The [Lean construction](../lean/Collatz/Replay.lean) gives a stronger warning. Specify any finite sequence of choices between growth by a factor in $(2,3)$ and one in $(7,8)$. There are arbitrarily large retained starts realizing it with the same shifted valuations 7 and 1 throughout. The starting integer depends on the word.

## 4.29. A different clock at $9n-1$

Start at $v=9n-1$ and add one to a running balance for each odd shortcut input, subtracting one for each even input. Compare the first positive-time visit to $8\bmod9$ with the first balance of $+1$. Stop either search early at 1 and return index zero.

**Theorem S44 (record clock).** Both searches terminate. On positive indices they have the same two growing rules, $3n/2$ for even $n$ and $(9n+1)/8$ for $n\equiv7\bmod8$. For all other positive sources the first return satisfies $7(m+1)\le6(n+1)$ and the record satisfies $7m\le6n$, with $m$ the output. Convergence of all indices to zero for either map is equivalent to Collatz.

For the record, any prefix with nonpositive balance and $e$ even steps, avoiding 1, multiplies $v+1$ by at most $(9/10)^e$. An odd step multiplies by $3/2$ and an even step avoiding 1 gives at most $3/5$. Such a prefix has length at most $2e$, proving termination. A record after the first step ends in two odd inputs, which return to residue 8. From an arbitrary start avoiding 1, two consecutive records force some adjacent odd inputs, giving entry to the section. See [the proofs of the bounds](../research_directions/shifted-runs-2026-12-12/CLOCKS.md) and [the exact decomposition](../research_directions/shifted-runs-2026-12-12/RECORD.md).

At $n=21$, follow $188,94,47,71,107,161$. The first return ends at 71 with index 8. The record ends at 161 with index 18. Its smallest source is 12, the index at 107. The [canonical projection](../lean/Collatz/InducedBound.lean) satisfies $7C(n)\le4n$ whenever it strictly decreases, with equality here. A nontrivial shortcut cycle of least period $p$ with $q$ odd inputs has [least record period](../lean/Collatz/RecordPeriod.lean) $2q-p$.

[Report §79](../research_report/sections/shifted_sampling.tex) records three further results with ordinary proofs.

* On hypothetical cycles of increasing least shortcut period $N$, the number $J$ of visits to $20\bmod27$ satisfies $J/\log N\to\infty$.
* For a fixed positive start the largest fixed number of odd runs can contain at most $1-1/\log_2 3+o(1)$ of the odd inputs in a growing window. Growth can still be spread among many short runs.
* For fixed $A>0$, $K>1+A\log_2 3$, $L=\lfloor\log_2 x\rfloor$ and sufficiently large positive integer $x$, at most $AL$ distinct length-$L$ factors in the first $\lfloor KL\rfloor$ parity bits force a drop below $x$ within that window. The [threshold](../research_directions/shifted-runs-2026-12-12/WINDOW.md) is ineffective. The test needs the actual word beyond bit $L$.

## 4.30. How to check an absolute interval

For this question induct on **all positive integers**. A smaller source can lie anywhere. A larger representative such as 4,435 for index 30 in S40 cannot be discharged by this induction alone.

**Lemma S45 (two clocks on a whole progression).** Suppose $0<p<x$, $T^k(x)=T^t(p)$ and the first path has $d\ge0$ more odd inputs than the second. If $2^t3^d\le2^k$, every $x+2^k m$ with $m\ge0$ meets the trajectory of the strictly smaller $p+2^t3^d m$.

Each endpoint moves by the same multiple of $m$, since each odd input contributes a factor of three after the input powers of two cancel. The inequality compares the two source strides. The [formal example](../lean/Collatz/PrefixLift.lean) gives

$$
T^{22}(22687+4194304m)=T^{14}(21535+3981312m).
$$

At $m=0$ the endpoint is 77,618. The difference in odd counts is five. This closes four classes modulo $2^{24}$ in a single argument. In the [complete mask comparison](../research_directions/certified-prefix-2026-12-12/BARINA.md), the standard mask retains 234,156 of the $2^{24}$ classes. The separate GPU mask retains 173,181. The inverse search using S45 leaves a subset of 172,868, eliminating 313 more. C++ and Python produced those counts. Lean proves S45 and the example.

**Theorem S46 (initial interval).** Every positive start through $2^{22}=4,194,304$ reaches 1 under the shortcut and ordinary Collatz maps.

The [Lean proof](../lean/Collatz/PrefixMerge.lean) uses a cheaper special case. If $x+1=2^a u$ with $a>0$, $u$ odd and $3^a u\equiv1\bmod4$, the first odd run ends with at least two halvings. By Hercher's adjacent-run rule from §3.10 and the discussion after S27,

$$
T^{a+2}(x)=T^{a+1}((x-1)/2)=T^{a+2}(x-1).
$$

One entire progression is settled by the previous integer. The remaining tree tests whole classes for descent. At a singleton the checker uses a smaller preimage or continues until the first drop, rejecting the check if the budget runs out. [Report §80](../research_report/sections/prefix_verification.tex) gives the induction and a separate lower bound. Even with the stronger 24-bit mask, initial mod-9 exclusions and the specified later-stage mergers, at least $1{,}689{,}937{,}342{,}306{,}752$ starts remain after 64 steps through $2^{64}$. One shared computation can still handle many survivors.

## 4.31. How much can a terminating path imitate?

**Theorem S47 (terminating growth words, Lean).** Write down any finite string of zeros and ones. Interpret zero as a factor strictly between two and three and one as a factor strictly between seven and eight. There are arbitrarily large indices in $H$ realizing the string simultaneously under $F$, both compressions and both accelerations, from which all five maps reach zero. We can fix a total odd count and choose every sufficiently late exact first arrival time at 1 for the underlying shortcut trajectory.

The older construction picked a start. The [strengthened proof](../lean/Collatz/Replay.lean) keeps a whole progression of them. For $\ell$ choices the physical stride is $2^{24(\ell+1)}3^5$. After the fixed binary prefix, the current state varies as $z+3^D m$. To finish at 1 in exactly $t$ more steps with one odd input, solve

$$
3(z+3^D m)+2^w=2^t .
$$

The odd input comes after $w$ halvings. Changing **where** that input occurs can fix all the missing ternary digits, since 2 generates the units modulo $3^{D+1}$. Choose $w<2\cdot3^D$. For large $t$ the path stays strictly above 1 until the end. See [`Ternary.prescribed`](../lean/Collatz/Ternary.lean) and [`Replay.terminating`](../lean/Collatz/Replay.lean). The start changes with $t$. For arbitrary progressions and odd counts see D20.

## 4.32. When the least predecessor stops iterating

Return to S44 and the **record** map $P$ at $9n-1$. Each odd input earns one unit of balance and each even input spends one. The $k$-th record is the first time the balance reaches $k$, unless the orbit first reaches 1. Write $I(m)$ for the least positive predecessor of a positive output, zero if absent, and $I(0)=0$.

**Theorem S48 (two records, Lean).** A positive $m$ is in the image of $P^2$ exactly when $I^2(m)>0$. Then $I^2(m)$ is its least two-step predecessor. For $D=I^2P^2$ and $V=DP$, termination of $V$ on the fixed points of $D$ suffices for Collatz. On those points every nonincrease under $V$ satisfies $27V(n)\le23n$, sharp at $27\to23$.

The reason is a visit to the section at balance $-1$ inside a nonempty balanced prefix. It supplies the preceding canonical word on the same path. See [the argument](../research_directions/shifted-runs-2026-12-12/DOUBLE.md) and [the Lean declarations](../lean/Collatz/Double.lean). Now try one more step. We have $P^3(59)=36$, yet

$$
 I(36)=24,\qquad I(24)=16,\qquad I(16)=0.
$$

**Proposition S49 (three records).** For $k=1,2,3$ the positive image and the set $K_k$ of its least $k$-step sources have the following natural densities.

| $k$ | Outputs of $P^k$ | Least sources $K_k$ |
|---:|---:|---:|
| 1 | $1/2$ | $2/3$ |
| 2 | $1/4$ | $4/9$ |
| 3 | $3/19$ | $32/101$ |

Why does the last row change? Two possible inverse paths can survive together. Their normalized values are consecutive integers. A single ternary digit moves both, so the [five-state count](../research_directions/shifted-runs-2026-12-12/TRIPLE.md) keeps them together. The row follows by solving five linear equations. Lean verifies the counterexample to the third canonical inverse. The count is a written proof.

## 4.33. One bound for every record depth

**Theorem S50 (earlier bounded deficit, sharpened in S52).** If $n$ is the least source of a positive $k$-th record, no prefix through that record has more than **17 extra even inputs**. Both densities in the table are computable for every $k$, and

$$
 d(K_k)\le e^{-k/10}+(27/32)^k .
$$

The change of coordinates is useful here. Remove the last two canonical words and read backwards. If $b$ is the balance of the part read and $x$ is the current physical value, keep $Y=2^b x$. A whole block of inverse halvings followed by an inverse odd step has the simple form

$$
 Y\longmapsto(4Y-2^c)/3,\qquad 0\le c\le b+1 .
$$

When $b=k-2+16$, the available exponents cover a full period of 2 modulo 27. One more block suffices to return to a valid start. Two more blocks would cost more, because each multiplies $Y$ by at least $6/5$ and less than $4/3$. [Lean checks this arithmetic](../lean/Collatz/Strip.lean). [The written proof](../research_directions/shifted-runs-2026-12-12/STRIP.md) also explains the density bound. Fast records are rare among binary strings. Slow ones end low enough that distinct least sources run out of possible outputs.

A least nonterminating source would belong to all $K_k$. The density estimate alone cannot eliminate that one source. A test for the absence of any predecessor at a given target may also run forever. The [formalization inventory](../lean/README.md#sequences-and-record-predecessors) lists what is checked.

## 4.34. A smaller rival while every record grows

Run the record map on these two rows of **indices**.

| Source | First record | Second | Third |
|---:|---:|---:|---:|
| 52 | 78 | 117 | 99 |
| 39 | 44 | 66 | 99 |

The top row stays above its start. Yet to prove convergence for 52
it would suffice to know it for 39. On physical shortcut values the
paths start at 467 and 350. The words $1100$ and $01$ take them
both to 263 at balance zero. The next three odd steps reach 890,
which is $9\cdot99-1$. The two paths have spent different amounts
of time. Requiring synchronized shortcut times would miss this pair.

**Theorem S51 (competition).** Let $K_k$ consist of the least
positive sources of positive $k$th outputs of $P$. The sets decrease,
and Collatz is equivalent to

$$
 \bigcap_{k\ge1}K_k=\varnothing .
$$

Every positive multiple of $2^k$ survives depth $k$. For every
$k\ge0$ a whole progression of difference $2^{3k+5}$ survives
depth $k$ and loses at the next positive record to a smaller rival.

If a source loses once, it keeps losing because the two continuations
agree. A least nonterminating source could never lose. This proves
the criterion using S44. [Lean checks the equivalence and the
example](../lean/Collatz/Competition.lean), along with the
[whole progression](../lean/Collatz/PositiveCompetition.lean).

**Theorem S52 (a sharp replacement for 17).** A source in $K_k$
can have at most **one** extra even input at any time through its
$k$th record. After an even input has occurred, every current value
$y$ at balance $b$ satisfies $v_3(y+1)\le b+1$.

Suppose balance reaches $-2$. Its next return to zero ends in
two ones. These restore the section $8\bmod9$. Each balanced pair
shrinks the shifted value, so restarting there gives a smaller
source at the same record depth. The first step of $7\mapsto8$
shows why we must allow $-1$. In the valuation test the possible
replacement is even simpler. A sufficiently large power of three
would allow us to reach the same state using only ones when
$b\ge0$. See [the proof](../research_directions/inverse-competition-2026-12-13/ONE.md), including $b=-1$,
and the [Lean strip](../lean/Collatz/StripOne.lean) and
[valuation lemma](../lean/Collatz/ValuationGate.lean).

For a least shortcut failure $4n-1$ the first two steps take it
to $9n-1$. [Lean checks](../lean/Collatz/Deficit.lean) that the
first record from there is $1$ or $011$. For every depth we need
both $n\in K_k$ and $P^k(n)\ge4n/9$. Section 6.22 explains why
keeping the second requirement matters.

## 4.35. How much can a least source imitate?

**Theorem S53 (every interior word).** Every prescribed $m$-bit
shortcut pattern with $m\ge1$ fits inside a first-record path of
length $7m+5$ from an entire progression of least sources. Every
later state on this segment exceeds its start. No smaller positive
integer can meet any of these states at matching balance.

For a pattern $U$, take

$$
 1^{3(m+1)}\,0\,1^{2m}\,U\,1^{m+1}.
$$

The initial ones give room for the later contractions. The less
obvious part is why a rival cannot take a shorter route. In the
shifted value $X=x+1$ the two rules are $3X/2$ and $(X+1)/2$.
For a tail $W$ after $A$ initial ones, let $D_W$ be the numerator
obtained by applying its rules formally from $X=0$ over denominator
$2^{|W|}$. When $W$ begins with zero and has at most $A/3$ zeros,
a smaller rival at equal balance exists exactly when a tail of
the same length with fewer zeros has the same numerator. In this
construction the first zero alone would give any such rival too
large a numerator. The [full proof](../research_directions/inverse-competition-2026-12-13/PADDING.md) uses a
[Lean lemma about signed inverse steps](../lean/Collatz/Shadow.lean).

A fixed forbidden substring anywhere in the path cannot explain
eventual loss. The construction changes the start with the word.
The question still open is what happens long after the initial
bits of **one specified source** have been read.

**Proposition S54 (shorter paths).** Suppose a source survives
every depth. Consider any prefix with distinct shortcut inputs all
at least $2^{71}$. No path from the section can reach its endpoint
at the same balance with fewer odd steps.

Indeed the longer path would have to start more than $6/5$ as
high. Either path might have overshot the meeting balance.
Continue until the first record above both earlier maxima to see
why that smaller start is impossible. [The written proof](../research_directions/inverse-competition-2026-12-13/CORRECTION.md)
bounds the cumulative logarithmic correction by $1/10$, using an
exact rational computation. Applying the height hypothesis to an
unknown nonconverging trajectory uses Bařina's external verification.
The estimate permits a single traversal of a cycle. Repeated laps
can accumulate further correction.

## 4.36. How long must a single source defend its record?

The temptation after S54 is to ask whether one source wins
forever. We can ask a finite question at each input. Use ordinary
shortcut steps from $9n-1$, with balance equal to odd inputs minus
even inputs. A path is **optimal** if no path from another positive
section index, or from the same index at a different time, reaches
its endpoint with equal balance and a better pair

$$
 (\text{number of steps},\ \text{starting index}).
$$

Compare the number of steps first. A shorter path wins even from
a higher index. Either path may have crossed the final balance
earlier. For endpoint $z$ and elapsed time $t$ we need only consider
starts at most $2^t z$. Alternatively go backwards from $z$ for at
most $t$ steps, keeping the valid branches. This is finite, though
it can be expensive.

**Theorem S55 (a sufficient horizon, Lean).** Write
$\ell(n)=1+\lfloor\log_2 n\rfloor$. Suppose that for **each**
positive $n$ the path from $9n-1$ reaches 1 or loses optimality
by time $2^{22}\ell(n)$. Then Collatz holds.

The universal premise is open. The measured length is that of
the index $n$, and the clock counts individual shortcut steps.
For example, at $n=52$ the path $467,701,1052,526,263$ ends
at balance zero. Index 39 gives $350,175,263$ at balance zero
in just two steps. Once the first path loses, appending any
common continuation preserves its loss. Thus every prefix of
a winning path also wins.

**Why this handles a cycle.** Assume a failure from $X=9n-1$.
Take its first visit to a very high balance $k$. Choose the best
path there at that balance, starting at $Y=9m-1$ and taking $u$
steps. This path also fails and $u\ge k$. Suppose all failures
stay at least $N$. Each excess odd step of the original is paired
with an excess even step, costing a factor at most $(3+1/N)/4$.
The remaining odd steps give

$$
 Y\le X(1+1/(3N))^u,\qquad
 \ell(m)\le\lfloor u/N\rfloor+1+\ell(X).
$$

The second estimate follows by grouping $N$ factors at a time.
Eventually $u\ge(N-1)\ell(m)$. The winning path therefore defeats
the proposed test at **its own** index $m$. The winners may change
as $k$ increases. Repeated laps cause no problem. Take $N=2^{22}+1$
from the verified interval.

[Horizon.lean](../lean/Collatz/Horizon.lean) proves the implication
as `Collatz.Optimum.criterion22`. The [cycle refinement](../research_directions/optimal-prefixes-2026-12-13/CYCLE.md)
uses Bařina's external verification for a longer allowed horizon.
It also treats an alternative rule allowing a longer rival from
a smaller start. Neither result bounds convergence times or
cycle lengths.

## 4.37. What happens after the input bits run out?

**Theorem S56 (sparse starts).** Infinitely many powers of two
$n$ remain optimal for more than $4\ell(n)/3$ steps, by a margin
growing at least logarithmically in $\ell(n)$. In a separate
family $n=5\cdot2^A$, any prescribed binary word can occur
strictly after the first $\ell(n)$ steps while optimality persists.
Both results hold even if the time and the starting value are
required to be separately minimal among all positive visitors
at equal balance. The path stays above its start after time zero.

Here is the selection trick. Index $2^A$ starts with $A$ odd
inputs, reaching $9\cdot3^A-1$. Follow its next $t$ steps and
count their zeros $d$. Provided $A\ge3d$, try each exponent from
$A-d+1$ to $A$ and keep the first that matches **both** the
endpoint and the total odd count after its own initial run and
$t$ more steps. At $A=30,t=10$ this gives exponent 27. We get
37 protected steps with only 28 input bits.

Why does changing the exponent help? Those two equalities leave
the tail numerator of S53 unchanged. Choosing the earliest match
gives the fewest tail zeros at that numerator. S53 now excludes
a smaller source. A faster path even from a higher start would
overshoot the endpoint by the multiplier estimate in
[the construction](../research_directions/optimal-prefixes-2026-12-13/BEYOND.md).
The selection changes balance when it changes the exponent.
The comparison selects a new example. It does not defeat the original one at equal balance.

For a prescribed $m$-bit word $U$, instead choose the tail
$0\,1^{2m+1}U1^{m+1}$. Adjust the exponent of $5\cdot2^A$ so
that $45\cdot3^A-1$ starts this tail. The initial 011 makes
the required power of three congruent to 3 modulo 8, precisely
the residue that odd powers can lift to arbitrary binary precision.
[PowerLift.lean](../lean/Collatz/PowerLift.lean) checks this lifting
step. The full theorem uses written arguments. S56 rules out
a short universal deadline at the factor $4/3$ and also any
position-independent forbidden factor after the input bits.

## 4.38. A negative orbit inside a pair of positive paths

Cancel any common final letters of two paths meeting at equal
balance. If the final digits now differ, the two inputs there
satisfy $u=3v+1$. A shared digit immediately before them must
be zero, since two odd steps would have put both at 2 modulo 3.

**Theorem S57 (signed parametrization).** Suppose the two
remaining tails are $U00,U01$, with $U$ of length $L$ and
containing $h$ ones. Their possible positive starts are exactly

$$
 A=3\cdot2^Ld-a,\qquad B=2^Ld-a,\qquad 3^hd\equiv3\pmod4,
$$

where $d,a$ are positive integers and the signed shortcut from
$-a$ follows $U$ to $-1$.

The signed starting value is $(3B-A)/2$. The common affine
map preserves this combination because its coefficients add to one.
Immediately before the last two steps the combination equals
$-1$. [Premerge.lean](../lean/Collatz/Premerge.lean) checks both
directions in `Collatz.Premerge.classification`. In the example
of 52 and 39 the tails begin at $1052$ and $350$, so $a=1$,
$d=351$ and $U$ is empty.

**Proposition S58 (a late merger needs edits).** Let two positive
starts at most $X$ meet at a nonperiodic value with distinct final
bits. Write $D$ for the edit distance of their parity words, charging
one per insertion, deletion or substitution. With $\kappa=\log_2 3$
their longer duration is at most

$$
 (1+\log_2(X+1))\,\frac{\kappa^D-1}{\kappa-1}.
$$

Each matching run of length $r$ needs a difference of states
divisible by $2^r$. The states cannot coincide earlier. Unequal
remaining times would make the endpoint periodic, and equal
remaining times would force equal final bits. At maximum clock
$p$ the two states are below $(X+1)(3/2)^p$. The next edit
therefore leaves the clock at most $\kappa p+1+\log_2(X+1)$.
Iterate this inequality from zero.

A different count ignores the leading length excess and compares
the remaining letters from the right. Assume a shorter section
rival and the floor $4n-1\ge16384$ throughout the original path.
With exactly one mismatch, the [classification and finite proof](../research_directions/optimal-prefixes-2026-12-13/EDIT.md)
leave four possible pairs $R,j$ for the two words
$R\,0^j1^u00$ and $0^j1^u01$.

| $R$ | $j$ | Example indices $n,m$ with $u=4$ |
|---|---:|---:|
| 11 | 0 | 4160, 3120 |
| 0111 | 0 | 4295, 2416 |
| 110011 | 0 | 7092, 2992 |
| 11101010 | 1 | 15496, 4903 |

The third row already loses on its first four letters, 1100,
by the first row with $u=0$. Three tests suffice for existence.
The finite proof uses [an exact checker](../research_directions/optimal-prefixes-2026-12-13/check_edit.py).
The existence of a rival with any number of differences remains open.

## 4.39. Marking the steps that might need a tree rank

Write $h_j$ for the number of odd inputs among the first $j$
shortcut steps from $x$. Start at score zero and add two at an
odd input, subtract three at an even one. Mark $x>32$ if the score
stays strictly positive at every step through $\lfloor\log_2 x\rfloor$.
The three-letter test accepts 110 and rejects 101, although they
have the same counts.

**Theorem S59 (time between marks).** Suppose the first $t$
inputs from $x$ exceed 32. If $V$ of them are marked, then

$$
 t\le b(x)+33V,\qquad b(x)=\lfloor\log_2(x^{32})\rfloor .
$$

At an unmarked input above 32 there is a prefix of length
$j\le\lfloor\log_2 x\rfloor$ with $5h_j\le3j$. As long as the
inputs exceed 32, every odd multiplier is at most $97/64$.
Together the steps give $2^j(T^jx)^{32}\le x^{32}$, so the budget
$b$ pays for the whole prefix. If the clock ends earlier, its
remaining length is already covered by $b(x)$. At a mark we spend
one step and the budget can rise by at most 32. See the
[proof in Lean](../lean/Collatz/Excursion.lean).

Thus a positive input reaches a mark or the base $[1,32]$ within
$b(x)$ steps. From a mark take one step, then perform the same
bounded search. Call the result $J(x)$. For example,

$$
 63\longrightarrow95\longrightarrow91\longrightarrow103 .
$$

This is a separate clock from the landing map and the record map.
[Lean checks](../lean/Collatz/ExcursionReturn.lean) that a well-founded
decrease on all mark-to-mark jumps suffices. Given positive ordinal
labels on marks and zero on the base, let $z$ be the next mark
or base point including the current input, and let $d$ be its
distance. Then $\omega\cdot\alpha(z)+d$ decreases on every step
before the base. A jump may reset the finite part.

**A test for a tree encoding.** In binary the first jump inserts
a zero, taking 111111 to 1011111. For every $m\ge6$ the same
immediate jump takes $1^m$ to $10\,1^{m-1}$. Both points are
marked. A rank that can only increase or stay equal on digit
insertion fails this test. A useful tree construction would have
to let arithmetic reorganize the tree. [The full note](../research_directions/optimal-prefixes-2026-12-13/HYDRA.md)
explains why the order of siblings also matters.

## 4.40. What would force unbounded ordinal degree?

A single terminating run has a finite countdown. If all runs
terminate, one can compute a rank simply by running to 1.
To ask a noncircular question we choose **primitive recursive**
(PR) rank computations. These allow composition, iteration for
a specified number of steps and bounded search. This is one
precise choice of permitted computations.

**Theorem S60 (fixed tuples and missed decreases).** A PR
bound on all shortcut stopping times is equivalent to a PR rank
below $\omega^k$ for some fixed $k$ on the marked returns. In
that case a PR natural-valued rank already suffices. The time
bound still follows if a PR $k$-tuple is allowed to fail to
decrease on at most $r(y)$ mark-to-mark transitions from each
initial mark $y$, with $r$ primitive recursive.

A rank below $\omega^k$ has $k$ natural coefficients. Compare them
from highest to lowest. For example, a pair $(a,b)$ represents
$\omega a+b$. If it decreases at every jump, then within $b+1$
jumps the first coordinate must drop or the run must end. Read
the new second coordinate and repeat. At most $a+1$ such blocks
are needed, even if the second coordinate can reset very high.
The same argument works by induction on any **fixed** dimension.
Iterate the resulting deadline $r(y)+1$ times. A path continuing
through all those blocks would miss at least one decrease per
block. Convert the deadline back to shortcut time by S59.
Conversely bounded search gives the exact remaining time once
a PR time bound is available.

**Theorem S61 (widely separated states).** Fix any nondecreasing
PR functions $G,L$. One can select a PR decidable set $S$ of marks
such that

$$
 y<z\text{ in }S\implies z>G(y),\qquad
 y\in S\implies T^j y>y\quad(1\le j\le y+L(y)).
$$

**Assuming no nontrivial cycles**, a PR bound on the missed
decreases of one fixed PR tuple just on paths starting in $S$
would give a global PR time bound. The comparisons include later
marks outside $S$.

For example set $G(y)=L(y)=2^y$. Assign to each input $x$ its
own band $(B,2B]$ above $x$, with successive bands as far apart
as required. If the trajectory reaches a sufficiently high value,
take the minimum after the last visit at or below $B$ before that
rise. It is at most $2B$ and has a long excursion ahead, since
no step more than doubles. A bounded search selects one such
witness per band. If it finds none, either the original path has
finished within the bound or a state repeats. This is where the
cycle hypothesis enters. The search is intentionally enormous.

Suppose now that all starts terminate but no fixed PR tuple
works. Write a proposed decreasing ordinal as $\omega^k Q+R$
with $R<\omega^k$ and PR low coefficients. Whenever $R$ fails
to decrease, $Q$ must strictly drop. For each fixed $k$ and
every proposed PR budget $r$, infinitely many $y$ in the selected
set would need **more than $r(y)$ changes in the high part**.
Finitely many exceptions could be absorbed by a constant.
This conditional conclusion does not establish that any such
starts exist.

**Theorem S62 (a test on original sources).** Choose a PR horizon
$D(n)$. Retain $n$ if no smaller positive start reaches any of its
states through time $D(n)$ within that same time allowance on the
other path. A PR time bound on the retained starts implies a
global PR time bound, with no cycle hypothesis.

Indeed either a start is retained or it meets a smaller start
within the budget. In the latter case add the budget to the time
already sufficient for smaller starts, allowing one extra step
if the meeting is on the cycle of 1. Sum the bounds by primitive
recursion. The [first overrun proof](../lean/Collatz/FirstOverrun.lean)
also excludes late visitors. This test concerns starting points.
Each selected state in S61 already has a smaller visitor in its
own history. The [extended argument](../research_directions/optimal-prefixes-2026-12-13/TUPLES.md)
and [Lean inventory](../lean/README.md#finite-tuples-and-sparse-tests)
distinguish these reductions.

## 4.41. Reading and continuation map

The sources below are the most direct entry points for continuing this chapter's work. Each separates ordinary proofs from finite validation and records the hypotheses that must survive reuse.

- [Global bridge](../research_directions/sufficient-set-mergers-2026-12-08/global/SUFFICIENT_SET_GLOBAL_BRIDGE.md): primary theorem scope, strong induction, and the genuine two-arm family.
- [Dyadic lifts and one-run family](../research_directions/sufficient-set-mergers-2026-12-08/arithmetic/DYADIC_LIFTS_AND_RUN_FAMILY.md): canonical normalization, exact $1/6$ density, and source/endpoint distinctions.
- [Expanding return cylinders](../research_directions/sufficient-set-mergers-2026-12-08/expanding/EXPANDING_RETURN_CYLINDERS.md): every repeated cylinder, its 63 exits, five additional classes, and the bounded coverage experiments.
- [Residual inverse family](../research_directions/sufficient-set-residuals-2026-12-08/arithmetic/RESIDUAL_INVERSE_FAMILY.md) and [post-exit returns](../research_directions/sufficient-set-residuals-2026-12-08/dynamics/POST_EXIT_RETURN_CYLINDERS.md): the depth barrier, the length-19 prefix family, growing even-run refinements, and the common no-descent prefix.
- [Recursive prefix families](../research_directions/recursive-sufficient-set-2026-12-08/arithmetic/RECURSIVE_PREFIX_FAMILIES.md) and [exact source coverage](../research_directions/recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md): all eligible EE-seeded families, their fixed-source collapse, the excluded seventeenth annulus, and the finite-base obstruction.
- [Generalized certificates](../research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md): the complete fixed-word compiler and normalized source coordinates.
- [Inverse-language literature](../research_directions/sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md): Stérin's exact fixed-budget language, the odd-budget barrier, and source-preserving graph requirements.
- [December 9 assessment](../research_directions/strategy-assessment-2026-12-09/POST_REPORT.md): uniform-center criteria, refined anchors, bounded nonfindings, and precise continuation conditions.

For external background on finite parity coding and its $2$-adic interpretation, see [Bernstein–Lagarias](https://websites.umich.edu/lagarias/doc/bernstein.pdf) and [Laarhoven–de Weger, *The Collatz conjecture and De Bruijn graphs*](https://arxiv.org/pdf/1209.3495). For proof-producing complete-cover and rewriting methods, see [Applegate–Lagarias](https://arxiv.org/pdf/math/0103054) and [Yolcu–Aaronson–Heule](https://arxiv.org/pdf/2105.14697v3). Those methods motivate possible resolvers; none supplies the missing order-sensitive cover for the current annulus without an additional argument.

# 5. The Mersenne, endpoint, and arithmetic program

## 5.1. What this program tries to prove

The older research program follows explicit integers through a long initial ascent and asks why their actual continuation must eventually compensate for that ascent. Its principal family is

$$
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1,\qquad r\ge1.
$$

The all-one binary expansion of $N_r$ forces $L_r$ initial odd shortcut steps. The resulting growth is known exactly. The difficult question concerns the later steps of the **same integer**, with descent always measured against $N_r$.

Several successful results concern this family: exact parameter cylinders; infinitely many valid reduction certificates in related exponent classes; exclusions of specified structured words; growing families of forbidden endpoint profiles; actual restrictions on residence near the original target; and exact arithmetic interfaces for possible contradictions. None establishes descent of every $N_r$. Even that statement would need a separate coverage or closure argument before proving Collatz for all positive integers.

The chapter develops the program in the order needed to resume it:

1. Establish when coefficient contraction really implies descent.
2. Normalize the Mersenne ascent while retaining its original growth.
3. Separate exact source selection from estimates over formal words.
4. Translate a retained endpoint failure into occupation and carry.
5. State the successive upper-bound criteria, preserving their different ledgers.
6. Explain what source arithmetic and Diophantine approximation currently add.
7. Identify the missing implication in each proposed contradiction.
8. Compare smaller exponents, then test what can still fail at one exceptional input.

The current primary project is smaller-source mergers in the sufficient set described in the preceding chapters. This older program remains useful as an actual-integer test and as a source of precise arithmetic subproblems. Its most flexible continuation target is first coefficient crossing within a generous proved budget, not necessarily the original linear deadline.

Throughout this chapter, $\log$ denotes the natural logarithm unless a base is displayed. Rational height means $H(a/b)=\max(|a|,b)$ for a reduced fraction with $b>0$; bit height means the corresponding integer binary length, with the explicitly stated lower cutoff when one is used.

The principal overview sources are [actual parity](../research_report/sections/actual_parity.tex), [critical reassessment](../research_report/sections/critical_reassessment.tex), and the [endpoint continuation](../research_directions/endpoint-height-selection-2026-12-08/README.md). Statements below marked “inherited” summarize established repository proofs with their original hypotheses; they do not claim a new formal verification.

## 5.2. Coefficient crossing and actual descent

For an actual shortcut word of length $t$ with $s$ odd inputs, write

$$
T^t(N)=\frac{3^sN+\beta}{2^t},\qquad \beta\ge0.
$$

The multiplicative coefficient is $3^s/2^t$. Its crossing below one is not automatically actual descent: the positive ordered offset $\beta/2^t$ remains. The first crossing has additional structure that controls this offset. An initial even step already descends and requires no offset estimate.

**Theorem E1 (proved, with an imported logarithmic estimate; first-crossing transfer).** Suppose a word has coefficient at least one at every proper prefix and coefficient below one at its endpoint. If it has $s\ge1$ odd inputs, then

$$
t=t_s:=\lceil s\log_2 3\rceil,\qquad
\beta\le s3^{s-1}.
$$

Define

$$
\tau(s)=\frac{s3^{s-1}}{2^{t_s}-3^s}.
$$

For an actual word starting at $N>\tau(s)$, its coefficient crossing is also its first actual descent. The repository's stated Rhin estimate gives

$$
\tau(s)<\frac{s\,t_s^{13.3}}3
\le\frac{s(2s)^{13.3}}3
<\frac{2^{14}s^{15}}3.
$$

Consequently, every actual first crossing with at most $K$ odd inputs gives descent if

$$
2^{133}K^{143}\le(3N)^{10}.
$$

**Proof.** The last letter is even; otherwise the coefficient would increase at the crossing. Therefore $2^{t-1}\le3^s<2^t$. If the $j$th odd input is at zero-based position $i_j$, the preceding multiplier condition gives $2^{i_j}\le3^{j-1}$. Its contribution to the final numerator is $2^{i_j}3^{s-j}\le3^{s-1}$. Summing proves the offset bound. Thus $N>\tau(s)$ makes $\beta<(2^t-3^s)N$. Earlier coefficients are at least one and earlier offsets are nonnegative.

For the quantitative estimate, apply the imported lower bound to the nonzero positive form $t_s\log2-s\log3$. Since $e^x-1>x$, this gives the displayed bound on $\tau(s)$. Raising the sharper sufficient comparison $3N\ge2^{13.3}K^{14.3}$ to the tenth power gives the exact integer budget.

**Meaning.** The offset problem has an effective solution in a large range. Existence of the crossing remains unproved. The source proof is [arithmetic approximation](../research_report/sections/arithmetic_approximation.tex), label *approx:crossing*. The imported universal estimate is attributed to [Rhin](https://doi.org/10.1007/978-1-4757-4267-1_11); its precise statement was checked through [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf). The repository records that the original Rhin chapter's full proof was not inspected. Do not replace this provenance with a claim of an independently proved logarithmic theorem.

For $N=2^L-1$, a conservative convenient budget is

$$
K_{\rm safe}(L)=2^{\lfloor(10L-133)/143\rfloor},\qquad L\ge14.
$$

Indeed $2^{133}K_{\rm safe}^{143}\le2^{10L}\le(3N)^{10}$. Every fixed polynomial in $L$ eventually fits this exponential budget. A polynomial crossing-time bound would therefore be sufficient, even though no such bound is presently proved. The smaller indices and any finite exceptions introduced by a future theorem require actual certificates.

There is also a useful elementary criterion when the contraction margin is substantial.

**Theorem E2 (proved; robust multiplier criterion).** If the first $t$ actual shortcut steps from $N>0$ contain $s$ odd inputs and

$$
\frac{3^s}{2^t}\left(1+\frac1{3N}\right)^s<1,
$$

then the trajectory descends below $N$ by time $t$.

**Proof.** Under the contrary assumption, each odd input $x_i$ is at least $N$. Multiplication of the actual step ratios gives

$$
\frac{T^t(N)}N
=\frac{3^s}{2^t}
\prod_{\substack{i<t\\x_i\ {\rm odd}}}
\left(1+\frac1{3x_i}\right)
\le\frac{3^s}{2^t}\left(1+\frac1{3N}\right)^s<1.
$$

The proof illustrates a recurring technique: use hypothetical non-descent to bound every additive correction, then contradict the endpoint. It does not assume random parities.

## 5.3. The canonical residual source and its exact parameterization

Put

$$
c_r=
\begin{cases}
29,&r\text{ odd},\\
13,&r\text{ even},
\end{cases}
\qquad
H_r=\frac{3^{L_r+2}+c_r}{64}.
$$

The actual words from $N_r$ to $H_r$ are

$$
1^{L_r}010001\quad(r\text{ odd}),\qquad
1^{L_r}010010\quad(r\text{ even}).
$$

Each has length $L_r+6$ and odd count $L_r+2$. No coefficient crossing occurs before this checkpoint. If $A_r(q)$ counts the odd inputs in the first $q$ shortcut steps from $H_r$, then the original coefficient is below one exactly when

$$
2^{L_r+6+q}>3^{L_r+2+A_r(q)}.
$$

The word “original” matters: a tail may contract relative to $H_r$ while remaining far above $N_r$.

**Theorem E3 (proved conditional implication; linear tail balance).** If

$$
A_r(4L_r)\le\left\lfloor\frac{17L_r}{8}\right\rfloor,
$$

then $N_r$ descends below its own start by shortcut time $5L_r+6$.

**Proof.** At that time the total odd count is at most $25L_r/8+2$. Since $3^{25}<2^{40}$, the coefficient is below $9/64$. Also the odd count is at most $3N_r$, so the correction factor in E2 is less than $3$. Their product is below $27/64$.

**Meaning.** The implication is uniform; the odd-count premise is not proved uniformly. Exact records for $r=1,\ldots,12$ satisfy it, but those twelve cases do not establish a distribution theorem or closure of the family. The stronger-looking half-odd condition in a $3L_r$ tail already fails at several small parameters. See [checkpoint and balance proofs](../research_report/sections/actual_parity.tex), labels *parity:checkpoint* and *parity:balance*, and [finite trajectory records](../collatz_ordinal/actual_parity/computation/RESULTS.md).

The parameter itself has exact dyadic structure. Write $r=2u+\epsilon$. Then

$$
\mathcal H_0(u)=\frac{3\,9^{9^u+1}+13}{64},\qquad
\mathcal H_1(u)=\frac{3\,9^{3\cdot9^u+1}+29}{64}.
$$

**Theorem E4 (proved; parameter-to-word isometry).** For distinct nonnegative integers $u,v$,

$$
v_2(\mathcal H_\epsilon(u)-\mathcal H_\epsilon(v))=v_2(u-v).
$$

Each branch extends to a bijective isometry of $\mathbb Z_2$. Every binary word of length $q$ is the actual initial tail word on exactly one class $u\bmod2^q$, equivalently one class $r\bmod2^{q+1}$ within the selected parity branch.

**Proof.** Apply $v_2(9^a-9^b)=3+v_2(a-b)$ twice. The numerator difference has valuation $6+v_2(u-v)$; division by $64$ gives the identity. It induces permutations of every finite dyadic residue ring. Composing with the parity-code isometry proves the word statement.

This yields exact modular digit lifting without constructing the enormous integer $N_r$. It also establishes a limitation: every fixed finite all-odd tail occurs at positive parameters, while the compatible infinite all-odd code corresponds to a nonordinary dyadic parameter. Changing a parameter to realize a longer word also changes $L_r$ and the ascent that must be paid. Fixed-depth uniformity is not a bound at the moving depth $4L_r$.

The parameter identity is proved in [STRUCTURE.md](../collatz_ordinal/actual_parity/structure/STRUCTURE.md). The general conjugacy background is [Bernstein–Lagarias](https://doi.org/10.4153/CJM-1996-060-x).

### Complementary inverse certificates

Inverse arithmetic can bypass a difficult forward segment by finding a smaller integer with the same future. One substantial family already proved is

$$
L\equiv19\pmod{2\cdot3^{13}},\qquad
m_L=\frac{2^{22}(2^L-1)-6016777}{3^{14}}.
$$

For every positive $L$ in this class, $m_L$ is a positive integer below $2^L-1$ and the two sources meet by explicit two-phase and six-phase paths. The exact size margin is

$$
3^{14}\bigl((2^L-1)-m_L\bigr)
=588665(2^L-1)+6016777>0.
$$

The congruence and size argument are different parts of the proof. This infinite exponent family meets the special exponents $L_r=2\cdot3^r+1$ only at $r=2$; it must not be described as an infinite residual-family solution.

A useful short-word theorem says that, for $Y=3^k2^L-1$ and an inverse word of length $1\le t\le L$ and odd count $s$, an integral inverse is positive, actual, and below $2^L-1$ exactly when $3^k2^t<3^s$. Its converse uses the imported separation between powers of two and three.

The adaptive residual testbed therefore asks for growing ordered words satisfying both

$$
3^s\mid2^t(3\cdot2^{L_r}-1)-\beta,\qquad
3^s>3\cdot2^t.
$$

The first condition is divisibility; the second is the size gate. Arbitrarily long integral inverse prefixes are not enough. A useful next result would supply a computable word rule on an explicit unbounded progression of $r$, with both gates proved. Sources: [uniform merger](../collatz_ordinal/arithmetic_reductions/UNIFORM_MERGER.md), [complete two-phase inversion and checkpoint restrictions](../research_report/sections/arithmetic_reductions.tex), [short cofactor theorem](../research_report/sections/arithmetic_approximation.tex), label *approx:cofactor*, and [adaptive inverse targets](../historical/branch-plans-2026-12-08/inverse-certificates/TARGETS.md).

## 5.4. Exact source selection and the unpaid original-target debt

An odd-checkpoint valuation word has cumulative sums $S_i$ and ordered numerator

$$
B_0=0,\qquad B_{i+1}=3B_i+2^{S_i}.
$$

Starting at a prescribed odd integer $z$, its formal endpoint is

$$
x_n=\frac{3^nz+B_n}{2^{S_n}}.
$$

For a complete word, actualness is equivalent to

$$
3^nz+B_n\equiv2^{S_n}\pmod{2^{S_n+1}}.
$$

The extra bit enforces terminal oddness, not merely integrality. Backwards induction then recovers every exact preceding valuation. This is the arithmetic information lost when a proof optimizes over real endpoints or unrestricted positive compositions.

### Height selects a single source, not a typical source

For a positive composition of $s$ into $n$ valuations, let $R$ be its least positive odd source representative modulo $2^{s+1}$. Suppose only the first $h$ source bits are retained, where $h=\operatorname{bitlength}(z)\le s$.

**Theorem E5 (proved; height selector).** On the cylinder $R\equiv z\pmod{2^h}$,

$$
R<2^h\quad\Longleftrightarrow\quad R\le z
\quad\Longleftrightarrow\quad R=z.
$$

If the remaining cylinder corresponds to $m$ positive parts with total $u$, its size is $\binom{u-1}{m-1}$. The proportion selected by the height condition is exactly zero or

$$
\binom{u-1}{m-1}^{-1},
$$

according as the prescribed actual word has the requested total.

**Proof.** The representatives in the cylinder are $z+j2^h$ with $j\ge0$. Only $j=0$ lies below $2^h$. The complete source congruence selects exactly the actual word if its total agrees.

A polynomially small exceptional proportion in an exponentially large cylinder need not eliminate this single word. Even a sharp ensemble law leaves a pointwise selection problem. The density chapter explains the conditioned laws; the present use is the exact selector in [source height and target debt](../research_report/sections/height_selection_and_debt.tex), label *height:selection*.

### A restart does not erase previous growth

After partially exposing a source cylinder, the adjusted suffix can start at a positive rational $\zeta$ of denominator at most three. If its positive valuations have total $u$ and length $m$, write

$$
y_m=\Lambda\zeta+F_m,\qquad
\Lambda=\frac{3^m}{2^u},\qquad F_m>0.
$$

The actual original target remains $N$, even if $\zeta$ is much larger.

**Theorem E6 (proved; remaining height debt).** Let $m\ge1$ be an integer. Suppose the suffix checkpoints $y_1,\ldots,y_m$ all remain at least $N\ge1$. Then

$$
\zeta\ge\frac{2N-1}{3},
$$

and, with

$$
E_N(m)=\left(1+\frac1{2N-1}\right)
       \left(1+\frac1{3N}\right)^{m-1},
$$

one has

$$
N\le y_m\le\Lambda\zeta E_N(m),\qquad
0<F_m\le\Lambda\zeta(E_N(m)-1).
$$

Consequently

$$
u-m\log_2 3\le\log_2(\zeta/N)+\log_2 E_N(m).
$$

**Proof.** The first positive valuation gives $3\zeta+1\ge2N$. Multiply the exact step ratios. The first correction is at most $1+1/(2N-1)$, and every later correction is at most $1+1/(3N)$. Subtract $\Lambda\zeta$ for the offset bound.

The exact endpoint test is $F_m<N-\Lambda\zeta$. If the right side is nonpositive, even a contracting suffix cannot descend below $N$. For example, at residual parameter $r=2$, the odd source is $163443019$, while $N=524287$. Its first three valuations $(1,2,5)$ end at $17238131$: a large contraction relative to the checkpoint, still above the original source.

The theorem is *height:debt* in [the source-height section](../research_report/sections/height_selection_and_debt.tex). Any proposed restart argument must either retain this debt or produce an independently justified smaller-source merger.

## 5.5. The restricted endpoint contract

The detailed carry program fixes the much narrower progression

$$
r=4+2^{54}j,\quad j\ge0,\qquad
L=2\cdot3^r+1,\qquad N=2^L-1,
$$

$$
H_r=\frac{3^{L+2}+13}{64},\qquad
z=\frac{H_r}{2}=\frac{3^{L+2}+13}{128}.
$$

The clock from $N$ reaches $z$ at original time $L+7$. The residual shortcut clock begins at $H_r=2z$, so odd checkpoint $y_i$ occurs at residual time $1+S_i$. The common actual valuation prefix is

$$
P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),
\qquad p=16,\quad S_p=51.
$$

Its endpoint is denoted $x=y_p$. These restrictions must be stated when using the later constants. They are not established for every residual parameter.

Define

$$
\kappa=\log_2 3,\quad
\Gamma_i=\frac{3^{L+i+2}}{2^{L+7+S_i}},\quad
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
$$

$$
\delta_i=U_i-S_i,\qquad
\theta_i=\{(L+i+2)\kappa\},\qquad
f_i=2^{-\theta_i}.
$$

Thus $\Gamma_i=2^{\delta_i}/f_i$. The coefficient $\Gamma_i$ includes the complete ascent from $N$.

**Theorem E7 (proved in the stated range; exact survival barriers).** For an actual word with $r\ge4$ and $1\le n\le3L-2$, survival above $N$ through its endpoint is equivalent to

$$
\Gamma_0>1,\qquad S_i\le U_i\quad(1\le i\le n).
$$

**Proof.** Any first crossing before this endpoint has at most $L+n+2\le4L$ odd inputs. E1, with the explicit finite-budget comparison for $L\ge163$, makes that crossing an actual descent. Conversely, the displayed barriers keep all endpoint coefficients above one; inside each odd block the coefficient first rises and then decreases to its endpoint value. All affine offsets are nonnegative.

The same argument gives a useful real height interpretation for guarded formal endpoints:

$$
2^{\delta_i}N<x_i<2^{\delta_i+1}N.
$$

For the upper bound, append $\delta_i+1$ formal even letters and apply the affine first-crossing offset estimate. Actualness is needed to turn this formal estimate into a statement about the prescribed orbit. Sources: [guarded residual pruning](../research_report/sections/residual_carry_pruning.tex), labels *carryprune:budget* and *carryprune:barrier*, and [trajectory height bands](../research_report/sections/trajectory_bridges.tex), label *trajectory:height-band*.

### The one endpoint case being attacked

The retained horizon and old exposed cut are

$$
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad
s=U_n,\quad u=s-51,\quad
d=\lfloor3m/4\rfloor,\quad q=p+d.
$$

The terminal total is **critical**, $S_n=U_n$, so $\Gamma=\Gamma_n\in(1,2)$. Put $\Lambda=3^m/2^u$ and

$$
H=\sum_{i=p+1}^{n-1}f_i,\qquad
A=\frac{\Lambda}{3}+\frac{\Gamma}{3}H.
$$

The unrestricted formal maximum after $P$ is $\Lambda x+A$. For the retained depth-nine band define

$$
a_0=1+\Lambda,\quad c_0=\frac{62\Gamma}{3},\quad
W=A-c_0-a_0,
$$

$$
B_-=a_0+\frac W3,\qquad B_+=a_0+\frac{2W}{3}.
$$

The complete endpoint contract requires actualness, all preceding barriers, the critical total, feasibility

$$
\Gamma_0>1,\quad m\ge64,\quad u-m\ge36,\quad W>0,
$$

and an endpoint $Y$ satisfying

$$
Y\text{ odd},\quad 3\nmid Y,\quad Y\ge N,\quad
B_-\le Y-\Lambda x\le B_+.
$$

No suffix is fixed in this band. Guarding through $q$ alone does not assert any of these future endpoint conditions. A theorem excluding this contract excludes one well-defined residual case; it does not cover all totals or all endpoint bands.

This band constrains possible survivors. The purpose is to show that an actual orbit **cannot continue surviving** in the case. It is not a region designed to prevent descent. The complete specification is [growing-switch exclusion](../research_report/sections/growing_switch_exclusion.tex), label *grow:contract*.

## 5.6. Growing and interrupted families: what is excluded

The ordered endpoint numerator is increasing in each free cumulative sum $S_i$. This allows simultaneous coordinatewise optimization. The important advance was to optimize entire growing families and every remaining completion, instead of checking one proposed word.

Choose disjoint even-length index intervals

$$
I_j=(a_j,b_j],\qquad b_j-a_j=2q_j>0,
$$

inside $p+1,\ldots,n-1$. Let $K$ be their total length, $J$ their number, and $G$ the number of nonempty complementary intervals. Impose the all-prefix cap

$$
S_{a_j+h}\le U_{a_j}-1+\lceil3h/2\rceil
\qquad(1\le h\le2q_j).
$$

**Theorem E8 (proved; exact interrupted maximum and exclusion).** The formal family is nonempty. Its maximum endpoint is $\Lambda x+C_I$, where

$$
C_I=A-\frac{\Gamma}{3}(H_I-R_I),
$$

$$
H_I=\sum_{i\in I}f_i,\qquad
R_I=10\sum_{j=1}^Jf_{a_j}\bigl(1-(8/9)^{q_j}\bigr)<10J.
$$

Under the complete endpoint contract, the integer inequality

$$
108477K\ge
72682(m-1)+1530000J+60000G+2950000
$$

implies $C_I<B_-$ and excludes every completion in that family.

**Proof of the exact maximum.** The cap stays below the original barrier because $\kappa>3/2$. Its increments are positive and join the surrounding maximal barriers positively. Set every capped coordinate to its cap and every other free coordinate to its barrier. This simultaneously maximizes the ordered numerator. On one interval, its normalized contribution is

$$
f_a\sum_{h=1}^{2q}\frac{2^{\lceil3h/2\rceil-1}}{3^h}
=10f_a(1-(8/9)^q).
$$

Subtracting from the unrestricted maximum gives the formula.

**Inherited proof outline for the threshold.** Uniform rotation-sum estimates use the rational constants $\alpha=7159/10000$ and $\beta=36341/50000$, with bounded endpoint errors. Applying them separately to the capped and complementary intervals, while charging $R_I<10J$, yields the displayed integer inequality. The complete calculation is [interrupted envelopes](../research_report/sections/interrupted_envelopes.tex), labels *envnew:interrupted-maximum* and *envnew:interrupted-exclusion*.

A particularly usable corollary has $K=2\lfloor3m/8\rfloor$ and at most $\lfloor m/200\rfloor$ consecutive capped blocks, for $m\ge3049$. Thus linearly many restarts are allowed. With any specified sublinear restart bound, the asymptotic formal threshold is $K=2m/3$. Below it by a fixed proportional margin, formal near-completions persist along the stated schedules. This is a limitation of that relaxation, not evidence that those words are actual.

The source-cover component makes the finite membership question exact. Pair eligibility forms a path matching problem; maximal coverage is $2\nu$, where $\nu$ is its matching number. A separate dynamic program maximizes the restart-and-gap-adjusted score. If its optimum satisfies

$$
\mathcal M\ge72682(m-1)+2950000,
$$

the interrupted exclusion applies. Maximum capped length alone does not pay the restart cost. One bad aligned pair can defeat every full-prefix partition.

These are useful certificate algorithms, but no theorem forces the prescribed actual word to pass their score. Read [source-cover geometry](../research_report/sections/source_cover_geometry.tex), labels *covnew:capacity* and *covnew:score*, and the [growing-family component](../research_directions/switch-defect-continuation-2026-12-08/README.md).

### Why interval and bounded-suffix searches stalled

Earlier carry pruning reduced the possible integer endpoint window to order $L$ near coefficient crossing. Exact prefix-and-suffix recursions characterize the remaining ordered middle numerator, but full recursion eventually replays the actual trajectory. Interval hulls can contain an admissible integer unattained by any word. Short suffix constraints retain a large middle, and small coprime moduli can be satisfied inside the prescribed interior cells.

The concrete $r=4$ near-completion illustrates the issue. It shares the sixteen-valuation prefix but chooses valuation one where the actual next valuation is two. Its alleged odd endpoint is first even, then nonintegral. All subsequent extensions retain the failed source bit, even while the formal real endpoint stays close to a retained integer carry. Short source-conditioned certificates reject this example; it is not an actual survivor.

The accessible continuation chain is [residual carry reconciliation](../research_directions/residual-carry-reconciliation/README.md), [residual prefix and suffix](../research_directions/residual-prefix-suffix/README.md), [separated-block arithmetic](../research_directions/separated-block-arithmetic/README.md), [interior block phase defects](../research_directions/interior-block-phase-defects/README.md), and the [comparative actual/formal trace](../research_directions/trajectory-bridges/COMPARATIVE_TRACE.md).

## 5.7. Carry turns endpoint failure into an occupation problem

For the restricted source define the original integral cofactor and normalized carry by

$$
C_0=13,\qquad C_{i+1}=3C_i+2^{S_i+7},\qquad
e_i=\frac{2^LC_i}{3^{L+i+2}}.
$$

Direct substitution gives

$$
y_i=\frac{3^{L+i+2}+C_i}{2^{S_i+7}}
=\Gamma_i(2^L+e_i),\qquad
e_{i+1}-e_i=\frac1{3\Gamma_i}
=\frac{f_i2^{-\delta_i}}3.
$$

Every $C_i$ is a positive odd integer, and $3\nmid C_i$ for $i\ge1$. Nevertheless these facts alone do not make the states integral. Actual terminal oddness is exactly

$$
v_2(3^{L+i+2}+C_i)=S_i+7.
$$

Its final occurrence implies the preceding exact valuations by backwards subtraction. This is why the initial cofactor and complete ordered word must be retained at every later anchor.

The carry grows most rapidly when slack is small: those are visits close to the original target. For example,

$$
f_i(16\cdot2^{-\delta_i}-1)_+
=\bigl(48(e_{i+1}-e_i)-f_i\bigr)_+.
$$

Occupation and carry are two coordinates for the same quantity, not independent estimates that can be multiplied.

**Theorem E9 (proved necessary condition and conditional contradiction).** A feasible failure of the retained strict aggregate-loss test satisfies

$$
\Delta e:=e_{q+1}-e_{p+1}>
\frac{34703m-12194703}{1800000}.
$$

Every full actual survivor in the declared central band has such a failure. An independently established bound $\Delta e\le m/60$ therefore excludes the contract for $m\ge2593$.

**Proof outline.** Write the loss failure in reciprocal coefficients, separate the exposed and remaining rotation sums, and apply their rational lower and upper bounds. The resulting reciprocal-coefficient lower bound is three times the displayed carry bound. Its difference from $m/60$ is

$$
\frac{4703m-12194703}{1800000},
$$

positive at $m=2593$. See [source occupation carry](../research_report/sections/source_occupation_carry.tex), label *carrynew:growth*.

Actual guarded checkpoints are pairwise distinct in this horizon. More generally, if $h$ odd steps stay above $N$, have total valuation at most $T$, and

$$
(3N)^{10}\ge h^{10}T^{133},
$$

then their pairwise order agrees with the sign of the corresponding coefficient logarithm. The positive correction is less than $h/(3N)$, smaller than the nonzero logarithmic-form lower bound. The restricted horizon satisfies this budget with $T=4L$. Distinctness is crucial for later counting; it is not a global no-cycle theorem. See [actual order](../research_report/sections/source_cover_dynamics.tex), labels *ordnew:order* and *ordnew:contract-order*.

Loss failure also forces linearly many selected shallow visits, actual extrema in that subsequence, and escape from small finite prime or multiplicative-rank dictionaries. These are **necessary complexities of a hypothetical survivor**. No opposite source-dependent upper bound is known. The prime-counting applications retain zero-defect exceptions and the rank cost of fixed coefficients; they do not assume that the additive cofactor recurrence produces smooth numbers. Sources: [source-cover continuation](../research_directions/source-cover-continuation-2026-12-08/README.md) and [source occupation](../research_directions/source-occupation-2026-12-08/README.md).

## 5.8. What the successive upper bounds accomplish

### The initial source window

An effective $2$-adic logarithmic estimate imported from [Yu](https://www.numdam.org/article/CM_1994__91_3_241_0.pdf) bounds actual constant parity runs. With $V_i=S_i+3$ and $C=2\cdot10^{16}$, the source satisfies

$$
V_{i+1}+4<C V_i(r+1+\log V_i),\qquad V_p=54.
$$

Define

$$
A_r=3^r+21,\quad D_r=C(r+1+\log A_r),\quad
H_r^{\rm early}=
\left\lfloor\frac{\log(A_r/54)}{\log D_r}\right\rfloor.
$$

**Theorem E10 (proved; actual shallow-free prefix).** For $1\le h\le H_r^{\rm early}$, the actual continuation satisfies $S_{p+h}\le U_{p+h}-4$. This requires no assumption about later guards. Moreover

$$
H_r^{\rm early}\sim\frac{(\log3)r}{\log r},
\qquad \frac{H_r^{\rm early}}m\longrightarrow0.
$$

**Proof.** While $V_i\le A_r$, the scalar recurrence is bounded by multiplication by $D_r$. Hence $V_{p+h}+4<54D_r^h\le A_r<U_{p+h}$ throughout the displayed window. Integer rounding gives the slack margin. The asymptotics follow from $m=(17/4)3^r+O(1)$.

The entire accumulated carry over this window has an exponentially small bound in $L$, not merely a small number of shallow visits. Nevertheless its length is negligible relative to the exposed horizon. At elapsed valuation of order $L$, the scalar run inequality becomes weaker than the retained guards, so restarting it does not control later occupation. Sources: [source-sensitive initial window](../research_report/sections/source_occupation_arithmetic.tex) and [source carry upper bound](../research_directions/source-carry-upper-bound-2026-12-08/README.md).

### The adaptive first stop

Let $\tau=\min\{i>p:S_i>U_p\}$ and $\ell=\tau-p-1$. The visits before $\tau$ remain under a fixed static barrier.

**Theorem E11 (proved; stopped carry).** Without assuming a guard at $\tau$,

$$
0\le e_\tau-e_{p+1}
\le \frac{f_p2^{1-\ell}}3\left(1-(2/3)^\ell\right)
<\frac19.
$$

Also $\tau<q$, $\ell\ge H_r^{\rm early}$, and

$$
e_\tau-e_{p+1}<2^{-H_r^{\rm early}}.
$$

**Proof.** If $\ell$ positive valuations have total at most $B$, positivity forces the partial total at position $h$ to be at most $B-\ell+h$. Insert these simultaneous maxima into the exact carry sum. A geometric series gives

$$
e_{p+\ell+1}-e_{p+1}
\le\frac{2^{B-\ell+1}}{3\Gamma_p}
(1-(2/3)^\ell).
$$

Use $B=U_p-S_p$ and $\Gamma_p=2^{U_p-S_p}/f_p$. The source-window estimate supplies $\ell\ge H_r^{\rm early}$.

The quantity $e_\tau$ depends on the contribution at checkpoint $\tau-1$, so its appearance does not assert that $\tau$ is guarded. This indexing distinction persists in every ledger below. Exact modular refinement can extend the stopped certificate, but the number of successful advances required to reach the old cut has not been bounded. See [source precision](../research_report/sections/source_upper_precision.tex), *precisionnew:stopped*, and [post-stopping precision](../research_report/sections/post_stopping_precision.tex).

### Actual residence is constrained, but switching remains

A constant slack level gives a mechanical valuation word: its successive letters are differences of floors of an irrational rotation. There are at most $k+1$ length-$k$ factors. Equal past words of length $k$ force the difference between odd endpoints to be divisible by $2\cdot3^k$. Inside a strip narrower than that modulus, actual distinctness makes those words injective.

**Theorem E12 (proved; constant and mechanical residence).** Under the restricted actual guarded contract:

- An interval of constant slack $\sigma$ has at most
  $2\lceil12(L+\sigma)/19\rceil+1$ visits.
- An interval whose valuations are mechanical with arbitrary intercept, and whose slack lies in the resulting adjacent levels $\{\sigma,\sigma+1\}$, has at most
  $2\lceil12(L+\sigma+1)/19\rceil+1$ visits.

**Proof outline.** Choose $k$ so $2\cdot3^k$ exceeds the relevant height-strip diameter; $3^{12}>2^{19}$ supplies the explicit choice. Of $v$ visits, $v-k$ have their full preceding word inside the interval. Injectivity and the $k+1$ factor bound give $v-k\le k+1$.

Shared dictionaries also bound several disjoint intervals, but still depend on how many intervals occur. These theorems exclude the full delayed slack-one ramp and a particular complete changing-slack mechanical tail previously available in the real relaxation. They do not exclude arbitrary short episodes or arbitrary two-level sequences. Sources: [constant residence](../research_report/sections/post_stopping_arithmetic.tex), *resnew:residence*, and [changing-slack residence](../research_report/sections/changing_slack_renewal.tex), *switchtail:mechanical*.

### The renewal partition and its exact elementary price

Partition visits $p,\ldots,q$ by the original static-barrier rule. At anchor $a$, let

$$
b=\min\bigl(\{i:a<i\le q,\ S_i>U_a\}\cup\{q+1\}\bigr),
$$

and put $c=b-1$, $\ell=c-a$, $u=U_a-S_c\ge0$. A block contains $\ell+1$ visits. The final block may be truncated. Its carry is $e_b-e_a$; no guard at $b$ is required to price those visits.

**Theorem E13 (proved; original-scale block budget).** With entry slack $\delta_a$,

$$
e_b-e_a\le
\frac{f_a}{3}
\left[
2^{-\delta_a}
+2^{1-u-\ell}(1-(2/3)^\ell)
\right]
\le f_a2^{-u}\phi_\ell,
$$

where

$$
\phi_\ell=2^{-\ell}-\frac2{3^{\ell+1}}.
$$

Consequently

$$
\Delta e\le\sum_{\text{blocks}} f_a2^{-u}\phi_\ell
-\frac1{3\Gamma_p}.
$$

**Proof.** Positivity bounds each internal cumulative increment by $\delta_a-u-\ell+h$. Substitute into the carry sum and sum a geometric series. Equality in the first bound is attained by the formal word whose first internal valuation spends all available excess and whose later internal valuations equal one. Telescope the blocks and subtract the initial visit once.

This is an attained formal bound, not a claim that the prescribed source follows an extremizer. Blocks with at least five visits, or with sufficiently large undershoot, are cheap. In particular, if $B_4$ counts blocks of at most four visits and $40B_4\le m$, then $\Delta e<m/60$ for $m\ge24$. The same suffices with the smaller count of blocks satisfying $\ell\le3$ and $u+\ell\le4$. See [original-scale renewal budgets](../research_report/sections/post_stopping_renewal.tex), *renewalnew:block*, *renewalnew:ledger*, and *renewalnew:short*.

### Terminal charges and bounded entry: different sufficient ledgers

For the old partition define the charged class by

$$
\ell\le3,\qquad u+\ell\le4,\qquad 0\le\sigma:=\delta_c\le5.
$$

Its six weights are

$$
(w_0,\ldots,w_5)
=(100304,79648,58048,44592,20652,12821).
$$

Let $\mathcal W$ be the sum over all charged blocks, and $B_*$ the count of blocks with $\ell\le3,\ u+\ell\le4$, including any terminal level. A local terminal-phase calculation gives

$$
\Delta e\le
\frac{3376(d+1)+\mathcal W}{311040}
-\frac1{3\Gamma_p}.
$$

The weights are the exact excesses over the baseline rate $\lambda=211/19440$. Terminal levels at least six need no excess charge. The phase calculation uses the same irrational rotation as the coefficient; treating its several appearances as independent loses useful information.

For entry cutoff $D$, let $\mathcal W_{\le D}$ and $B_{\le D}$ count only the original charged blocks whose **anchor** slack is at most $D$. Deep-entry blocks spend disjoint downward slack variation. The first large block has already spent part of this variation, giving a further credit. These arguments improve the sufficient source target but do not prove its source-dependent premise.

**Theorem E14 (proved conditional criteria; old-cut ledger family).** Under the complete actual retained strict-loss/critical-central-endpoint contract, each row separately gives a contradiction at the stated threshold.

| Additional source premise | Sufficient threshold | Original theorem |
|---|---:|---|
| $\mathcal W\le3400m$ | $m\ge32633$ | *depthnew:weighted-direct* |
| $29B_*\le m$ | $m\ge356538$ | *depthnew:m29* |
| $\mathcal W_{\le7}\le512m$, or $196B_{\le7}\le m$ | $m\ge2048785$ | *boundedcarry:target* |
| $\mathcal W_{\le7}\le1500m$, or $67B_{\le7}\le m$ | $m\ge147377$ | *firstcredit:target* |
| $\mathcal W_{\le9}\le2100m$, or $48B_{\le9}\le m$ | $m\ge658614$ | *cutoff:nine-target* |

**Inherited proof outline.** Sum local block prices, pay deep-entry blocks from disjoint slack variation, retain the first-block credit, and compare with E9's strict lower bound. Every row is an exact rational comparison. The improved depth-seven condition supersedes its earlier numerical target for that same charged class. Depth nine counts a larger class, so its larger constant is not a pointwise weakening of depth seven. Some rows contradict E9 directly without establishing the stronger $m/60$ upper bound.

All nonbase parameters $j\ge1$ exceed these thresholds by enormous margins. This handles only numerical applicability; it does not establish any weight premise. The base retains its separately known descent. Full proofs are [terminal depth](../research_report/sections/renewal_depth_budget.tex), [bounded entry](../research_report/sections/bounded_entry_arithmetic.tex), [first-block credit](../research_report/sections/first_block_credit.tex), and [general cutoff](../research_report/sections/cutoff_envelope.tex).

A finite local vocabulary also exists: after the first guarded short block, entries have slack at most six, and the free-phase envelope has 297 complete words of lengths one through four. At cutoff nine there are at most 130 internal words and 910 guarded complete words. These finite alphabets do not imply a small long-word dictionary or low complexity of their concatenations. Full-strip CRT capacity still requires windows of length proportional to $L$ to compete with a linear occupation target. The [bounded-entry component](../research_directions/bounded-entry-carry-2026-12-08/README.md) includes a marked formal family showing that the stated real-band, residence and word-injectivity relaxations alone do not close the count.

### Full exposure creates a new ledger

The endpoint continuation exposes every visit $p,\ldots,n-1$, using $Q=n-1$, and reruns the static-barrier partition on that interval. Denote its all-charge weight and count by $\mathcal W_{\rm all}^{\star}$ and $B_{\rm all}^{\star}$.

**Theorem E15 (proved conditional criteria; full exposure).** Under the complete actual survivor and retained endpoint contract,

$$
\frac{7159m-603159}{90000}
<e_n-e_p
\le\frac{211m}{19440}
+\frac{\mathcal W_{\rm all}^{\star}}{311040}.
$$

Either condition excludes that contract:

$$
\mathcal W_{\rm all}^{\star}\le21000m\quad(m\ge5704),
$$

$$
5B_{\rm all}^{\star}\le m\quad(m\ge1598).
$$

For the separately defined cutoff-nine full-exposure ledger, either

$$
\mathcal W_{\le9}^{\star}\le19500m\quad(m\ge42047),
\qquad
6B_{\le9}^{\star}\le m\quad(m\ge747)
$$

also suffices.

**Proof outline.** The local terminal price sums over exactly $m$ visits, with no subtraction of the initial visit in $e_n-e_p$. Dividing the lower endpoint band by $\Gamma_n$ supplies the strict lower bound. Exact rational subtraction gives the thresholds. The cutoff-nine version uses its own first-block envelope and initial-visit accounting.

Extending the old final block can change its charge. Thus the new weight is **not** the old weight plus an appended tail. The old $2100m$, new $19500m$, and new all-charge $21000m$ conditions concern different objects. None is a proved source bound. An incoming-state correction derived from $v_2(y_q+1)$ improves a future minimum, but one correction is bounded and does not supply a linear occupation estimate. Source: [full exposure](../research_report/sections/endpoint_exposure.tex), *fullexposure:budget* and *fullexposure:cutoff*.

For perspective, the older propagated upper estimate has leading coefficient $0.181705m$, and the full central-endpoint upper estimate gives about $0.161516m$. The necessary loss-failure coefficient is about $0.019279m$, and the convenient sufficient target is $m/60\approx0.016667m$. The actual-source upper-bound gap remains substantial.

## 5.9. What exact source arithmetic supplies

### Zero high parameter bits

For the restricted progression,

$$
v_2(z_j-z_k)=52+v_2(j-k).
$$

A complete word extending $P$ with total $S$ therefore specifies exactly one parameter class modulo $2^{S-51}$. At a shallow actual anchor, this precision exceeds $\operatorname{bitlength}(j)$. Its least inverse residue is the ordinary integer $j$, and all its higher bits are zero.

This suggests a concrete contradiction target: prove that sufficiently large charge forces a nonzero inverse bit above the ordinary parameter's bit length. Such a theorem must use the whole incoming word and the relevant endpoint filter. Merely computing the unique inverse residue does not prove it. Requiring a forbidden bit at every earlier first-overweight prefix is stronger than necessary, since some such prefixes later leave the retained endpoint case.

Exact curvature makes the inverse computation more efficient. Put

$$
F(j)=\frac{z_j-z_0}{2^{52}},\quad
H_{J,K}(v)=\frac{F(J+2^Kv)-F(J)}{2^K},\quad
D_{J,K}=H_{J,K}(1).
$$

**Theorem E16 (proved; source curvature).** For ordinary integers $J,K\ge0$ and $v\ge2$,

$$
v_2(H_{J,K}(v)-vD_{J,K})
=K+56+v_2\binom v2.
$$

The remainder is zero at $v=0,1$. Thus the affine approximation is valid uniformly modulo $2^{K+56}$, with optimal precision. All slopes agree modulo $2^{55}$. Inverting $F$ modulo $2^B$ takes at most the least number $t$ with $B\le56(2^t-1)$ lifting stages.

**Proof outline.** Expand both nested powers by finite binomial identities. The quadratic terms have explicitly different valuations, so the least one cannot cancel. In a lift, use at most $K+56$ new bits, invert the odd slope, and obtain the recurrence $K\mapsto2K+56$.

The stage count is logarithmic in the desired output precision, not a small bit-complexity bound in $r$: a shallow inverse address already has order $3^r$ bits. Zero refinement is still exactly the original terminal-odd congruence. Sources: [source bits](../research_directions/source-bit-forcing-2026-12-08/README.md) and [curvature proof](../research_report/sections/source_curvature.tex), *sourcecurvature:exact*, *sourcecurvature:slope*, and *sourcecurvature:algorithm*.

### Adjacent cofactors and multiplicative coverage

The additive recurrence does not imply that $C_i$ belongs to a group generated by $2,3,13$. It does, however, provide a sharp conditional counting interface.

**Theorem E17 (proved conditional criterion; adjacent-cofactor coverage).** Suppose the actual trajectory is guarded through $q$. Let $G$ be a multiplicative subgroup of the positive rationals of rank at most $\rho$, and let $\mathcal M$ be the union of $K\ge1$ cosets of $G$. Define the selected edges by

$$
\mathcal I_3=\{i:p<i\le q,\ \delta_i\le3\}.
$$

An edge is covered when both $C_i$ and $C_{i+1}$ belong to $\mathcal M$. Let $U_3$ count uncovered edges in $\mathcal I_3$, and put

$$
M=K^2\,2^{16\rho+24}.
$$

Then

$$
\Delta e\le\frac{\beta d}{48}+\frac1{80}
+\frac5{16}(U_3+M),\qquad \beta=\frac{36341}{50000}.
$$

Hence

$$
U_3+M\le\frac{50977}{3000000}m-\frac1{25}
$$

implies $\Delta e\le m/60$. If at least a fraction $\vartheta$, with $0<\vartheta\le1$, of all edges in $\mathcal I_3$ have both adjacent cofactors covered, then $|\mathcal I_3|\le M/\vartheta$ and $M/\vartheta$ can replace $U_3+M$ in this criterion. In particular, this suffices asymptotically if

$$
K^2\,2^{16\rho}/\vartheta=o(m).
$$

**Proof outline.** Each covered edge gives

$$
\frac{3C_i}{C_{i+1}}+\frac{2^{S_i+7}}{C_{i+1}}=1.
$$

Different edges give different solutions because the second summand has distinct valuation $S_i+7$. The group rank is at most $2\rho+2$, including the variable power of two and fixed coefficient pair. [Beukers–Schlickewei](https://doi.org/10.4064/aa-78-2-189-199) bounds the number of solutions by the displayed $M$. Outside shallow slack, the carry has an extra factor at most $1/16$; summing gives the inequality.

No prescribed-source coverage premise is proved. The theorem is [source upper arithmetic](../research_report/sections/source_upper_arithmetic.tex), *cofnew:edge-count*, *cofnew:upper*, and *cofnew:sixty*.

### Why simple cofactor normalization does not settle the matter

Set

$$
M_i=C_i-2^{S_i+7},\qquad X_i=e_i-\Gamma_i^{-1}.
$$

For a complete block $G$ of length $k$, total $V$ and numerator $B_G$, define $T_G=3^k+B_G-2^V$. Then

$$
M_b=3^kM_a+2^{S_a+7}T_G,\qquad
X_b-X_a=\frac{T_G}{3^k\Gamma_a}.
$$

A one-step valuation one gives positive $X$ drift, two gives zero, and at least three gives negative drift. The natural logarithmic potential therefore has no universal favorable sign. In the heavy-carry range, a nonneutral short block's normalized ratio retains a reduced denominator exponential in the elapsed valuation sum. An all-two run entering at slack at most nine and staying guarded through its end has at most 24 valuations; immediately after a completed charged block the bound is 16. These individual bounds do not bound the number of neutral runs.

The project supplies actual substitute-source controls with arbitrarily large initial carry and positive charge but zero or opposite potential drift. Their initial cofactor differs from $13$. They refute source-blind local inequalities, not a theorem using the prescribed initial state and future endpoint. See [normalized cofactor potential](../research_report/sections/cofactor_potential.tex).

An additional fixed odd divisor satisfies $z_j\equiv z_0\pmod{\mathfrak D}$, where

$$
\mathfrak D=\frac{z_1-z_0}{2^{52}},\qquad v_3(\mathfrak D)=165.
$$

It transports through a full word, but its residue depends on that word. For $j\ge2$, every full strip of width at least $2^{L_j}$ contains more than $L_j^2$ representatives in each such residue class. Consequently this fixed-modulus full-strip capacity cannot provide the desired linear occupation bound. Narrow endpoint intervals and growing or combined moduli remain open possibilities; common factors must be combined by least common multiples. See [fixed odd divisor](../research_directions/precision-constrained-lattice-2026-12-08/strategy/FIXED_ODD_SOURCE_DIVISOR.md).

## 5.10. The lattice theorem and the tiny-height gap

Combining endpoints must preserve the source term. Exact transport has the form $M_{b_i}=3^{b_i-a}M_a+Q T_i$, where $Q=2^{S_a+7}$. An integer combination therefore has $D=A M_a+Q\sum_i\lambda_iT_i$, with $A=\sum_i\lambda_i3^{b_i-a}$. Setting $A=0$ identically removes the incoming source power along with its cofactor. A useful source-preserving combination keeps $A\ne0$ and proves its height bound after all common factors are removed. Large individual cofactors do not rule out useful cancellation, but elimination by itself does not supply a height saving.

At anchor $a$, write $E_a=3^{L+a+2}$ and use shifted cofactor rows

$$
v_i=(3^i,M_{a+i}),\qquad P_i=S_{a+i}+8.
$$

At target precision $B$, multiply row $i$ by $2^{\max(0,B-P_i)}$. This preserves at least $B$ binary digits coefficient by coefficient.

**Theorem E18 (proved; exact precision-constrained lattice).** Assume the rows with local indices $0,\ldots,K$ come from actual odd checkpoints $y_a,\ldots,y_{a+K}$. Let $K\ge1$ and $0\le\ell<K$ be integers. Suppose the valuation of the transition from $y_{a+\ell}$ to $y_{a+\ell+1}$ equals one, and the integer precision $B$ satisfies $P_\ell\le B\le P_K$. Then the weighted rows generate exactly

$$
\mathcal L_B=\{(u,v)\in\mathbb Z^2:v+E_au\equiv0\pmod{2^B}\}.
$$

The four rows with local indices $0,\ell,\ell+1,K$ suffice; repeated indices are removed.

**Proof.** The valuation-one recurrence gives

$$
v_{\ell+1}-3v_\ell=(0,2^{P_\ell}).
$$

After weighting, it supplies $(0,2^B)$. The first coordinates of the initial and final weighted rows are coprime: a power of two and $3^K$. Bézout therefore supplies $(1,d)$, whose congruence permits shifting it to $(1,-E_a)$ using the vertical generator. These two vectors generate the whole displayed lattice.

This is an exact generation statement, not a coefficient-size bound. Adding rows at the same anchor and precision cannot shrink the lattice. Odd common-factor reduction preserves its congruence; removing powers of two can lose precision.

**Theorem E19 (proved arithmetic bound; the sufficient contradiction threshold).** Assume the full actual retained endpoint contract, choose $p\le a\le n$ and $1\le B\le P_n=U_n+8<4L$, and let $u,v$ be odd. Put $g=\gcd(|u|,|v|)$ and $H=\max(2,\operatorname{bitlength}(|u|/g),\operatorname{bitlength}(|v|/g))$. If

$$
v+3^{L+a+2}u\equiv0\pmod{2^B}.
$$

then

$$
B<1672036692832000\,H(r+2).
$$

The earlier cut version uses $p\le a\le q$ and $1\le B\le S_q+8$ under its own guarded contract.

**Inherited proof outline.** For a nonzero linear form, use the audited specialization of Yu's logarithmic bound with every height and exponent charged. An exact-zero pair reduces to $(1,-3^{L+a+2})$ and has $H>L$; the cap $B<4L$ handles it separately. Exact-zero combinations occur and cannot simply be omitted. See [cofactor certificate](../research_report/sections/cofactor_certificate.tex), [precision lattice](../research_report/sections/precision_lattice.tex), and [endpoint precision](../research_report/sections/endpoint_height.tex).

A contradiction from excessive charge would therefore follow if it forced coprime odd $u,v$ at some eligible anchor with

$$
|u|,|v|<2^{h_B},\qquad
h_B=\left\lfloor
\frac{B}{1672036692832000(r+2)}
\right\rfloor\ge2.
$$

This **charge-to-small-pair implication is unproved**. Ordinary residue pigeonhole gives height of order $B/2$, vastly above the required scale. Many anchors are dependent powers of the same source, not independent random trials.

The full-exposure ledger guarantees shallow terminal anchors when its weight is excessive. Every charged terminal has $\delta_a\le5$. If $a\le n-15$, its next fifteen valuations total at most $24+5=29$, so one must equal one. Thus $\mathcal W_{\rm all}^{\star}>21000m$ supplies at least $\max(0,\lfloor21000m/100304\rfloor+1-14)$ eligible terminals; the late-anchor count is at least $\lfloor21000m/100304\rfloor+3-\lceil L/3\rceil>0$ for $L\ge163$. The older cutoff-nine version uses a 25-step window with total at most 49. At a late anchor $a\ge\lceil L/3\rceil$, $E_a>2^{2L}$ while a generic pigeonhole residual has magnitude below $2^{2L}$, removing the exact-zero ambiguity for that vector. None of these facts shrinks its height to the required scale. The direct terminal row has reduced height greater than $L/2$ and precision-to-height ratio below eight; accurate endpoint recentering either remains large or produces the exact-zero pair.

Generic lattice optimization is therefore paused for a mathematical reason. Reopening requires either a source-dependent tiny-pair theorem, a direct occupation/weight bound, or another sufficient estimate using information discarded by the generic congruence lattice. The exact remaining targets are in [precision next step](../research_directions/precision-constrained-lattice-2026-12-08/NEXT_SOURCE_STEP.md) and [endpoint next step](../research_directions/endpoint-height-selection-2026-12-08/NEXT_SOURCE_STEP.md).

## 5.11. Chronological approximants connect the same orbit to arithmetic

For any actual odd trajectory $y_0=z,y_1,\ldots$, use the local one-based transition convention

$$
a_i=v_2(3y_{i-1}+1)\quad(i\ge1),\qquad
S_0=0,\qquad S_i=\sum_{j=1}^{i}a_j.
$$

Thus the transition from $y_i$ to $y_{i+1}$ uses $a_{i+1}$. Define

$$
t_n=\frac{2^{S_n}}{3^n},\qquad Q_n=\frac{B_n}{3^n}
=\frac13\sum_{i=0}^{n-1}t_i.
$$

Then

$$
t_ny_n=z+Q_n,\qquad
I_n(\xi)=t_n\xi-Q_n,\qquad
R_n(c)=Q_n+ct_n.
$$

The inverse completion at $\xi$ is $I_n(\xi)=-R_n(-\xi)$. In the endpoint normalization,

$$
\frac{Q_n}{\Gamma_0}
=\frac13\sum_{i=0}^{n-1}\Gamma_i^{-1}.
$$

Thus chronological approximation and slack occupation use the same ordered sum. Changing notation does not produce an additional inequality.

For a nonrepeating positive odd orbit, the repository's orbit-sparsity theorem gives a finite correction product. Consequently $Q_n$ converges in the reals to some $\alpha>0$, but converges dyadically to $-z$, with exact error $|Q_n+z|_2=2^{-S_n}$. Also $t_n\to0$. Different limits in different completions are consistent; their coexistence is not a contradiction.

The real-convergence result uses distinct orbit values, not a density statement about randomly chosen starts. Positive cycles require separate treatment: repeated traversals repeat states and make the chronological real sum diverge. See [forward two completions](../research_report/sections/forward_two_completions.tex), *forward:real-limit* and *forward:converse*, and the [orbit-code component](../research_directions/orbit-code-separation/README.md).

### Raw approximants cannot give the hoped-for small product

Let

$$
T_n=\frac{\alpha-Q_n}{t_n}>1.
$$

The natural real, dyadic and ternary form pairs on $(B_n,3^n)$ have product exactly $T_n$. More generally, every fixed independent pair of linear forms at each of $\infty,2,3$ has product bounded below by a positive constant eventually. At each place at most one independent form can vanish on the limiting direction; multiplying the three unavoidable scales gives a constant times $T_n$.

This elementary barrier does not assume algebraicity of $\alpha$. It blocks the fixed two-coordinate construction on the raw sums, not moving forms, additional coordinates, new divisibility, or different approximants. An actual Subspace-Theorem application would also need algebraic coefficients.

### Periodic completion keeps cancellation visible

For a fixed nonempty valuation block $V=(b_1,\ldots,b_\ell)$, put

$$
s=\sum_{j=1}^{\ell}b_j,\qquad
C_V=\sum_{j=1}^{\ell}3^{\ell-j}2^{b_1+\cdots+b_{j-1}},\qquad
c=\frac{C_V}{3^\ell-2^s}=\frac ud,
$$

where $u/d$ is reduced and $d>0$. Both $u$ and $d$ are odd and coprime to $3$. The periodic seed is $-c$. The completed approximant is

$$
R_n(c)=\frac{dB_n+u2^{S_n}}{d3^n},
$$

$$
\alpha-R_n(c)=t_n(T_n-c),\qquad
R_n(c)+z=t_n(y_n+c).
$$

For all sufficiently large $n$, the shifted state is nonzero. If $e_n=v_2(dy_n+u)$ and $v_n=v_3(dy_n+u)<n$, its reduced denominator is $d3^{n-v_n}$ and its dyadic precision is $S_n+e_n$. Use the natural form pairs on the primitive reduced vector at $\{\infty,2,3\}$ and coordinate pairs at the primes dividing the fixed denominator $d$. Their product is

$$
\mathcal P_n(c)
=d\,3^{-v_n}2^{-e_n}|T_n-c|.
$$

At only the three places $\{\infty,2,3\}$, the product is instead $d^2 3^{-v_n}2^{-e_n}|T_n-c|$. The extra fixed primes contribute the factor $1/d$. If the periodic block moves, its denominator cannot be discarded by silently enlarging the place set: at the fixed three places the full squared-denominator cost remains. The case $v_n\ge n$ has an additional ternary factor and requires separate treatment. These are the exact place-set conventions of [chronological approximants](../research_report/sections/chronological_approximants.tex), label *chrono:product*.

These formulas expose both the potential gain and its cost. Repeating the block with periodic center $-c$ leaves $R_n(c)$ unchanged while consuming the finite source precision $e_n$. Many agreement positions can represent one unchanged approximant.

For changing centers, the reduced determinant is explicit. If adjacent centers are $u_i/d_i$ and $u_{i+1}/d_{i+1}$, set

$$
\Delta_i=d_id_{i+1}-3u_id_{i+1}
+2^{a_{i+1}}u_{i+1}d_i.
$$

For reduced approximants $P_i/D_i$, with
$\tau_i=\min(i,v_3(d_iy_i+u_i))$,

$$
P_{i+1}D_i-P_iD_{i+1}
=2^{S_i}3^{i-\tau_i-\tau_{i+1}}\Delta_i.
$$

If $\Delta_i\ne0$, then

$$
2^{S_i+v_2(\Delta_i)}
\le2H(R_i)H(R_{i+1}).
$$

This is a cancellation budget, not a best-approximation theorem or a guarantee that outgoing cofactors grow. Explicit positive sources can keep two completed rationals and their determinant fixed while resetting precision and cofactor size; their growing ordinary source height pays the cost.

A useful control family is $2^{3k+1}-5$, whose actual valuations begin with $k$ copies of $(1,2)$. Its phase centers $5,7$ keep one completed rational fixed and consume exactly $3k$ source bits. Such arbitrarily long finite shadows must remain compatible with any proposed uniform argument.

Sources: [chronological approximants](../research_report/sections/chronological_approximants.tex), *chrono:all-fixed-forms*, *chrono:center-height* and *chrono:product*; [trajectory bridges](../research_report/sections/trajectory_bridges.tex); [approximation changes](../research_directions/approximation-height-diagnostics/APPROXIMATION_CHANGES.md).

### Finite phase dictionaries yield escape, not descent

Fix a finite dictionary $\mathcal C$ of positive rational centers at least one, with odd numerators and denominators, and a finite prime set $\mathcal S$ containing two. A state is covered if some shifted numerator $dy+u$ is $\mathcal S$-smooth. A transition with chosen centers has phase defect

$$
\delta(c,a,c')=1-3c+2^ac'.
$$

**Theorem E20 (proved using a published unit-equation theorem; finite-dictionary restriction).** If $m=|\mathcal C|$ and $s=|\mathcal S|$, there are at most

$$
m^2\exp\!\bigl(18^9(2s+2)\bigr)
$$

distinct covered-to-covered labeled transitions with nonzero phase defect. A consecutive zero-defect path beginning with precision $e=v_2(dy+u)$ has total valuation at most $e-1$. Hence every nonrepeating positive orbit has infinitely many states uncovered by every center in the dictionary.

**Proof outline.** The exact shifted transition is a three-term equation in a multiplicative group of rank $2s+1$. Its only possible pairwise degeneracy is precisely zero phase defect. Apply [Evertse–Schlickewei–Schmidt](https://annals.math.princeton.edu/2002/155-3/p04) to the nondegenerate solutions. At a zero defect, the shifted-state precision decreases by $a$ and must remain at least one.

There is an additional source-height bound. If a finite labeled path has $q$ nonzero defects and

$$
H=\log_2(U(y_0+1)),\qquad
U=\max_{u/d\in\mathcal C}u,
$$

then

$$
n+1\le H\frac{\kappa^{q+1}-1}{\kappa-1}.
$$

Each zero-defect run consumes precision bounded by ordinary source height at its entry; iterating the possible entry times gives this formula. These theorems control a prescribed arithmetic model. Escape from that model is not descent, and a count of distinct exceptional transitions is not an effective bound on their last occurrence. Full sources: [finite-phase units](../research_report/sections/finite_phase_units.tex), *phaseunits:finite*, *phaseunits:zero-budget*, and *phaseunits:height-budget*, and [finite-center escape](../research_directions/phase-dictionary-units/FINITE_CENTER_ESCAPE.md).

## 5.12. Structured words, rational height, and the finite-coordinate route

### Explicit irrationality can exclude a whole proposed word

Define the Thue–Morse control sequence by $t_0=0$, $t_{2j}=t_j$, and $t_{2j+1}=1-t_j$. Coding it by $0\mapsto110$, $1\mapsto1110$ produces a word whose every nonempty prefix expands and whose limiting odd density is $5/7$. It avoids fourth powers, so strong local repetition restrictions do not force favorable odd balance.

Its unique dyadic seed is

$$
\xi=-\frac{269}{115}
-\frac2{27}P(128/243),\qquad
P(z)=\prod_{j\ge0}(1-z^{2^j}).
$$

The project constructs rational Padé approximants whose dyadic error is too small relative to their ordinary height for this seed to be rational. More generally, for nonempty binary words $U,V$, their Thue–Morse coding has a rational seed exactly when $UV=VU$, equivalently when the words are powers of one common word and the coding is periodic.

**Theorem E21 (proved, with exact finite polynomial certificates; finite disagreement).** The actual canonical tail at $H_r$ disagrees with the displayed expanding Thue–Morse code among its first $4L_r$ bits, for every $r\ge1$. If an arbitrary prefix of length $d$ is substituted into that comparison word, disagreement occurs within $4(L_r+d)$ bits.

**Proof outline.** A finite catalogue of Padé approximants of degrees $40$ through $80$ has exact noncancelling dyadic errors and explicit coefficient-height bounds. Lift them through the product functional equation. If the integer checkpoint agreed too long, clearing denominators would produce a nonzero integer divisible by a power of two larger than its absolute value. Equality with the approximant is handled by its exact error. A finite interval-covering argument chooses an approximant for every sufficiently large $L$; recorded exact controls cover the remaining indices.

These are exclusions of specified codes, not a crossing theorem for every actual tail. A mismatch can preserve a very high odd density. The source proofs and exact catalogue are [rational tails](../research_report/sections/rational_tails.tex), *tails:classification*, *tails:four-length*, and *tails:replacements*, [Padé results](../collatz_ordinal/rational_tail_progress/pade/RESULTS.md), and [structured-word obstruction](../research_report/sections/structured_word_obstruction.tex).

### Finite complexity can imply actual descent

The report reconstructs the following theorem attributed to the rStation manuscript *Finite Descent and Superlinear Factor Complexity in Rational Collatz Dynamics*, paper 173, version 1. Its role must be described accurately: it is a qualitative theorem supported by an ordinary proof reconstruction using stated classical inputs, not a newly formalized theorem or a numerical algorithm with known constants.

**Theorem E22 (inherited reconstructed theorem; finite local complexity).** Fix $A>0$, $0<\eta\le1$, and $b\ge0$. There exist integers $K\ge2$ and $X_0\ge4$, depending only on these parameters, such that the following holds. Let $x$ be a signed rational with reduced odd denominator $d$, with $|x|\ge X_0$ and $d\le|x|^b$. Set $n=\lfloor\log_2|x|\rfloor$. If the first $Kn$ actual shortcut parity bits contain at most $An$ distinct length-$n$ factors, then

$$
|T^t(x)|<|x|^\eta
$$

for some $0<t\le Kn$.

**Inherited proof outline.** Low factor complexity yields finitely many phase types and a fixed list of affine coordinates. Unit equations and a first Subspace-Theorem application prevent unexplained vanishing or exponential cancellation among their slope expressions. An adapted basis preserves a greatest supported monomial. A second Subspace-Theorem application uses actual terminal dyadic divisibility to force a rational relation contradicting the basis independence.

The constants $K,X_0$ are qualitative. The theorem's local-complexity premise has not been proved for the actual residual tails. Moreover, descent below $H_r^\eta$ gives original-target descent only after comparing that threshold with $N_r$; choosing any fixed $\eta<\log_3 2$ eventually makes the comparison favorable.

Sources: [paper 173/v1](https://rstation.ai/problems/collatz/papers/173/v1), [finite-descent reconstruction](../research_report/sections/paper173_descent.tex), *p173:finite*, and [full proof appendix](../research_report/sections/paper173_proof.tex). The rational $S$-integer formulations used by the audit are explained in [Bilu's Subspace-Theorem exposition](https://arxiv.org/abs/0907.2098v1).

### The exact finite-coordinate interface

The arithmetic mechanism can be stated without assuming low factor complexity directly.

**Theorem E23 (proved abstract conditional obstruction; fixed coordinates).** Let $k\to\infty$ along an infinite sequence. Suppose a fixed finite list

$$
Y_0(k),\ldots,Y_d(k)\in\mathbb Z[1/6]
$$

has height at most $2^{C_0k}$ for one fixed $C_0$. For each fixed $j$, let $M_j(k)$ be a positive rational $\{2,3\}$-unit of logarithmic height $O_j(k)$, with limiting normalized valuations. Suppose

$$
w_N=\lim_k v_2(M_N)/k\longrightarrow\infty
\quad\text{as }N\to\infty.
$$

Let $R_j,Q_j$ be fixed indices in the coordinate list. Assume a finite real number $\beta\in\mathbb R$ and $\delta>0$ satisfy

$$
\lim_k k^{-1}\log_2|Y_0|=\beta,
$$

$$
\limsup_k k^{-1}\log_2|M_jY_{R_j}|,
\quad
\limsup_k k^{-1}\log_2|M_{j+1}Y_{Q_j}|
\le\beta-\delta
$$

for each fixed $j$, interpreting the rate of zero as $-\infty$. Finally suppose, for every fixed cutoff $N$ and eventually in $k$,

$$
Y_0-\sum_{j<N}M_jY_{R_j}
+\sum_{j<N}M_{j+1}Y_{Q_j}=E_N,
\qquad v_2(E_N)\ge v_2(M_N).
$$

These data cannot coexist under the classical unit-equation and rational Subspace Theorems. The symbol $N$ in this abstract statement denotes a group cutoff, not the Mersenne starting integer.

**Inherited proof outline.** Stabilize the finite coordinates and their basis first. Their height and denominator-clearing cost is $C_1k$ with $C_1$ fixed before selecting $N$. Choose $N$ with normalized remainder precision large enough to exceed that cost. Then fix the Laurent box and all forms before letting $k$ tend to infinity. The surviving greatest monomial prevents the resulting rational relation.

For actual blocks, a possible realization is

$$
I_{W_j}(\xi)=R_{\lambda_j}
+\frac{M_{j+1}}{M_j}(\xi-Q_{\lambda_j}),
\qquad M_j=2^{t_j}3^{-e(t_j)},
$$

with $t_j=O_j(k)$ and $t_{j+1}-t_j\ge ak$ for one $a>0$. Actual endpoint integrality supplies the remainder divisibility after a common denominator is cleared. The finite dictionary, its height cost, and the strict weighted real-size gap are separate obligations.

Two automatic groupings fail for different reasons. One-step groups have a fixed dictionary but zero normalized precision at each fixed cutoff. Arbitrary length-$k$ groups have sufficient precision but potentially $2^k$ distinct inverse offsets. Uniform $O(k)$ logarithmic height of those moving offsets does not replace a fixed list. Enlarging the list after choosing the cutoff reverses the theorem's choice order.

The report supplies an artificial integer recurrence starting at the exact $H_r$: with $B=2^{L_r}$ and $C=3^{L_r}$, set $x_{j+1}=C\lceil x_j/B\rceil$. Its offsets are chosen from the residues $(-x_j)\bmod B$. It satisfies relaxed height, growth and divisibility properties but fails actual Collatz parity guards. This demonstrates why the interface must retain both actual blocks and the fixed coordinate list. Source: [finite-coordinate interface](../research_report/sections/paper173_interface.tex), *p173int:interface* and *p173int:countermodel*, with full handoff in [NEXT_INTERFACE.md](../research_directions/structured-parity-approximation/paper173/subspace/NEXT_INTERFACE.md).

### A sharp sparse-compression target

A related unproved lemma would say that, under actual non-descent below $N_r$ for $4L_r$ tail steps, some prefix of length between $L_r$ and $2L_r$ has a fixed-term inverse offset. Here the sign convention is $I_W(\xi)=M_W\xi+g(W)$, so the proposed statement is

$$
g(W)=\sum_{\nu=1}^{d}a_\nu U_\nu,
\qquad d\le D,\quad a_\nu\in\mathcal A,
$$

where $D$, the finite rational coefficient set $\mathcal A$, and a height constant are independent of $r$; every $U_\nu=2^{u_\nu}3^{v_\nu}>0$ has $|u_\nu|+|v_\nu|=O(L_r)$ and $U_\nu<2^{3L_r/4}$.

With $M_t=2^t3^{-e(t)}$, the exact formula $g(W)=\sum_{[a,b)}(M_b-M_a)$ over maximal odd runs already gives the required size and height bounds with coefficients $\pm1$, but its term count grows with the number of runs. The missing conclusion is fixed-term compression, not boundedly many odd runs. If proved, the inherited sparse-offset exclusion would give eventual descent in that specified window. Effective exceptional indices and their finite certificates would remain separate. See [compression target](../research_report/sections/paper173_compression_target.tex) and [structured approximation program](../research_directions/structured-parity-approximation/README.md).

## 5.13. A smaller exponent can work before descent

A second orbit can give a reduction while the first orbit remains high. In Sections 5.13–5.16 the subscript is the **exponent itself**, so $N_L=2^L-1$. The earlier notation indexed the family by $r$. After $L$ odd steps its state is $3^L-1$. With a smaller exponent $L-g$, take only $L-g$ initial steps on that arm. This difference in clocks is essential.

**Theorem E24 (explicit aligned families).** Put $r=4+2^{54}j$, $L=2\cdot3^r+1$, $j\ge0$. On exactly 91,890 of the 262,144 classes of $j\bmod 2^{18}$ the specified two-gap identity test succeeds. For some $g\in\{9,7\}$ and $0\le t\le18$,

$$
T^{L+59+t}N_L=T^{L-g+59+t}N_{L-g}.
$$

The original path has stayed strictly above $N_L$ at every positive time through this meeting. A separate gap-one identity after 173 tail steps covers the disjoint class $j\equiv1\bmod2^{114}$.

**Worked example.** Let $Z=T^{59}(3^L-1)$. Tracking the signed numerator, starting at $-1$ and replacing $C$ by $3C+2^i$ on odd step $i$ counted from zero, gives

$$
Z=\frac{3^{L+19}+1017098322077811559}{2^{59}}.
$$

The two other states after 59 steps are $Z+2$ for gap nine and $3Z-5$ for gap seven. Successive squaring gives $v_2(3^e-1)=2+v_2(e)$ for positive even $e$. Applying this twice shows that $v_2(Z_j-Z_{j'})=v_2(j-j')$. Thus $Z$ permutes the classes at each binary precision. In fact $Z_j\equiv167758+99889j\bmod 2^{18}$. For $j\equiv10\bmod16$ we have $Z=16m+8$, and

$$
\begin{aligned}
16m+8&\to8m+4\to4m+2\to2m+1\to3m+2,\\
16m+10&\to8m+5\to12m+8\to6m+4\to3m+2.
\end{aligned}
$$

The [finite certificate](../research_directions/survivor-constraints-2026-12-12/GAPS.md) repeats the affine identity test on every lift through depth 18 and separately checks the 173-step identity. Even 77 halvings after the larger ascent leave the orbit above its source, since $L\ge163$. The no-descent conclusion here concerns the shorter test.

**Corollary E25 (a separate version inside the sufficient set).** For each $L\ge163$ let $x=2^L a-1$ with $a>0$, $3^La\equiv3^{163}\bmod2^{59}$ and $2^La\equiv21\bmod27$. The same fraction $45945/131072$ of the $2^{18}$ further binary lifts gives a smaller-$S$ meeting by $L+77$.

**Transfer.** In the definition of $Z$, replace $3^L$ by $3^La$. As $a$ varies by $27\cdot2^{59}$, the step of $Z$ is odd. This restores the same count. The comparison $y_g=2^{L-g}a-1$ must be lifted into $S$. At gap nine use $4y_9$. At gap seven, $y_7\equiv23\bmod27$ and the five inverse words in [report §57](../research_report/sections/december_align.tex) cover its nine lifts modulo 243. Their slopes are below 128 with nonpositive offsets. The lifted member is therefore smaller than $128y_7=x-127$. This extra argument is necessary because $N_L$ itself lies outside $S$.

## 5.14. Transferring a binary estimate to the thin sequence

**Theorem E26 (a fixed gap in relative density one).** Fix $g\ge1$. For any $M\ge2$ consecutive admissible parameters in any of the following rows with $L>g$, all but $O_g(M/\sqrt{\log M})$ admit

$$
T^{L+t}N_L=T^{L-g+t}N_{L-g},\qquad 0\le t\le\lfloor\log_2 M\rfloor .
$$

| Parameter varied | Exponent | Coordinate used | Lost bits $m$ |
|---|---|---|---:|
| $L$ | $L$ | $L=2s+i$ | 3 |
| $r\ge0$ | $2\cdot3^r+1$ | $r=2s+i$ | 6 |
| $j\ge0$ | $2\cdot3^{4+2^{54}j}+1$ | $s=j$ | 59 |

**Proof.** Fix parity $i$ in the first two rows. The smaller state after its ascent is $X=3^{L-g}-1$, and the larger state is $3^gX+3^g-1$. Theorem D10 counts failed binary classes of $X$. Transferring that bound requires knowing how often each class occurs in the parameter interval. Successive squaring as above gives

$$
v_2(X_s-X_{s'})=m+v_2(s-s')
$$

with the values in the table. For $n=\lfloor\log_2 M\rfloor>m$ each class modulo $2^n$ fixes $s\bmod 2^{n-m}$, allowing at most $2^{m+1}+1$ occurrences on each row and parity. Multiply by the number of failed classes. Bounded $n\le m$ is absorbed in the constant. $\square$

In particular **gap one alone suffices in density one**, even within each of the 170,254 classes missed by the short two-gap test. Each such progression has a fixed positive proportion of all parameters. Any fixed finite list of gaps works simultaneously in density one by a union bound. For the first $M$ parameters, except for $O(\log M)$ initial terms, $(3/2)^L>2^{\lfloor\log_2 M\rfloor}$. Thus these mergers can occur before descent. The gap-one failure order at this deadline is sharp on the $r$ and $j$ rows, even allowing both tail clocks through the deadline. [Report §63](../research_report/sections/december_allgaps.tex) gives the matching lower bound.

## 5.15. What one prescribed exceptional input must satisfy

Consider now the actual states $v_t=T^t(3^L-1)$ with no averaging. Let $j_t$ count odd inputs in the tail through $t$ steps. Put

$$
D_t=\kappa j_t-t,\qquad W_t=D_t-\min_{0\le s\le t}D_s .
$$

Here $W_t$ is the largest base-two logarithm of the multiplier over suffixes ending at $t$. If $D_t$ is a new minimum then $W_t=0$. This makes the next statement particularly restrictive.

**Theorem E27 (repeated factors and rational centers).** For fixed $C,\epsilon>0$ and all sufficiently large $L$, simultaneously for $0\le i<j\le CL$ with $v_i\ne v_j$,

$$
v_2(v_j-v_i)\le \max(W_i,W_j)+\epsilon L.
$$

For $1\le t\le CL$, odd $b>0$, $H=\max(|a|,b)\le2^{CL}$ and $bv_t\ne a$,

$$
v_2(bv_t-a)\le W_t+2\log_2 H+\epsilon L .
$$

By parity coding the first left side is the common prefix length of the two future words, even if they overlap. In an interval starting at zero and staying above or at $N_L$, a repeated state is impossible on this linear horizon for large $L$. If also $W_t\le\gamma L$, all factors of length $\lfloor(\gamma+\epsilon)L\rfloor+1$ starting there are distinct. Taking $a=0,-1$, $b=1$ gives runs of length $o(L)$ following positive-time minima. For periods of length $o(L)$ use their rational fixed point, excluding exact equality.

**Proof idea.** Expand $v_t=3^{L+j_t}/2^t+E_t$ with $|E_t|\le(t+1)2^{W_t}$. A long common prefix makes $Z=2^{i+j}(v_j-v_i)$ highly divisible by two, yet close in the real absolute value to $X-Y$, where $X=2^i3^{L+j_j}$ and $Y=2^j3^{L+j_i}$. With coordinate forms at 2 and 3, and $X,Y,X-Y-Z$ at infinity, a violation gives an exponentially small product. The Subspace Theorem forces a fixed relation on a subsequence. Valuations then fix $j-i$, hence after subdivision $X/Y$. A second two-dimensional argument rules out that remaining fixed ratio. [The full argument](../research_directions/affine-coalescence-2026-12-12/POINTWISE.md) treats the rational-center bound and short cycles as well. No bound on $W_t$ itself follows. A lower bound on factor complexity does not establish the upper bound required by the earlier descent criterion.

**Theorem E28 (unequal tail clocks require a low state).** For fixed $C,\eta>0$, all sufficiently large $L$ and any $1\le g<L$, suppose $T^i(3^L-1)=T^j(3^{L-g}-1)$ with $0\le i,j\le CL$. If both paths stay at least $2^{\eta L}$ after their ascents through the meeting, then $i=j$, the shorter ascent's tail has exactly $g$ more odd inputs, and the meeting is an identity on the full binary class modulo $2^i$.

**Reason.** The products correcting the two leading terms differ from one by $O_C((L+1)2^{-\eta L})$. Two products of powers of two and three of at most exponential height cannot have ratio this close to one infinitely often without equality, by the fixed two-dimensional Subspace Theorem argument in §62. Unique factorization matches both exponents. Slopes agree, and agreement at one input matches the intercepts. For fixed $g$ and $0<\eta<\kappa/2$, the height hypothesis is automatic through $\lfloor(\kappa-2\eta)L\rfloor$ tail steps. The **total** clocks still differ by $g$.

## 5.16. Why trying every smaller exponent has no constant deadline

**Theorem E29 (simultaneous delay).** On the $j$ row of E26, for each $n\ge0$ a computable class of $j\bmod2^n$ excludes **every** $1\le g<L$ from

$$
T^{L+i}N_L=T^{L-g+u}N_{L-g},\quad 0\le i\le59+n,\quad 0\le u\le\lfloor L/2\rfloor .
$$

For fixed $0<\epsilon<1/\log_2(3/2)$ and all sufficiently large $L$ in these classes, the exclusion starts at time zero on both arms, with deadlines $L+59+n$ and $L-g+\lfloor(1/\log_2(3/2)-\epsilon)L\rfloor$. This latter threshold is ineffective and independent of $g,n$.

**Construction.** Choose the unique lift $Z_j\equiv-1\bmod2^n$. At depth 18 it is $j\equiv225921\bmod262144$. The next $n$ source inputs are odd. For an aligned identity, the comparison must have an excess $d=l-g-19\ge0$ after 59 steps, where $l$ is its odd count. Thus $g\le40$. The [finite calculation](../research_directions/affine-coalescence-2026-12-12/ALL_GAPS.md) leaves only gaps 1 through 10, with companion state $3^d(Z+1)-m$. Each has $m\le0$ or $m>2^d$. At the signed center $Z=-1$, agreement requires $T^t(-m)=-1$ with exactly $d$ even steps. In the first case the path is nonnegative. In the second, $d$ halvings cannot reduce the magnitude to one.

For the elementary window, clearing powers of two makes the difference of leading powers divisible by a higher power of three than the signed offsets can reach. Both differences must vanish, forcing aligned clocks. The longer window uses the high-state argument of E28 with the exact formulas during the ascents. [Report §63](../research_report/sections/december_allgaps.tex) gives both bounds. These are ordinary integers with arbitrarily long finite delays. Choosing compatible lifts forever does not produce a single nonnegative integer parameter. Other smaller positive comparison sources remain available.

## 5.17. Resume the program without changing its quantifiers

Theorems E24 and E26 supply explicit unbounded merger families. A pointwise theorem must still handle the exceptional parameters. Theorem E29 rules out a universal constant tail deadline even if one can choose any smaller exponent. For a forward argument, the broad safe crossing budget should be the default quantitative objective. A new polynomial-in-$L$ theorem would fit it eventually; extending old carry estimates beyond $n\le3L-2$ requires new proofs.

Within the restricted endpoint case, there are three concrete reopening conditions:

1. Prove an actual source occupation or weight bound sufficient for one of E14 or E15's specified ledgers.
2. Prove that excessive actual charge, the fixed initial cofactor and the full future endpoint force E19's forbidden tiny odd pair.
3. Derive a controlled arithmetic description of actual surviving blocks that meets E23, or a quantitatively justified growing-dimension replacement.

Every option must retain the same source, original target, ordered word and actualness constraints. The published necessary prime escape, selected extrema, or high complexity do not themselves give an incompatible upper bound. An exact decoder is not a count theorem. A formal near-completion is not an actual integer orbit. A local potential counterexample using a different initial cofactor is not a disproof of the prescribed-source task.

A specified-family exclusion becomes a global proof only after three additional obligations are discharged:

1. Prove that every actual survivor in the retained endpoint case belongs to the excluded families.
2. Handle the other totals and bands to obtain original-target reduction on the source family.
3. Supply the induction closure and global coverage that connect that source family to every possible counterexample.

These are additional proof obligations, not established implications whose premises have already been satisfied.

For navigation, the following component families retain detailed proofs and controls beyond this chapter:

| Strand | Where to resume |
|---|---|
| Early arithmetic anchors, two-phase classification, ternary depth, algebraic-target degree and inverse-language obstructions | [arithmetic approximation](../research_report/sections/arithmetic_approximation.tex), [arithmetic rounds](../collatz_ordinal/arithmetic_rounds/README.md), [inverse targets](../historical/branch-plans-2026-12-08/inverse-certificates/TARGETS.md) |
| First-passage offsets, exact source filters, source-conditioned laws and height selection | [first-passage offsets](../research_directions/first-passage-offsets/README.md), [source-conditioned offsets](../research_directions/source-conditioned-offsets/README.md), [source height gap](../research_directions/source-height-gap/README.md) |
| Carry lifting, original-target score, slack profiles, prefix/suffix and separated-block certificates | [residual carry lifting](../research_directions/residual-carry-lifting/README.md), [residual slack profiles](../research_directions/residual-slack-profiles/README.md), [residual prefix/suffix](../research_directions/residual-prefix-suffix/README.md), [separated blocks](../research_directions/separated-block-arithmetic/README.md) |
| Interior-cell saturation, growing and interrupted caps, exact source-cover score | [interior phase defects](../research_directions/interior-block-phase-defects/README.md), [switch continuation](../research_directions/switch-defect-continuation-2026-12-08/README.md), [source cover](../research_directions/source-cover-continuation-2026-12-08/README.md) |
| Initial occupation, stopped carry, mechanical residence and renewal charges | [source occupation](../research_directions/source-occupation-2026-12-08/README.md), [carry upper bound](../research_directions/source-carry-upper-bound-2026-12-08/README.md), [post-stopping](../research_directions/post-stopping-carry-2026-12-08/README.md), [changing slack](../research_directions/changing-slack-renewals-2026-12-08/README.md), [terminal depth](../research_directions/renewal-depth-budget-2026-12-08/README.md) |
| Bounded entry, source bits, general cutoffs, cofactors, precision and full exposure | [bounded entry](../research_directions/bounded-entry-carry-2026-12-08/README.md), [source bits](../research_directions/source-bit-forcing-2026-12-08/README.md), [cutoffs](../research_directions/entry-cutoff-envelope-2026-12-08/README.md), [cofactors](../research_directions/source-cofactor-relations-2026-12-08/README.md), [precision lattice](../research_directions/precision-constrained-lattice-2026-12-08/README.md), [endpoint selection](../research_directions/endpoint-height-selection-2026-12-08/README.md) |
| Chronological real/dyadic limits, changed approximants, source height and finite-phase units | [orbit codes](../research_directions/orbit-code-separation/README.md), [chronological approximants](../research_directions/chronological-approximants/README.md), [trajectory bridges](../research_directions/trajectory-bridges/README.md), [approximation diagnostics](../research_directions/approximation-height-diagnostics/README.md), [phase dictionaries](../research_directions/phase-dictionary-units/README.md) |
| Structured words, Padé exclusions, effective repetitions and Subspace-Theorem compression | [parity gap](../collatz_ordinal/parity_gap/README.md), [rational tails](../collatz_ordinal/rational_tail_progress/README.md), [structured approximation](../research_directions/structured-parity-approximation/README.md), [paper 173 audit](../research_directions/structured-parity-approximation/paper173/README.md) |

This organization preserves the useful results without treating their accumulation as a proof of the missing source theorem. A researcher resuming the work should choose one stated sufficient conclusion, retain its exact contract, and supply the quantitative implication that has so far remained open.

# 6. Density, first passage, and information about a prescribed source

Statistical Collatz theorems establish substantial facts, but the probability space is part of every such theorem. A uniformly chosen starting integer, a uniformly chosen parity word, a composition with prescribed division total, and a particular Mersenne integer are different objects. This chapter develops the exact counting and conditioning statements needed to keep them separate. It also gives a concrete analytic research target which goes beyond the initial free-digit window.

We use the shortcut map $T$, write $\kappa=\log_2 3$, and continue the map after reaching $1$ when defining an infinite parity sequence. A first-descent assertion for a starting value greater than $1$ is unaffected by that convention.

## 6.1. Four meanings of “almost all”

For $E\subseteq\mathbb N_{>0}$, natural density and logarithmic density are

$$
d(E)=\lim_{X\to\infty}\frac{\#(E\cap[1,X])}{\lfloor X\rfloor},\qquad
d_{\log}(E)=\lim_{X\to\infty}\frac1{\log X}\sum_{\substack{n\le X\\n\in E}}\frac1n,
$$

when the limits exist. Natural density $\delta$ implies logarithmic density $\delta$: writing $A(t)=\delta t+o(t)$, summation by parts gives

$$
\sum_{n\le X,\ n\in E}\frac1n=\frac{A(X)}X+\int_1^X\frac{A(t)}{t^2}\,dt
=\delta\log X+o(\log X).
$$

A relative statement for finite samples $\mathcal A_b$ instead concerns $\#(E\cap\mathcal A_b)/\#\mathcal A_b$. It requires a theorem about those samples. An ambient density-one set may omit an entire sparse prescribed sequence.

There is also Haar probability on $\mathbb Z_2$, assigning each residue modulo $2^k$ mass $2^{-k}$. The parity conjugacy preserves these cylinder masses. Every single point has mass zero, so all ordinary integers together have Haar measure zero. An almost-everywhere theorem on $\mathbb Z_2$ consequently says nothing by itself about every positive integer.

A useful quantitative ambient hypothesis is

$$
\#([1,X]\setminus G)\le C X^{1-D},\qquad D>0.
\tag{6.1}
$$

For a progression of modulus $M$ containing about $X/M$ sample points, its relative exceptional proportion is bounded only by $O(MX^{-D})$. The dependence on $M$ becomes decisive when $M$ grows with the problem size.

## 6.2. Exact parity concentration and classical first descent

**Theorem D1 — finite parity sampling and density-one first descent.** For an integer $k\ge1$, among a complete residue system modulo $2^k$, the number $O_k$ of odd shortcut inputs has distribution $\operatorname{Bin}(k,1/2)$. For $u>0$,

$$
\Pr(O_k-k/2\ge u)\le e^{-2u^2/k},
\tag{6.2}
$$

and the same estimate holds for the lower tail. In particular, the set of positive integers having some strict first descent has natural density one.

**Proof.** The parity-residue bijection assigns exactly one residue to each length-$k$ binary word. Hence

$$
\mathbb E e^{\lambda(O_k-k/2)}=\cosh(\lambda/2)^k\le e^{k\lambda^2/8}.
$$

The inequality follows by integrating $(\log\cosh x)'=\tanh x\le x$ for $x\ge0$, and symmetry. Exponential Markov with $\lambda=4u/k$ proves (6.2).

For a transparent density argument one can use the weaker second-moment bound $\Pr(O_k>3k/5)\le25/k$, because the variance is $k/4$. A word $w$ of length $k$ has affine action

$$
T_w(n)=\frac{3^{O_k}n+\beta_w}{2^k},\qquad 0\le\beta_w\le3^k-2^k.
$$

If $O_k\le3k/5$, then $3^{O_k}<2^k$, since $3^3<2^5$. For $n\ge3^k$, the integer coefficient gap $2^k-3^{O_k}\ge1$ makes $T^k(n)<n$. Thus the number of starts at most $X$ without descent by time $k$ is at most

$$
3^k+\frac{25X}{k}+2^k.
\tag{6.3}
$$

For fixed $k$, divide by $X$ and let $X\to\infty$; then let $k\to\infty$. The upper density of integers without any finite descent is zero. $\square$

This reproduces a classical conclusion of Terras and Everett, not a proof of convergence for every input. Strong induction requires a descent certificate for **every** starting value; density one leaves exceptions. The elementary finite estimate also gives $O(X/\log X)$ exceptions with a suitable slowly growing $k$.

Sources: [Terras, 1976](https://doi.org/10.4064/aa-30-3-241-252), [Everett, 1977](https://doi.org/10.1016/0001-8708(77)90087-1), and the project's complete elementary development in [background_density.tex](../research_report/sections/background_density.tex).

## 6.3. A long initial ascent changes the sample law

For integers $b\ge1$ and $h$ with $0\le h\le b$, define the finite
long-ascent sample

$$
\mathcal A_{b,h}=\{n\in\mathbb Z_{>0}:2^b\le n<2^{b+1},\ n\equiv-1\pmod{2^h}\}.
$$

For these fixed $b,h$, put $N=2^{b-h}$. The members of
$\mathcal A_{b,h}$ are exactly

$$
n_a=2^h a-1,\qquad N<a\le2N.
$$

They have $h$ initial odd steps, with exact endpoint $T^h(n_a)=3^h a-1$. These steps may be the beginning of an even longer odd run.

**Theorem D2 — the sharp free-digit threshold.** For $h\le t\le b$, the odd count across this finite sample has the exact distribution

$$
O_t=h+\operatorname{Bin}(t-h,1/2).
\tag{6.4}
$$

Let $h=\lfloor\alpha b\rfloor$, with fixed $0\le\alpha<1$, and put

$$
\alpha_0=\frac2\kappa-1\simeq0.2618595071.
$$

If $\alpha<\alpha_0$, all but an exponentially small relative fraction satisfy $T^b(n)<n$. If $\alpha>\alpha_0$, only an exponentially small relative fraction have any descent by time $b$. No assertion at equality is included.

**Proof.** The parameter interval contains a complete residue system modulo $2^{b-h}$. Multiplication by the odd number $3^h$ permutes residues modulo every smaller power of two, so parity coding after the prescribed ascent proves (6.4).

For every shortcut path,

$$
T^t(n)=3^{O_t}\left(\frac n{2^t}+r_t\right),\qquad 0\le r_t<1.
\tag{6.5}
$$

When $\alpha<\alpha_0$, the mean $(b+h)/2$ lies below $b/\kappa$ by a fixed positive multiple of $b$. Equation (6.2) shows that, outside an exponentially small fraction, $O_b\le b/\kappa-\varepsilon b$ for some $\varepsilon>0$. Since $n\ge2^b$, (6.5) gives $T^b(n)/n\le2\cdot3^{O_b}/2^b<1$ for large $b$.

For $\alpha>\alpha_0$, descent at time $t$ requires $3^{O_t}<2^t$, since the additive term is nonnegative. For $h\le t\le b$ the mean exceeds $t/\kappa$ by

$$
\frac h2+t\left(\frac12-\frac1\kappa\right),
$$

whose minimum occurs at $t=b$ and is at least a positive constant times $b$ for large $b$. For $t>h$, the lower-tail bound and a union over at most $b$ times give exponential smallness. At $t=h$ the odd count is deterministic and descent is impossible; before $h$, the orbit is strictly increasing. $\square$

The next benchmark is $h=\lfloor b/3\rfloor$ and descent by $2b$. It deliberately crosses the range justified by free source digits. Recorded exhaustive samples have $699/4096$, $9518/65536$, and $146413/1048576$ failures at $b=18,24,30$, respectively. These are finite counts, not an asymptotic trend theorem. Their definitions and exact checking scope are in [LONG_ASCENT_TRANSFER.md](../research_directions/sufficient-set-mergers-2026-12-08/ascent/LONG_ASCENT_TRANSFER.md).

## 6.4. Ordered offsets and exact source conditioning

Fix a positive odd integer $y_0$. For every $j\ge1$, define its
actual odd-to-odd iteration recursively by

$$
a_j=v_2(3y_{j-1}+1),\qquad
y_j=\frac{3y_{j-1}+1}{2^{a_j}},
$$

and define cumulative valuation totals by $K_0=0$ and

$$
K_j=\sum_{i=1}^j a_i\qquad(j\ge1).
$$

More generally, let $m\ge1$ and let $(a_1,\ldots,a_m)$ be any word of
positive integers, whether or not it is the actual valuation word of a
source. Define $K_0=0$ and $K_j=\sum_{i=1}^j a_i$ for $1\le j\le m$,
and then define

$$
B_m=\sum_{j=1}^m3^{m-j}2^{K_{j-1}},\qquad F_m=2^{-K_m}B_m.
$$

Induction gives $2^{K_m}y_m=3^m y_0+B_m$. The total $K_m$ controls the multiplier; the ordered numerator $B_m$ controls the offset. Reordering valuations preserves the total and generally changes the orbit.

**Theorem D3 — exact source filter.** A positive composition $a_1+\cdots+a_m=s$ is the first $m$ exact valuations of a prescribed positive odd integer $y_0$ if and only if

$$
B_m\equiv2^s-3^m y_0\pmod{2^{s+1}}.
\tag{6.6}
$$

At most one composition with these fixed $y_0,m,s$ satisfies this condition.

**Proof.** An actual endpoint is odd, so $3^m y_0+B_m=2^s y_m$ gives (6.6). Conversely, for $j<m$, expand the final numerator modulo $2^{K_j+1}$. All terms after the first following offset vanish, yielding

$$
0\equiv3^{m-j}(3^j y_0+B_j)+3^{m-j-1}2^{K_j}
\pmod{2^{K_j+1}}.
$$

Since the power of three is odd, this forces $v_2(3^j y_0+B_j)=K_j$. The terminal equality of valuations follows from (6.6). Every $y_j=(3^j y_0+B_j)/2^{K_j}$ is therefore a positive odd integer, and $B_j=3B_{j-1}+2^{K_{j-1}}$ gives the required exact step. Uniqueness follows from deterministic iteration. $\square$

The extra bit matters: from $y_0=1$, the proposed one-letter word $a_1=1$ gives an integral even endpoint, whereas the actual valuation is two. Under the uniform composition law $\mathcal C_{m,s}$, complete source admissibility has probability either zero or $\binom{s-1}{m-1}^{-1}$. Conditional on success, the word is a point mass. Its Fourier coefficients have magnitude one. “Mixing after conditioning on the entire source” is therefore an impossible target.

**Theorem D4 — exact remaining randomness after a partial source filter.** Let $z$ be odd, with actual valuations $\alpha_i$ and totals $T_j$. Fix $1\le h\le s$ and require only

$$
3^m z+B_m\equiv0\pmod{2^h}.
$$

Set $p=\max\{j:T_j<h\}$, $c=h-T_p$, $\ell=m-p$, and $u=s-h+1$. The event is empty if $p\ge m$ or $u<\ell$. Otherwise its words are exactly

$$
(\alpha_1,\ldots,\alpha_p,b_1+c-1,b_2,\ldots,b_\ell),
\qquad b\in\mathcal C_{\ell,u},
\tag{6.7}
$$

and the adjusted suffix $b$ is uniform. The event's probability is

$$
\frac{\binom{s-h}{\ell-1}}{\binom{s-1}{m-1}}.
$$

**Proof.** At every formal checkpoint strictly before bit $h$, the same reduction used in D3 forces equality with the corresponding actual valuation. At the first unfinished checkpoint it forces only $a_{p+1}\ge c$. Conversely these completed valuations and that last inequality make the final numerator divisible by $2^h$. Subtracting $c-1$ from the first remaining part leaves a positive composition of total $s-T_p-c+1=s-h+1$. This is a bijection, proving uniformity and the count. $\square$

The complete offset is the suffix offset plus a deterministic translation. Thus Fourier **magnitudes** can be transferred through surviving suffix conductors without dividing by the possibly tiny source-cylinder probability. The full formulas and rational restart are in [PARTIAL_SOURCE_CONDITIONING.md](../research_directions/source-conditioned-offsets/PARTIAL_SOURCE_CONDITIONING.md).

## 6.5. What the renewal and real-offset theorems establish

**Theorem D5 — inherited fixed-total cancellation, with its scope.** For a compact $K\subset(\kappa,\infty)$ and every fixed $A>0$, the uniform composition law on $\mathcal C_{m,s}$ satisfies

$$
\left|\mathbb E\exp\left(\frac{2\pi i\xi[F_m]_{3^m}}{3^m}\right)\right|
\le C_{A,K}m^{-A},\qquad s/m\in K,\quad3\nmid\xi.
\tag{6.8}
$$

For even $m$, the conclusion survives conditioning on events determined by consecutive pair totals and having probability at least a fixed inverse power of $m$.

**Proof outline; the complete renewal proof is a separate project result.** Independent geometric letters of mean $s/m$, conditioned on their total, give exactly the uniform composition law. The conditioning event has probability comparable to $m^{-1/2}$. Given a pair total, its internal splits stay uniform; total three supplies the two splits whose character contributions cancel. A nonnegative damping majorant, using the positive drift $s/m>\kappa$, decays faster than any fixed inverse power. Conditioning this nonnegative bound costs a polynomial factor. One cannot instead divide an arbitrary oscillatory expectation by an event probability. The project proves the uniform renewal estimates explicitly, adapting the mechanism in [Tao, Section 7](https://arxiv.org/html/1909.03562v7#S7); see [UNIFORM_RENEWAL_PROOF.md](../research_directions/first-passage-offsets/UNIFORM_RENEWAL_PROOF.md).

First-passage constraints can be imposed carefully. For $m=2J$, the pair-total bridge conditions $K_{2j}\le js/J$ hold with probability at least $1/J$: rotate the pairs to start after a maximum of their centered partial sums. This preserves the splits required by the damping proof. With $y_0\ge N\ge m$, $s=\lfloor\kappa m+\log_2(y_0/N)\rfloor+2$, and $s/m\ge32/17$, the report proves first passage below $N$ during the last ten odd checkpoints of every such **real affine** bridge. Positivity of offsets proves survival earlier; the exact product of $(1+1/(3y_j))$ bounds the final additive correction. Integer admissibility is an additional premise. Conditioning on the unrestricted first-passage event need not preserve pair splits. See [PAIRED_BRIDGES.md](../research_directions/first-passage-offsets/PAIRED_BRIDGES.md).

Several limits are proved, not just suspected:

- Primitive Fourier decay does not imply fine-scale total-variation mixing. The composition law has at most $\binom{s-1}{m-1}$ atoms. Smoothing over a subgroup of size $3^{m-k}$ leaves distance at least $1-\binom{s-1}{m-1}/3^{m-k}$. At $m=5q,s=8q,k=\lfloor q/10\rfloor$, this tends to one even though $s/m>\kappa$.
- At low means, $m\le s\le21m/20$, a specified primitive coefficient is at least $1-4\pi/17>1/17$. A uniform extension into that region is false.
- After a partial source filter, cancellation extends through the remaining suffix length, with further logarithmic extensions proved. It need not survive the original full conductor: a recorded mean-two example retains 300 suffix valuations and still has a full-conductor coefficient exceeding $0.9999$.

The real offsets have a different limiting law. For independent positive geometric $A_i$ of mean $\mu>\kappa$,

$$
F_\mu=\sum_{j\ge1}3^{j-1}2^{-(A_1+\cdots+A_j)}
$$

is finite almost surely. The project proves non-atomicity, bounded fractional moments uniformly on compact mean intervals, and characteristic-function approximation of fixed-total offsets with error $O(\log^2 m/m)$ on bounded real-frequency windows. Its exact positive-moment condition is

$$
\mathbb E F_\mu^t<\infty
\quad\Longleftrightarrow\quad
\frac{3^t}{1+\mu(2^t-1)}<1.
$$

In particular $F_2$ has infinite mean. By contrast, the mean-two **fixed-total finite** ensemble satisfies $\mathbb E F_m=(\sqrt\pi/2)\sqrt m-1+O(m^{-1/2})$, while the unconditioned finite geometric ensemble has mean $m/3$. These distinct averages are compatible. They should not be substituted for one another in experiments or source estimates.

Exact-source representatives, normalized by their full dyadic period, also have interval discrepancy smaller than every fixed inverse power of the length. General partial filtering gives a wrapped coordinate; unwrapped equidistribution is proved for logarithmic source precision. These are additive error bounds for large ensembles. They do not exclude one word in an exponentially large fiber. Full statements, real-frequency resonances and conductor boundaries are in [source-conditioned-offsets](../research_directions/source-conditioned-offsets/README.md) and [source-height-gap](../research_directions/source-height-gap/README.md). The latter's height selector and original-target correction are developed in Chapter 5.

## 6.6. An elementary exponential descent theorem for an ensemble

The analytic distribution results are stronger machinery than needed for one useful almost-all conclusion.

**Theorem D6 — descent of least exact source representatives.** Choose $a\in\mathcal C_{m,s}$ uniformly with $s/m\in K=[\mu_-,\mu_+]\subset(\kappa,\infty)$. Let $R$ be the least positive odd representative selected by (6.6), and $Y=(3^mR+B_m)/2^s$. Then

$$
\Pr(Y\ge R)\le
\frac{\left\lfloor(Q+1)/2\right\rfloor}{\binom{s-1}{m-1}},
\qquad
Q=\frac{(3/2)^m-1}{1-3^m/2^s},
\tag{6.9}
$$

and this is at most $C_K m e^{-\beta_K m}$, where

$$
\beta_K=H(\mu_-)-\log(3/2)>0,
\qquad H(\mu)=\mu\log\mu-(\mu-1)\log(\mu-1).
$$

**Proof.** Each suffix has at least one division per letter, so

$$
F_m\le\sum_{r=0}^{m-1}\frac{3^r}{2^{r+1}}=(3/2)^m-1.
$$

Since $Y=\lambda R+F_m$, $\lambda=3^m/2^s<1$, failure implies $R\le Q$. Different words have different least source representatives, by deterministic valuation uniqueness. At most $\lfloor(Q+1)/2\rfloor$ positive odd representatives can fail, proving (6.9).

For an explicit rate, the modal probability of a binomial distribution with $s$ trials and success probability $m/s$ is at least $1/(s+1)$. Its mode is $m$, giving

$$
\binom{s-1}{m-1}\ge\frac{e^{mH(s/m)}}{(s/m)(s+1)}.
$$

Also $\lambda\le3/2^{\mu_-}<1$. Divide the bounds and use that $H$ is increasing. Positivity of $\beta_K$ follows already from $\kappa>3/2$ and $H(3/2)-\log(3/2)=\tfrac12\log3$. $\square$

The exact partial-fiber mass extends the result to logarithmically many prescribed source bits, and to a sufficiently small linear number. The source remains the least representative assigned to each completion, not a fixed externally prescribed integer. This is why the exponential conclusion does not settle the residual family. See [EXACT_SOURCE_DESCENT.md](../research_directions/source-conditioned-offsets/EXACT_SOURCE_DESCENT.md).

## 6.7. Published almost-all theorems and the quantitative transfer obstruction

[Tao's Theorem 1.3](https://arxiv.org/html/1909.03562v7#S1) states that, for every $f(n)\to\infty$, the orbit minimum is less than $f(n)$ for logarithmically almost all starting integers. Replacing $f$ by the constant two is not permitted. The theorem supplies neither a uniform deadline nor a relative estimate on our sparse family.

[Inselmann's Theorem 1.1](https://arxiv.org/html/2402.03276v3#S1) gives the approximation $(\sqrt3/2)^t m^{1\pm\epsilon}$ simultaneously through $t\le\log_2 m/(1-\log_2\sqrt3)$ on a natural-density-one set. Lemma 2.13 transfers an exceptional exponent $D$ to simultaneous progressions $3^kM+i$ when $k\le\eta\log_3M$ and $\eta<D/(2-D)$; the resulting exponent is $D(1+\eta)-2\eta$. Its quantified hypotheses cannot be replaced by density one.

**Theorem D7 — an obstruction to the direct ambient transfer for the long-ascent target.** For $h=\lfloor b/3\rfloor$, the sufficient growth error is

$$
0<\epsilon<\epsilon_0=\frac{12-7\kappa}{2(2+\kappa)}\simeq0.1262583.
$$

Single-translate ambient counting requires $D>\kappa/(2+\kappa)\simeq0.4421141$. But any good set satisfying

$$
T^t(m)\le C_0(\sqrt3/2)^t m^{1+\epsilon}
\quad(0\le t\le\lfloor\log_2m\rfloor)
$$

and (6.1), with a fixed $C_0>0$, must satisfy $D\le2\epsilon/\kappa$. These conditions are incompatible in the displayed error range. The desired deadline estimate would have to hold at $q=2b-h$, which is longer than the displayed window: $q/\log_2m_a\to5/(2+\kappa)\simeq1.3947$. The shorter window is used only to prove the obstruction. Any proposed uniform envelope extending to the required deadline includes it and therefore inherits the obstruction.

**Proof.** The post-ascent starts have size $m_a=2^{Ab+O(1)}$, $A=(2+\kappa)/3$, while the sample has size $2^{2b/3+O(1)}$. An ambient bound gives relative error

$$
O\left(2^{[A(1-D)-2/3]b}\right),
$$

which decays only above the stated $D$ threshold. At remaining time $q=2b-h$, the proposed growth estimate gives

$$
\log_2(T^q(m_a)/n_a)
\le\left(\frac{7\kappa-12}{6}+\epsilon A\right)b+O(1),
$$

yielding $\epsilon_0$.

For the upper bound on $D$, fix $\theta>2\epsilon/\kappa$, $\theta<1$. Among $m\in[2^B,2^{B+1})$, the $2^{B-\lfloor\theta B\rfloor}$ starts congruent to $-1$ modulo $2^{\lfloor\theta B\rfloor}$ have that many initial odd steps. At their final odd step, the ratio of the actual value to the proposed envelope grows at least as a constant times $2^{(\kappa\theta/2-\epsilon)B}$. All these starts eventually violate the envelope. Comparing their count with $O(2^{(1-D)B})$ forces $D\le\theta$, and then $D\le2\epsilon/\kappa$. For $\epsilon<\epsilon_0$ the upper bound is below $0.1593203$. $\square$

The simultaneous Lemma 2.13 application requires the still stronger $D>2\kappa/(2+\kappa)\simeq0.8842282$. D7 rules out this particular all-time ambient strategy, not the proposed relative theorem or every possible use of Inselmann's methods.

## 6.8. A source-specific tail criterion for descent by time $2b$

The following implication was isolated in the strategy assessment. Theorem D13 below establishes its tail hypothesis without assuming independence beyond time $b$.

**Theorem D8 — a sufficient relative tail or exponential-moment estimate.** Let $h=\lfloor b/3\rfloor$, $N=2^{b-h}$, $q=2b-h$, and let $R_a$ count odd inputs during the first $q$ steps from $m_a=3^h a-1$, $N<a\le2N$. Put

$$
\eta_* =2/\kappa-7/6\simeq0.0951928405,
\qquad E_b=\frac{2b}{3\kappa\,2^b\ln2}.
$$

Failure to descend below $n_a=2^h a-1$ by time $2b$ implies

$$
R_a-q/2\ge\eta_*b-E_b.
\tag{6.10}
$$

Thus, for any fixed $0<\delta<\eta_*$, an estimate

$$
\#\{a:R_a-q/2\ge\delta b\}=o(N)
\tag{6.11}
$$

would prove relative density-one descent by $2b$. More strongly, suppose $\lambda>0$, $C>0$ and $c<\lambda\eta_*$ are fixed constants independent of $b$. If

$$
\frac1N\sum_a e^{\lambda(R_a-q/2)}\le C e^{cb},
\qquad c<\lambda\eta_*,
\tag{6.12}
$$

then the failure fraction is at most $C e^{-(\lambda\eta_*-c)b+\lambda E_b}$.

**Proof.** On failure every iterate $n_j$ is at least $n_a$. Multiplying the exact step ratios gives

$$
0\le\log_2(T^{2b}(n_a)/n_a)
\le\kappa(h+R_a)-2b+\frac{2b}{3n_a\ln2}.
$$

The error bound uses $\log(1+u)\le u$ on each odd-step correction $1+1/(3n_j)$. Since $n_a\ge2^b$,

$$
R_a-q/2\ge\eta_*b+\frac{b/3-h}{2}-E_b\ge\eta_*b-E_b.
$$

This proves (6.10) and the implication from (6.11). Applying exponential Markov to (6.12) proves the final bound. $\square$

For example, the **unproved** estimate (6.12) with $\lambda=0.2$ and $c=0.01$ would give decay rate approximately $0.0090385681b$. The theorem proves the implication, not this moment estimate. A valid relative estimate could leave every individual Mersenne input exceptional.

An earlier cut helps explain the proof of (6.11). At $t_0=b-\ell\ge h$, each parity cylinder has inputs $n=a_w+2^{t_0}r$ and images

$$
T^{t_0}(n)=c_w+3^{o_w}r,
$$

over an interval of $2^\ell$ parameters. No previous descent imposes linear inequalities in $r$, leaving an exact, possibly empty, interval. Retain each interval, its original source expression, and its prefix odd-count weight. Theorem D12 uses a short-block discrepancy estimate on affine progressions. A single interval supplies only $\ell$ additional free bits, ending again at time $b$. Cutting earlier alone does not extend the independent-bit window.

## 6.9. Densities of certificate families and the interpretation of experiments

**Theorem D9 — a sufficient condition for summing infinitely many cylinder densities.** Suppose disjoint canonical parity cylinders $C_g$ have depths $K_g$, and each accepted family $U_g$ satisfies $C_g\cap[L_g,\infty)\subseteq U_g\subseteq C_g$. Suppose all but finitely many $C_g$ lie in a finite residue cover $V_k$, with $d(V_k)\to0$. Then

$$
d\left(\bigcup_gU_g\right)=\sum_g2^{-K_g}.
$$

**Proof.** Finite subunions have their exact density sums. Omitted cylinders have upper density at most $d(V_k)$. The cutoff exceptions in the retained finite subunion are finite; all other exceptions lie in $V_k$. Let $k\to\infty$. $\square$

The final hypothesis is essential: an infinite union of finite exception sets can be large. The repository supplies explicit covers, for example words avoiding $00$ have cylinder mass at most $(3/4)^{\lfloor k/2\rfloor}$. This supports exact densities of named terminal-ladder, multi-burst and connector subsets, with rational numerical enclosures. They measure additional first-descent coverage of specified selectors, not the density of divergent orbits; nested families must not be added twice. See [density.tex](../research_report/sections/density.tex).

There are also proved limitations. The complete one-odd-run inverse template covers a set of odd targets congruent to one modulo three with absolute natural density at most $79/1404$. Its complement in that ambient residue class has density at least $155/1404$. For Mersenne exponents the report separately controls the number of active rules and proves a positive lower density of missed exponents. A bare sum of cylinder weights would not justify that second infinite-union statement. See [inverse_density.tex](../research_report/sections/inverse_density.tex).

Finite trajectory tables, numerical Fourier averages, scatter plots, and branch-frequency summaries are useful controls and conjecture generators. Their evidential content is their stated sample and stopping rule. Exact rational density enclosures become theorems only through a proved remainder estimate; a floating average is illustrative. Likewise, many scattered occurrences of a favorable phase pattern do not imply the estimate for one long initial block: order affects both offsets and accumulated size. Chapter 5 treats the project's explicit scattered-switch countermodels. The next sections prove the required relative bound and distinguish it from a statement about one specified source.

## 6.10. Coalescence of two affine starts

The question in Chapters 4 and 5 is whether two trajectories meet. At a fixed tail clock $n$, the stronger test of **identical equality on a binary class** makes this a counting problem. Two affine expressions agree on a whole class exactly when both slopes and both intercepts agree. A single accidental equality need not pass this test.

**Theorem D10 (affine coalescence).** Let $d\ge0$ and $b$ be integers. Write $p_n$ for the fraction of classes $X\bmod2^n$ on which $T^nX=T^n(3^dX+b)$ fails to hold identically. For $n\ge1$,

$$
p_n\le C\frac{1+d+\log(1+|b|)}{\sqrt n}.
$$

Unless $(d,b)=(0,0)$ we also have $p_n\ge c/\sqrt n$, with absolute positive $C,c$. Among any $M\ge2$ consecutive terms of an odd-step progression, at most $O(M(1+d+\log(1+|b|))/\sqrt{\log M})$ fail the test at $\lfloor\log_2 M\rfloor$. Use positive starts for the orbit interpretation.

**Where the square root comes from.** Reveal the binary digits of $X$ from low to high. After each step the two states are affine functions of the unused digits with odd slopes $3^i,3^j$. Sort by exponent and write $Q=3^D P+B$ with $D=|i-j|$, $H=|B|/3^D$. Both parities are individually fair, but their relation is already known. When $D>0$, an even $B$ keeps $D$ unchanged. An odd $B$ moves it up or down by one with equal probability. Ignoring waits gives a symmetric walk until it first hits zero.

The waiting time through the next move at level $k>0$ has conditional mean at most $w_k=v_2(3^k-1)+2$, since waiting for $s$ equal parities requires $(3^k-1)P+B\equiv0\bmod 2^s$. We have $\sum_{k\le m}w_k\le5m$. From $d>0$ the embedded walk visits $k$ an expected $2\min(d,k)$ times before zero. Stop at zero or $m=\lceil\sqrt n\rceil$. Reaching $m$ first costs probability $d/m$ when $d<m$. Hence the expected time truncated at $n$ to hit zero is $O(d\sqrt n)$, and a return from zero costs $O(\sqrt n)$ after truncation.

**Equal slopes still leave an intercept.** Let $\lambda=(1+\sqrt3)/(2\sqrt2)<1$, choose $\lambda<q<1$, and put $V=q^D\sqrt H$. The two parity cases give

$$
\mathbb E(V'\mid\text{past})\le (\lambda/q)V+q^{D-1}.
$$

The expected additive cost until a return is bounded by $q^{-1}+\sum_{k\ge1}2kw_kq^{k-1}<\infty$. The weight $q^D$ is crucial because the untruncated return time can have infinite mean. At returns, $\sqrt{|B|}$ therefore has a contracting conditional expectation up to an absolute additive constant. Applying the logarithm to one plus this quantity gives a uniformly negative expected increment outside a finite set.

At a tie orient the pair as $P,P+b'$ with $b'>0$. For even $b'$ take $P$ even to halve the offset. For $b'\equiv3\bmod4$ two suitable digits reduce it to $(3b'-1)/4$. For $b'\equiv1\bmod4$, $b'>1$, they reduce it to $(3b'+1)/4$. Finally $8u+4$ and $8u+5$ both reach $3u+2$ in three steps. Thus from the finite set a bounded number of returns gives a uniformly positive chance of absorption. The drift controls the expected cost of a failed attempt. The [stopped expectation calculation](../research_directions/affine-coalescence-2026-12-12/COALESCENCE.md) gives $O(1+\log(1+|b|))$ expected further returns.

Truncating each excursion at $n$ now proves the upper bound. For the lower bound, the embedded walk from one avoids zero for $n$ moves with probability $2^{-n}\binom{n}{\lfloor n/2\rfloor}$ by reflection. At zero with nonzero offset the pair must first leave for level one after stripping the offset's powers of two. Finally each class occurs at most twice among $M$ consecutive terms at depth $\lfloor\log_2 M\rfloor$. This transfers the estimate to ordinary integers. Chapter 5 proves a separate transfer for the much thinner Mersenne sequence.

**Corollary D11 (an ascent of arbitrary length).** For $h\ge10$, $x=2^ha-1\in S$, $a>0$, a smaller member is

$$
y=4(2^{h-9}a-1)=(x+1)/128-4 .
$$

Among $M$ consecutive choices of $a$ in the resulting progression modulo 27, all but $O(M/\sqrt{\log M})$ merge with $y$ by source time $h+\lfloor\log_2 M\rfloor$, uniformly in $h$.

**Proof.** Since $2^9\equiv-1\bmod27$, the expression in parentheses is 5 modulo 27. Halve $y$ twice, then take $h-9$ odd steps. At clocks $h-7$ and $h$ the states are $X=3^{h-9}a-1$ and $3^9X+3^9-1$. The step of $X$ is odd, so D10 applies. $\square$

On the long-ascent sample intersected with $S$ this gives failure fraction $O(1/\sqrt{b-h})$ by time $b$ when $b-h\to\infty$. On the entire sample the same estimate holds using $2^{h-1}a-1$ and gap one. When $h=\lfloor b/3\rfloor$, direct descent by $b$ is exponentially rare. A merger can already have succeeded.

## 6.11. Going beyond the freely varying digits

After an initial word of length $h$ with $p$ odd inputs on $x=x_0+2^ha$, the endpoint has the form $m=3^pa+c$. Varying $a$ over $2^\ell$ consecutive integers gives exactly $\ell$ freely distributed parity digits. What permits estimates on a longer tail is an arithmetic bound for a **short later block**, averaged over the original interval of parameters. Put $\Delta=1-\kappa/2$.

**Theorem D12 (uniform progression estimate).** Fix $C,\rho>0$. For nonnegative integers $p,\ell,F\le Cb$ assume

$$
\ell\ge\rho b,\qquad \ell+\kappa p-\Delta F\ge\rho b.
$$

Let $m=3^pa+c$ be positive throughout any $2^\ell$ consecutive integer parameters $a$, with arbitrary common integer $c$. For any fixed $\delta,\zeta>0$, outside a relative fraction $O(e^{-c_0b})$ with $c_0>0$, simultaneously for $0\le t\le F$,

$$
|o_t(m)-t/2|<\delta b,\qquad
0\le T^t m-3^{o_t(m)}m/2^t\le2^{\zeta b}.
$$

The constants are uniform in the translate and the parameter interval. The threshold is ineffective.

**The arithmetic step.** Write $N=2^\ell$, $Q=2^s$ and $\alpha=3^u/2^{t+s}$, where $t,s\ge1$, $u\ge0$, and all exponents are $O(b)$. Suppose for fixed $\gamma>0$ that

$$
s\le\ell-\gamma b,\qquad t+s\le\ell+\kappa u-\gamma b .
$$

Every arc of length $1/Q$ contains at most $8N/Q$ of the fractional parts $\{\alpha a+\beta\}$ for all large $b$, uniformly in the shift. To see why, suppose $1\le l\le Q$ and $|\alpha l-r|\le1/N$ for an integer $r$. Then $r>0$ by the second margin. Put $X=3^u l$, $Y=2^{t+s}r$. They differ since $l<2^{t+s}$. The product for $X,X-Y$ at infinity and the coordinate forms at two and three satisfies

$$
|X|\,|X-Y|\,|XY|_2\,|XY|_3\le l/N\le2^{-\gamma b}.
$$

The height is at most exponential in $b$. The [rational Subspace Theorem](../research_report/sections/paper173_algebra.tex) forces finitely many possible lines. Along unbounded violations $Y/X\to1$, forcing the excluded line $Y=X$. Dirichlet approximation therefore gives a reduced denominator $Q<l\le N$ with error at most $1/(Nl)$. Absorb the interval start into the shift. The rational grid moves each point by at most $1/l$, giving at most $(N/l+1)(l/Q+3)\le8N/Q$ hits.

**Counting a later block.** Let $j=o_t(m)$. If the past word has maximum suffix log multiplier $W\le R$, the additive correction to $3^j m/2^t$ is at most $t2^R$. A specified next word of length $s$ prescribes the endpoint modulo $2^s$. Divide by $2^s$ and use the arc estimate with $u=p+j$. For a bad set $\mathcal B$ of such words the proportion of the original sample retained so far and now failing is at most

$$
8(t+1)(2+t2^R)\,|\mathcal B|/2^s.
$$

The factor $t+1$ counts odd totals. For each total we enlarge the count to the original interval, avoiding a sum over past words. At $t=0$ ordinary parity coding applies.

**Iterating without an independence assumption.** Use a fixed number $J$ of blocks of length at most $\lfloor\rho b/4\rfloor$. Keep all prefix deviations within $\beta b$ on each block with $J\beta<\min(\delta,\rho/(4\kappa))$. This preserves both arithmetic margins with $\gamma=\rho/2$. Starting at $R_0=0$, prescribe $R_{i+1}=2R_i+rb$ and require the suffix bound $R_i+rb$ on **every prefix** of block $i+1$. Suffix log multipliers are subadditive under concatenation. For a fixed suffix the mean multiplier over binary words is one. Markov and a union bound therefore give an exponentially small tail in the permitted suffix bound. Combining this with Hoeffding's prefix bound, the loss at stage $i+1$ is at most

$$
\operatorname{poly}(b)\left(2^{-rb}+2^{R_i}e^{-2\beta^2 b/C}\right).
$$

Choose $r>0$ so small that $(2^J-1)r<\min(\zeta/2,\beta^2/(C\ln2))$. The sum is exponentially small, and $t2^{R_J}\le2^{\zeta b}$ eventually. This proves D12. [Report §61](../research_report/sections/december_descent.tex) records the full argument.

## 6.12. The relative descent question is settled

**Theorem D13 (first descent on the specified sample).** In Theorem D8, (6.11) holds with $O(Ne^{-c_0 b})$ in place of $o(N)$ for each fixed $\delta>0$. Outside an exponentially small relative exception, $T^{2b}n_a<n_a$. For every fixed $\epsilon>0$, the first descent time $\tau$, set to infinity on failure, satisfies

$$
\left|\tau(n_a)-\frac{\kappa}{2-\kappa}h\right|\le\epsilon b
$$

with an exponentially small relative exception. Thus the center of $\tau/b$ is about $1.273$.

**Proof.** Use $p=h$, $\ell=b-h$, $F=2b-h$, $c=-1$. The second margin in D12 is $(7\kappa-6)b/6+O(1)$, so $\rho=1/2$ works eventually. This proves (6.11). For the first descent take $\zeta=1/2$. The initial $h$ steps strictly increase. After those steps the leading term divided by the **original** source has base-two logarithm

$$
(\kappa-1)h-\Delta t+O(1)\ \pm\ \kappa\delta b,\qquad 0\le t\le F.
$$

The additive correction to the ratio is between zero and $2^{-b/2}$. Choose $\delta$ small relative to $\epsilon$. Before the lower edge of the window the ratio exceeds one, and by the upper edge it is below one. Adding the initial $h$ steps to the crossing time gives the stated center. At $F$ the ratio is exponentially small. $\square$

For any fixed $0<\alpha<1$, the concentration statement extends to $h=\lfloor\alpha b\rfloor$ by choosing $F$ just beyond $(\kappa-1)h/\Delta$. The $2b$ deadline above concerns $\alpha=1/3$. Restricting to $S$ costs a bounded factor in relative density. An endpoint below $n_a/2^{17}$ then lifts into $S$ by at most 17 doublings. No such estimate follows for a single prescribed Mersenne input from D12, since it has no free parameter interval. The [research proof](../research_directions/affine-coalescence-2026-12-12/DESCENT.md) also explains the uniformity when $\alpha$ stays in a compact subinterval of $(0,1)$.

## 6.13. What can be achieved by changing a sparse set of steps?

Vasilyev's [Question 7.12](https://arxiv.org/pdf/2611.20344v2#page=33) separates two tasks. One asks for a periodic choice with small change density that contracts on every cycle of its residue graph. The other asks for one change set of density zero whose modified trajectories all reach 1 or at least stay bounded.

**Theorem D14 (two modifications verified in Lean).** Both tasks have affirmative answers using only changes at odd inputs. In both constructions the new step at a changed input is $(x+1)/2$.

For the first task fix $k\ge1$. Remove every up-step whose ordinary shortcut prefixes obey $317o_j\ge200j$ for every $1\le j\le k$. The parities depend only on the residue modulo $2^k$. At most a fraction $2^{-k/20}$ of all residues are changed. From any unchanged residue consider the **first** negative score. The remaining suffix from each earlier position also has negative score, so that position is unchanged. This works for every lift since the remaining binary digits determine the suffix parities. Thus every graph path has a negative prefix within $k$ steps. Repeating an expanding cycle would contradict this via successive negative prefixes. The formal proof also bounds every eventual orbit by $6^k$.

For global convergence use actual integer values. Change $x\ge2$ if the ordinary shortcut values through $\lfloor\log_2 x\rfloor$ steps all stay at least $x$. Every changed input drops immediately. For any other $x\ge2$ let $t$ be its first drop. At every earlier position $y\ge x$ the remaining time is at most $\lfloor\log_2 y\rfloor$ and the same endpoint is below $y$. Thus none of the steps through the drop is changed. Strong induction gives convergence. For example, the modified orbit from 27 begins

$$
 27\to14\to7\to4\to2\to1 .
$$

Lean bounds the changes by $7H^{19/20}$ in every interval of length $H$. For the original map a trajectory avoiding one must keep encountering changes because each tail attains a minimum. After a changed input the original and modified trajectories separate. This explains why convergence for the modified map leaves the main question open.

The [Lean proofs and reproduction commands](../lean/MODIFICATION.md) cover both constructions. A separate [ordinary argument](../research_report/sections/landing_modify.tex) using the exact multiplier test, a ballot count and disjoint cycles gives the optimal periodic change density up to constants,

$$
 \Theta\left(2^{-(1-\theta)k}/k^{3/2}\right),
 \qquad \theta=H_2(\log_3 2)=0.949955527\ldots .
$$

Here $H_2$ is binary entropy. The same ballot count on **reversed** ternary histories improves the earlier asymptotic cover by a factor of the depth. [Report §69](../research_report/sections/landing_ballot.tex) separates that refinement from the practical test of S32.

## 6.14. Why counting both sides of a visit helps

A length-$s$ word determines one binary class of starts. If it has $v$ odd inputs it also determines one ternary class of endpoints modulo $3^v$. These facts apply to the **same** intermediate value when we inspect a past word ending there and a future word beginning there. We cannot multiply the two densities as if the events were independent.

**Theorem D15 (common-time images).** Put $p=\theta-10^{-10}$ and $K=10^{11}$. For every interval $I$ of $4^s$ consecutive positive integers,

$$
 |T^{Ks}(I)|=O(4^{ps}).
$$

As a consequence the number of distinct values of any one orbit in any $H$ consecutive integers is $O(H^p)$, uniformly in the orbit and the location. The estimate is an ordinary proof and the constant is ineffective.

**Main idea.** Write $\rho=\log_3 2$. If a prefix of length $t\le3s$ has substantially fewer than $\rho t$ odd steps, group inputs by $t$ and the odd count. The common slope maps each group into a shorter interval. This pays for induction. If the first $s$ or $2s$ steps have substantially more than the target and there was no deficit, a weighted binomial estimate already gives a strict saving.

What remains is a visit $y=T^s x$ with a nearly balanced past and future. The [two-sided bound](../research_report/sections/landing_energy.tex) counts such $y$ on a slightly shorter scale $b$. Write $y=u+2^b v$. For fixed low bits $u$, the past restricts $v$ modulo a power of three and the future restricts it modulo $2^b$. The difference of the two shifts has small multiplicity by the $p$-adic Subspace Theorem. To control average overlap, count quadruples of permitted binary residues with the same pair sum. At each bit, three lifted parities determine the fourth. This saves a fixed power. [Report §73](../research_report/sections/landing_images.tex) puts the three cases together.

The passage to a single orbit is important. On an orbit without repetitions an iterate is injective. It also permutes each cycle. If an orbit has a preperiod, discard at most its last $Ks$ preperiodic states before comparing images. The remaining preperiodic states land injectively outside the cycle.

## 6.15. Two new return tests

**Corollary D16 (sparser mandatory visits).** Two decidable subsets of $\mathcal A$ are each visited infinitely often by every index orbit avoiding zero.

| Set | Candidate bound | Time to one or a visit |
|---|---|---|
| $\mathcal J$ | $O(H^{\theta-9\cdot10^{-11}})$ up to $H$ | $O(1+\log x)$ shortcut steps |
| $\mathcal U$ | $O(H^{\theta-10^{-12}})$ in any interval of length $H$ | Finite |

**Compute the first set.** For a seed $x\ge2$ put $s=\lceil\log_4 x\rceil$ and $b=\lfloor s/10^{11}\rfloor$. Run $3s$ steps, then take the first later adaptive visit. Stop if 1 is reached. Require $2^b w\ge x$ at every one of the first $3s$ steps and at the selected visit. Keep the output index. Only finitely many seeds can contribute a given output because $x/2^b$ tends to infinity. A failed guard gives a smaller seed at which to restart. At large scales its bit length falls by a fixed fraction. The [full argument](../research_report/sections/landing_seed.tex) uses the short image estimate from D15.

For example, follow the original indices

$$
 69\to117\to198\to167\to188.
$$

The first two intermediate indices are adaptive but fail the new test. The least witnessing seeds for 69 and 188 are 927 and 495. The first $\mathcal J$ return uses four $F$ steps, or sixteen shortcut steps. To reproduce this example from the repository root, run

    cd research_directions/sparse-descent-2026-12-12
    python3 -B recurrent.py --seed 927 --index 69 --steps 4

**Count uniformly with the second set.** Allow a short period, a long backward path with controlled multipliers, or a shorter history with sustained growth. In an escaping orbit look at the records of $\log_2 x_t-t/K$ among visits to the six classes. If unbounded above they provide the fast histories. Otherwise late actual maxima have enough time to supply long histories. On a cycle take a maximum among these visits. [Report §§75–76](../research_report/sections/landing_uniform.tex) supplies the exact guards, including the reverse additive correction.

These exponent differences are tiny. Their significance is that the single-word counting exponent can be crossed. The estimates give no practical threshold and cannot eliminate a final exceptional point.

## 6.16. Reading the estimates in Tao's lecture

The decimals in [Tao's 2020 slides](https://terrytao.wordpress.com/wp-content/uploads/2020/02/collatz.pdf) answer different questions. For $X$ possible starts, draw one arrow from each start to the first point where its orbit passes below a chosen height. Some arrows may be missing, and many can have the same endpoint.

| Question | Quantity | Example |
|---|---|---|
| How many arrows lead to 1? | Lower bound on starts | Slide 38 gives at least $X^{0.84}$ for large $X$. |
| How low does an arrow go? | Height for almost all starts | Slide 53 uses $n^{0.7925}$. Slides 54–55 allow any growing threshold in logarithmic density. |
| How many different endpoints are there? | Upper bound on distinct values | D15 counts common-time images. D16 counts eligible return values. |

For example, a million starts could share a single endpoint. This would increase the first count and leave the last count at one. The fact that $0.7925<0.94996$ tells us nothing about which estimate is stronger.

[Report §77](../research_report/sections/landing_tao.tex) follows the other leads as well, including the finite verification and cycle clocks, the sign of the additive term, the gap between powers, FRACTRAN and the drift heuristic. On slide 47, $3/4$ is a geometric factor. For a geometric division count $G$ with probability $2^{-j}$ at $j\ge1$, the arithmetic mean of $3/2^G$ is one. An analogous distinction holds in the [landing law](../research_directions/landing-dynamics-2026-12-12/LAW.md).

**Proposition D17 (predecessors of a fixed index).** The classical lower bound gives at least $\Omega(X^{0.84})$ indices below $X$ reaching zero. Under [Mazur's 2026 fixed-target result](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf), every fixed index has a set of predecessors of positive lower natural density.

**Why.** Write $n=2^t m$ with $m$ odd. If $3\mid n$, replace $m$ by $4m+1$. The replacement preserves convergence because $T(4m+1)=4T(m)$. Now multiply by a power of two with exponent less than 18 to enter $S$. At most 36 inputs give the same output and the size increases by a bounded factor. This transfers the historical bound. For the second assertion D10 couples $k$ with $27k+20$ before either can reach a fixed target, with an exceptional fraction tending to zero. The external result then applies to each target separately. A fixed positive lower density depending on the target gives no uniform bound as the target moves.

**How the estimate changes with the target.** [Krasikov and Lagarias, Theorem 2.2](https://arxiv.org/pdf/math/0205002) and the feasible solution used in their Theorem 6.1 yield a separate uniform statement. For every $y\in S$ and $H\ge20\cdot2^{17}y$, at least $c(H/y)^{0.84}$ starts in $S$ reach $y$ without any shortcut value exceeding $H$, with an absolute $c>0$. Choose a nonperiodic target from $4y$ and $2(2y-1)/3$. Both are 2 modulo 3 and reach $y$ in two steps, and at most one can lie on a cycle. Apply their bound at height $H/(5\cdot2^{17})$ and use the same replacement and doubling as above. The [height calculation](../research_directions/related-work-notes-2026-12-12/08-liu.md) gives the details and the scope of the external numerical input. The allowed height exceeds $y$ by a large factor, leaving the smaller-source question open.

**Why this matters for Collatz.** Under that fixed-target result, even one index whose orbit avoided zero would force positive lower density of such indices. Proving that a set of upper natural density one reaches zero would then suffice. Reaching a slowly growing bound leaves this step open.

## 6.17. From a growing height to a sharp time for $F$

Slides 58–62 contain the most useful additional idea. Compare two samples **at their first crossing of a level**. Comparing them after a fixed number of steps would treat early and late crossings differently.

**Theorem D18 (first passage to a slowly growing index).** Suppose $f(k)\to\infty$ and $\log f(k)=o(\log k)$. Write $h_f(k)$ for the first number of jumps until $F^{h_f(k)}(k)\le f(k)$, and $\sigma_f(k)$ for the shortcut time spent. Count any failure as infinite. The limits below hold in logarithmic density. The fraction outside any fixed tolerance tends to zero under weights $1/k$.

$$
 \frac{h_f(k)}{\log_2 k}\longrightarrow 0.634710694\ldots,\qquad
 \frac{\sigma_f(k)}{\log_2 k}\longrightarrow 4.818841679\ldots .
$$

The same conclusions in natural density use the additional [uniform-to-logarithmic comparison of Mazur, Theorem 3.1](https://www.proofatlas.ai/papers/natural-density-log-time-collatz/Mazur_Natural_Density_Collatz_Orbits_in_Logarithmic_Time_v2.pdf#page=5). These are mathematical arguments. We checked the cited statements without replaying the external formalizations.

**Example.** For $f(k)=\log\log k$ the number of bits remaining at the threshold is negligible compared to the original bit length. The same leading time applies to $\log k$ or $\sqrt{\log k}$. A threshold of $\sqrt{k}$ is different. It leaves half the original bits, so the fixed-power estimate gives half the leading time, about $0.31736\log_2 k$ jumps.

**Check the constants.** Half the shortcut inputs are odd in the typical prefix. The resulting drop in bits per shortcut step is $\Delta=1-(\log_2 3)/2$. The first clock constant is $1/(\mu\Delta)$ and the second is $1/\Delta$, where $\mu=262143/34528$ is the mean gap from the return law. The assertion is asymptotic and supplies no numerical cutoff. Substituting a fixed target such as zero is invalid.

**What controls the last part of the descent?** The [fixed-power estimate](../research_directions/landing-dynamics-2026-12-12/TYPICAL.md) already predicts the time to reach $x^b$ for $x=27k+20$ and any fixed $0<b<1$. Letting $b$ depend on $k$ without further work would lose control of the error. Instead use D10 to couple $27k+20$ to a nearby odd-source experiment, then apply [Tao's Proposition 1.11](https://arxiv.org/pdf/1909.03562v7#page=8). A buffer between the odd threshold and the landing threshold accounts for a possible run of halvings. The first-passage distributions at neighboring scales differ by $O((\log X)^{-c})$ at level $X$. When the logarithms of the levels decrease geometrically, the errors sum to a bound controlled by the final level. The remaining time costs at most a constant times the logarithm of the first level in that tail. Taking this level sufficiently low proves D18.

[Report §78](../research_report/sections/landing_tao.tex) gives the proof, including conditioning on unions of classes modulo $2^a3^q$ with $a+q=o(\sqrt{\log z})$ on the stated blocks at scale $z$. The adaptive depth grows faster. In the explicit family of S34, however, D12 and the logarithmic wait for $\mathcal J$ show that all but an exponentially small relative fraction in the depth reach zero or a member of $\mathcal J$ below $k^\epsilon$ for any fixed $\epsilon>0$. The exceptional inputs still need a pointwise proof.

## 6.18. Passage times on thin progressions

Consider the two starts of S34. The congruence on $4k+3$ fixes roughly half of the ternary digits. Even a natural-density-one theorem about unrestricted starts could miss this entire sample. The way forward is to keep the progression as the sample throughout the descent.

**Theorem D19 (polynomial targets on thin progressions).** Take $2^\ell$ consecutive integer parameters $a$, put $x=3^p a+c$ with $p\ge0$ integral, and write $B=\ell+p\log_2 3$. Assume $x\asymp2^B$ and $\ell\ge\eta B$ for a fixed $\eta>0$. Let $\tau$ be the first positive time to 1 or to an element of $S$ at most $B^{10}$. Write $V_\tau$ for the number of visits to $S$ at times 1 through $\tau$. Outside a relative fraction $O(B^{-0.0004})$,

$$
 \tau=B/\Delta+O(\sqrt{B\log B}),\qquad
 V_\tau=B/(\mu\Delta)+O(\sqrt{B\log B}).
$$

**Why use successive records?** If $o_t$ counts odd inputs before time $t$, put $P_t=o_t\log_2 3-t$. An odd step adds $1/2$ to the affine formula. At time $t$ its contribution is $1/2$ times the multiplier of the remaining steps. Thus

$$
 T^t x=2^{P_t}x+\frac12\sum_{0\le i<t,\ T^i x\ {\rm odd}}2^{P_t-P_{i+1}}.
$$

At a new low of $P_t$ every summand before the factor $1/2$ is at most one. The whole correction is at most $t/2$. At such times one can compare the next block of actual parities with formal binary words, keeping the additive errors small enough to count the original parameters. The [proof and error estimates](../research_directions/adjacent-runs-2026-12-12/RECORDS.md) use the rational Subspace Theorem, so the starting scale is ineffective.

**Example from S34.** Write $q=\lceil349d/700\rceil+19$. The two starting progressions have steps $3^{q+3}$ and $3^{q+1}$. Both have about $3^{d-q}$ parameters up to constant factors. Thus $\ell/B\to351/700$ for both, and the theorem applies simultaneously after padding the parameter interval to a power of two. The two estimates alone give no reason for the paths to meet.

The adaptive set has at most $O(M^{19/20})$ members in each interval of length $M$. Once the predicted size falls far enough that this count is small relative to the sample, a second counting argument rules out adaptive visits for a long interval on most trajectories. One strictly decreasing $G$ step then covers at least $351/665-o(1)$ of the predicted total number of ordinary landings, possibly after earlier adaptive steps. The fraction comes from $(351/700)/(19/20)$. The estimate permits exceptional inputs. Arbitrarily slowly growing targets on these thin samples remain open.

## 6.19. Prescribing both clocks in an inverse tree

**Theorem D20 (exact first arrivals).** Choose any positive arithmetic progression and any positive target $y$ prime to 3. For every sufficiently large fixed odd count, every sufficiently late shortcut time occurs as a first arrival at $y$ from the progression. All earlier states can exceed $y$. In particular take $y=1$. A compatible parity prefix can be included by first intersecting with its binary class.

The order of the choices is important. Write the stride as $2^k3^d q$ with $q$ prime to 6. Let $o$ count the odd inputs forced by the initial $k$ bits, and put $s=1+v_3(\operatorname{ord}_q 2)$, using order one at $q=1$. An odd count of $o+r$ suffices for every $r\ge s+q-1$. For $q>1$ a second sufficient threshold on $r$ is $s+\lceil 4\lceil\log_2 q\rceil\ln q\rceil$.

Think of the $r$ odd positions as movable letters. The final one fixes the ternary congruence. Only $s-1$ preceding positions can affect which exponents are compatible with that last position modulo the order of 2 at $q$. The remaining positions can move independently. Switching any one of them from residue 0 to 1 adds a unit modulo $q$. Each switch adds a translate of the reachable set by a generator, enlarging it until full. [Lean proves the sequence lemma](../lean/Collatz/Subset.lean). To turn residues into letters, give the positions increasing representatives. Extra whole periods fit once the time is large enough.

The [counting proof](../research_directions/shifted-runs-2026-12-12/COUNTS.md) gives a polynomial on each time class for all sufficiently late times. The degree is $r$. For $q=1$ the leading term for $t$ additional steps is

$$
 \frac{t^r}{r!\,2\cdot3^{d+o+r-1}}.
$$

Other factors of the modulus can bias this coefficient. For example at exactly two odd inputs and time $3\bmod6$, the relative leading counts for starts modulo 7 reaching 5 are $1,0,1,1,2,0,1$ in residue order. The bias falls exponentially in $r$ for fixed $q$. [Report §82](../research_report/sections/sequence_patterns.tex) gives the Fourier estimate and strict first-passage check. These are written arguments. S47 is the Lean case with one additional odd step and $q=1$.

One can also prescribe any finite list of compatible residue observations at successively lower selected states, ending at 1. Work backwards and require every intermediate class to admit a value prime to 3. Choose the two step counts on each leg in any prescribed congruence classes. The result says how much freedom one has in **choosing** a starting point. It gives no density-one statement for starts below a fixed size.

## 6.20. Changes to the extremal cycle word

**Theorem D21 (separation from the mechanical word).** Let a hypothetical positive cycle have least period $N$ and $O$ odd inputs. Compare its parity sequence with any rotation of the successive differences of $\lceil i O/N\rceil$. If $H$ letters differ and one cyclic interval of length $t$ covers the differences, then along any family with $N\to\infty$,

$$
 H/\sqrt N\longrightarrow\infty,\qquad
 t\ge \frac{N}{2-1/\log_2 3}-o(N).
$$

This means the differing positions must span at least about 73 percent of a long period. It does **not** say that 73 percent of the letters differ.

The basic sequence lemma is that distinct starting values in an interval of $2^\ell$ consecutive integers have different length-$\ell$ parity strings. [Lean proves it and the two-sided estimate](../lean/Collatz/TwoSided.lean). A mechanical sequence has at most $\ell+1$ such strings. Editing $B$ letters introduces at most $B\ell$ more. On long arcs with bounded $B$, this low complexity activates [the finite window](../research_directions/shifted-runs-2026-12-12/WINDOW.md). Such an arc from $x$ has length at most $\log_2 x$ up to a sublinear error. If $H=O(\sqrt N)$ then all bit lengths are $O(\sqrt N)$, and averaging produces a longer arc with bounded $B$.

[The full proof](../research_directions/shifted-runs-2026-12-12/MECHANICAL.md) uses the external logarithm estimate specified there and the earlier Subspace Theorem argument. The threshold is ineffective. A separate elementary calculation for $N=217{,}976{,}794{,}617$ and $O=137{,}528{,}045{,}312$ forces at least 740,726 changes spanning at least 125,406,781,127 cyclic positions. [Report §85](../research_report/sections/record_sequences.tex) separates the finite and asymptotic claims.

## 6.21. Counting distinct odd images

Write $S$ here for the odd-to-odd map. Take the odd integers up
to $X$ coprime to three, apply $S$ exactly $r$ times, count each
output once and divide by $X$. Let $\rho_r$ be the limit as
$X$ grows. How fast does the number of distinct images shrink?

**Theorem D22 (exact odd-image rate).** With $H_2$ denoting binary
entropy in bits, let $p_*=0.6090897679\ldots$ be the solution in
$(1/2,1)$ of $H_2(p_*)=p_*\log_2 3$. Then

$$
 \lim_{r\to\infty}\rho_r^{1/r}
 = 3\,2^{-1/p_*}=0.9613731257\ldots .
$$

The next three steps connect two results in the literature.

1. The least number $F(b)$ of divisions needed for $r$ inverse odd
   steps depends on the terminal class $b\bmod3^r$ if we ignore
   the condition that the ancestor be prime to three. Each word
   admits two of the three next ternary digits with that condition.
   [Alhawarat and Schimmelpfennig](https://doi.org/10.5281/zenodo.24998185)
   therefore give $3\rho_r\ge\sum_b 2^{-F(b)}$.
2. Draw $r$ independent geometric division counts of parameter $p_*$.
   The gate class $b$ determined by these counts has law $Q$.
   We have $\mathbb E_Q F\le r/p_*$ by using the drawn word.
   [Leen's Theorem C](https://doi.org/10.5281/zenodo.23268832)
   gives $H(Q)=r\log_2 3-o(r)$.
3. Apply Jensen's inequality to $2^{-F(b)}/Q(b)$ on the support.
   Then $\log_2(3\rho_r)\ge H(Q)-\mathbb E_Q F$. Taking roots
   reaches the earlier upper bound exactly.

The improvement is at the level of the root. A factor polynomial
in $r$ disappears on taking roots. We also obtain uniform vanishing
relative error for $r\le(p_*-\epsilon)\log_2 X$ for each fixed
$0<\epsilon<p_*$. The previous coefficient was $0.5734159393\ldots$.
[The full calculation](../research_directions/inverse-competition-2026-12-13/ODD_RATE.md) explains the
consequence for the proposed overlap estimate.

## 6.22. Why the least record source usually descends

For $K_k$ from S51, take density in the source first, then let
record depth $k$ grow. This changes the question. Odd count $h$
can vary because the shortcut time $t$ now satisfies $2h-t=k$.

**Theorem D23 (two record rates).** Write $d_k=d(K_k)$.
For every fixed $c>0$ the following roots exist.

| Population | Exponential rate |
|---|---:|
| All least sources of positive outputs | $0.8958590683\ldots$ |
| The same sources with $P^k(n)\ge cn$ | $0.8759303612\ldots$ |

In fact $d_{k+l}\ge d_kd_l$. Among the first population, the time
per record concentrates at $4.5833812787\ldots$ and the output ratio
raised to $1/k$ at the first rate. The fraction outside any fixed
tolerance is exponentially small.

Here is why the two rates differ. At odd proportion $p=h/t$ there
are about $2^{tH_2(p)}$ words on the exponential scale and at most
$3^h$ distinct output classes. The [fixed-count theorem](../research_directions/inverse-competition-2026-12-13/ENTROPY.md)
shows that the smaller exponent really is attained. The first-hit
restriction costs no exponential factor. Concatenate long blocks
of positive balance and append a run of ones longer than one block.
This guarantees a final record despite any overshoot within a block.
The [residue product in Lean](../lean/Collatz/ResidueProduct.lean)
explains how to distinguish the concatenations.

Each output class reached this way contributes $2^{-t}$ in source
density at this length. The base-two exponent per record is

$$
 \frac{\min(H_2(p),p\log_2 3)-1}{2p-1}.
$$

It peaks at $p_*$. But at this proportion the multiplier $3^h/2^t$
shrinks exponentially. A fixed positive minimum ratio requires
asymptotically $p\ge\log_3 2$, moving the maximum to that boundary.
See [the proof and sharper estimates](../research_directions/inverse-competition-2026-12-13/RATE.md).

A least failure would have to satisfy the second test with $c=4/9$
at **all** depths. Even an exact count at every depth need not rule
out a single such integer. The entropy and limit arguments in
D22–D23 are written proofs.

### Counting the same output only once

Return to 39 and 52 from §4.34. The example extends to all $j\ge0$.

$$
 P^3(39+96j)=P^3(52+128j)=99+243j.
$$

The two rows have the following slopes in the index coordinate.

| Shortcut word | Odd inputs | Time | Slope |
|---|---:|---:|---:|
| $01111$ | 4 | 5 | $81/32$ |
| $1100111$ | 5 | 7 | $243/128$ |

Both words give balance three. Spending an extra odd step also
requires an extra even step, multiplying the slope by $3/4$.
Every target in the displayed progression comes from the first
row at a lower cost in starting height. In fact that source is
the least possible by the [growth-word theorem](../research_directions/inverse-competition-2026-12-13/LEAST_GROWTH.md).
With sources at most $X$ the progression contributes $X/96+O(1)$
distinct outputs. Adding another $X/128$ would count the second
row's outputs twice.

This is why the counting proof groups paths by terminal residue
before taking an average. At a finite cutoff, split overlapping
progressions into classes of one common ternary modulus. On each
class use the largest available slope. The intercept affects only
a bounded number of endpoints for that cutoff. A separate bound
on the slowly growing or contracting paths justifies removing
the cutoff.

What happens to 39? It stays least through depth 12, reaching
513, then reaches zero at depth 13. The following example was
checked by kernel reduction in the [Lean project](../lean/README.md).

```lean
import Collatz.Competition
open Collatz Collatz.Record

example : K 12 39 := by decide +kernel
example : orbit step 12 39 = 513 := by decide +kernel
example : orbit step 13 39 = 0 := by decide +kernel
```

The first collision settles the induction step for 52. It takes
a separate computation to settle 39. The missing argument has
to work for every starting integer.

## 6.23. Do optimal prefixes become rarer?

**Theorem D24 (both minima).** Start with the least sources $K_k$
of D23. Keep only those whose every shortcut prefix through the
first record of height $k$ minimizes both time and starting value
among section arrivals at equal balance. Competitors can have
overshot that balance. For the resulting $L_k$ we have

$$
 \lim_{k\to\infty}d(L_k)^{1/k}=0.8958590683\ldots,\qquad
 |L_k\cap[1,X]|=Xd(L_k)+O(3^{(k+\log_2 X)/2}).
$$

So the extra requirements can remove individual sources while
leaving the exponential rate unchanged. To see why, take any
class of endpoints at a fixed length. Choose the winning path
allowing earlier overshoots. Truncate at its own first record.
By prefix closure the truncated path still wins. On sufficiently
large lifts the multiplier gap also excludes every longer rival
from a smaller start. Summing the cost of the truncations gives
the geometric factor $1+3/4+(3/4)^2+\cdots=4$ in the proof.

Add the floor that the path from $4n-1$ never falls below $4n-1$
through the record. Now the density is of order $\eta^k k^{-3/2}$
for $\eta=0.8759303612\ldots$. The matching lower bound here uses
[manuscript 178/v1, Theorem 1](https://rstation.ai/problems/collatz/papers/178/v1).
The [uniform counting proof](../research_directions/optimal-prefixes-2026-12-13/UNIFORM.md)
separates that dependency from the upper bound. These estimates
leave the universal condition of S55 open.

**Proposition D25 (first entries at a fixed charge).** Consider
one nonrepeating shortcut trajectory $x_j$. For any positive
start $z$ that eventually meets it, define its charge by

$$
 \Xi(z)=z\exp\left(\sum_{i\ge0}c(T^i z)\right),\qquad
 c(u)=\begin{cases}\log(1+1/(3u))&u\text{ odd},\\0&u\text{ even}.\end{cases}
$$

A first entry at date $k$ means the first meeting with the set
of trajectory values occurs at $x_k$. For a fixed charge $Y$
and an interval of dates $I$, let $\Delta_I$ be the variation of
the tails $\sum_{j\ge k}c(x_j)$ over $k\in I$. The number of
distinct entry dates in $I$ at this charge is

$$
 O\big((\sqrt{Y}+Y\Delta_I)^p\log(2Y)\big),\qquad
 p=H_2(\log_3 2)-10^{-10}.
$$

The point of fixing the charge is that an arrival using $d$ extra
odd inputs at equal balance must have $Y=(4/3)^d\Xi(x_0)$.
Choose one incoming path per date. Their portions before entry
are disjoint. After removing paths with large corrections, the
remaining starting values lie in one short interval. Apply the
uniform image bound to their union. If the specified trajectory
stays above its start and $d$ is fixed, the count on the whole
trajectory is $O_d(x_0^{p^2}\log(2x_0))$. The constants are
ineffective. See [the localization proof](../research_directions/optimal-prefixes-2026-12-13/ENTRIES.md)
and [the dependence on orbit growth](../research_directions/optimal-prefixes-2026-12-13/DIMENSION.md).
A small upper bound on possible dates does not produce a rival.

## 6.24. How long does a typical orbit avoid marks?

**Proposition D26 (consequence of Inselmann).** For each fixed
$0<\epsilon<1$, almost every $n$ in natural density reaches
$[1,n^\epsilon]$ within $O(\log n)$ shortcut steps with no
marked input before that visit. The marks are those of S59.

Indeed fix the simultaneous approximation of §6.7 with tolerance
$\delta=\epsilon/100$. At an input $x_i>n^\epsilon$ take a block
of $r=\lfloor(\epsilon/2)\log_2 n\rfloor$ steps. This fits both
the mark test and the remaining approximation window. A mark
requires more than $3r/5$ odd inputs. Compared with the geometric
factor $(\sqrt3/2)^r$, this gives an excess factor greater than
$3^{r/10}$. The simultaneous approximation allows at most
$n^{2\delta}$, a contradiction for large $n$.

See [the details](../research_directions/optimal-prefixes-2026-12-13/HYDRA.md). The first small value is
selected by the dynamics. Applying the almost-all theorem again
at that value would need a new distribution argument. This leaves
room for exceptional behavior later on the trajectory.

A further limit on narrowing the search by congruences comes from
[the simultaneous progression argument](../research_directions/optimal-prefixes-2026-12-13/PROGRESSIONS.md).
For fixed $M$, if the time to 1 exceeds $v_2(n)$ plus a constant
depending only on $M$, every residue class modulo $M$ contains
a representative with that same stopping time and size at most
$C(M)n$. Thus even a PR time bound on one entire progression
would transfer to all inputs. The order of visits in S61 and
S62 carries information that a fixed residue class misses.

# 7. Symbolic trajectories, rational generators, and termination certificates

The project's symbolic and ordinal work serves two purposes. It gives exact languages in which a finite trajectory or merger can be certified, and it identifies what a proposed global termination argument would have to prove. These are different achievements. A total constructor may return a coverage gap; a total rational generator may miss a requested integer; an exact ordinal rank may describe a deliberately enlarged call graph rather than a Collatz orbit.

Throughout this chapter $T$ is the shortcut map. Its extension to rationals with odd denominator uses numerator parity after reduction. A finite actual path from a positive integer stays among positive integers. The unrestricted extension to $\mathbb Z_2$ is used only where stated.

## 7.1. Finite words and infinite positive-integer trajectories

Let $w=(w_0,w_1,\ldots)$ be an infinite binary word. For every integer $k\ge1$, its prefix $(w_0,\ldots,w_{k-1})$ has exactly one source residue modulo $2^k$; denote the least nonnegative representative by $r_k\in\{0,\ldots,2^k-1\}$. Compatibility gives

$$
r_{k+1}=r_k\quad\hbox{or}\quad r_k+2^k.
$$

**Theorem R1 — the ordinary-integer realization criterion.** A compatible infinite parity word is the parity sequence of a positive ordinary integer if and only if its least source residues $r_k$ are bounded and eventually stabilize at a positive integer. Existence of positive representatives for every finite prefix does not imply this condition.

**Proof.** The displayed recurrence makes $r_k$ nondecreasing. A bounded nondecreasing integer sequence stabilizes, say at $n$. Every prefix then has source residue $n$, so uniqueness of finite parity coding makes the word the actual parity sequence of $n$. Conversely, if $n>0$ realizes the word, then $r_k=n$ whenever $2^k>n$. Stabilization at zero represents zero, which is excluded. $\square$

The $2$-adic interpretation packages all compatible prefixes into a point, regardless of ordinary size. With odd positions $d_0<d_1<\cdots$,

$$
Q(x)=\sum_{j\ge0}(T^j(x)\bmod2)2^j,
\qquad
\Phi\left(\sum_i2^{d_i}\right)=-\sum_i\frac{2^{d_i}}{3^{i+1}}.
$$

These are inverse isometries on $\mathbb Z_2$, and $Q\circ T$ is binary shift composed with $Q$. The sums converge $2$-adically. A compactness argument produces such a point, not necessarily a positive integer. See [Bernstein–Lagarias, Section 1](https://websites.umich.edu/lagarias/doc/bernstein.pdf) and the project's elementary [background_dyadic.tex](../research_report/sections/background_dyadic.tex).

For example, $P=111100$ acts by $(81x+65)/64$. The first $h$ copies occur exactly when $2^{6h}\mid17x+65$. Each finite condition has infinitely many positive solutions, including solutions in either prescribed ternary annulus by CRT. Infinite repetition would require $17x+65=0$, selecting $x=-65/17$. This is not a positive integer. Conversely, appending an exit changes the problem: exclusion of infinite repetition does not establish convergence after that exit.

A finite residual cover can prove all positive inputs covered. It is also legitimate to leave infinite branches and prove that none satisfies R1. One must prove that exclusion for **every** unresolved branch. A finite automaton with branching generally admits nonperiodic paths; finding a cycle in it does not classify all paths or prove integer realizability.

## 7.2. Rational codes and eventual periodicity

An element of $\mathbb Z_2$ is rational with odd denominator exactly when its binary expansion is eventually periodic. Conjugacy therefore gives

$$
Q(x)\in\mathbb Q\cap\mathbb Z_2
\quad\Longleftrightarrow\quad
(T^j(x))_{j\ge0}\text{ is eventually periodic}.
$$

The converse assertion “rational seed $x$ implies rational code $Q(x)$” is not established in general. It is the classical periodicity problem, and even eventual periodicity of every positive integer orbit would still require exclusion of nontrivial positive cycles.

For positive integers there is a sharper exact criterion:

$$
T^t(n)=1\text{ for some }t
\quad\Longleftrightarrow\quad
3Q(n)\in\mathbb Z
\quad\Longleftrightarrow\quad
Q(n)\text{ has reduced denominator }3.
\tag{7.1}
$$

Here $\mathbb Z$ means ordinary integers. Membership in $\mathbb Z_2$ is automatic and gives no conclusion.

To check (7.1), the orbit of $1$ has code $-1/3$. A finite prefix followed by that orbit gives $Q(n)=P-2^t/3$, with denominator exactly three. Conversely, shifting a code $a/3$ updates its integer numerator to $a/2$ if even and $(a-3)/2$ if odd. Every numerator eventually enters $\{-3,-2,-1,0\}$, whose inverse-conjugacy images are $\{-1,2,1,0\}$. A positive integer orbit cannot enter $-1$ or $0$, so it reaches $1$. This proof also makes the denominator condition effective once an ordinary rational code has been supplied; it does not calculate that code for an arbitrary starting integer.

### A factor-complexity interface

Let $p_w(n)$ count the distinct length-$n$ factors in a parity word. The report proves the following rational-height restriction.

**Theorem R2 — complexity required of a nonperiodic rational seed.** If the seed of a non-eventually-periodic parity word is $A/B$, with $B>0$ odd, then

$$
p_w(n)>\frac{n-\log_2(|A|+B)}{\log_2(3/2)},\qquad
\liminf_{n\to\infty}\frac{p_w(n)}n\ge\frac{\log2}{\log(3/2)}.
\tag{7.2}
$$

**Proof.** An eventually periodic word $UV^\infty$, with $|U|=u$, $|V|=p$, has rational seed $Z/D$ with $\max(|Z|,|D|)<3^{u+p}$. If it agrees with $A/B$ through $q$ parity bits, isometry gives $2^q\mid AD-BZ$ in the ordinary integer sense. Unless the seeds agree, therefore

$$
2^q<(|A|+B)3^{u+p}.
$$

Among factors starting at $0,\ldots,p_w(n)$ two coincide at $i<j\le p_w(n)$. Repeating the block between them gives agreement for $j+n$ bits, including when the factors overlap. Equality of seeds would make the whole word eventually periodic, contrary to the hypothesis. Thus $2^{j+n}<(|A|+B)3^j$, which yields (7.2). $\square$

In particular, a Sturmian word, with complexity $n+1$, cannot have a rational seed. The report also converts an appropriately low-complexity **actual finite Mersenne tail** into descent. That statement retains a genuine periodic equality alternative and a separate bound on possible positive cycles. It does not prove that arbitrary bad tails have low complexity. Chapter 5 develops the rational-height, substitution and Padé interfaces; the complete source is [rational_tails.tex](../research_report/sections/rational_tails.tex).

## 7.3. A total rational generator is not a total inverse solver

Let $\mathcal B=\{b>0:3\nmid b\}$ and define

$$
G(1)=1,\qquad
G(b)=2G(b/2)\quad(b\text{ even}),
$$

$$
G(b)=\frac{2G((b+3)/2)-1}{3}\quad(b>1\text{ odd}).
\tag{7.3}
$$

**Theorem R3 — exact generator soundness and coverage equivalence.** The recursion defines a total $G:\mathcal B\to\mathbb Z[1/3]$. Every output follows a finite actual rational trajectory to one. A positive integer $n$ occurs as an output if and only if its Collatz orbit reaches one.

**Proof.** Both child indices lie in $\mathcal B$ and are smaller: an odd index other than one is at least five. Ordinary induction on $b$ proves totality. If $y=u/v$ with odd $v$, the constructors $2y$ and $(2y-1)/3$ have respectively even and odd reduced numerators, and their legitimate $T$-steps return $y$. This gives the finite trajectory to one.

Conversely, take a supplied positive integer trajectory ending at its first visit to one. Assign index one there and reconstruct backwards: an even predecessor gets index $2b$, and an odd predecessor gets index $2b-3$. In the latter case the child value exceeds two, excluding child indices one and two; hence the new index is positive. Both constructions preserve nondivisibility by three and satisfy (7.3). This constructs an index for every already terminating integer. $\square$

For example, the decreasing index path $23,13,8,4,2,1$ generates $3,5,8,4,2,1$. Outputs can also be nonintegral or negative. In fact $G(b)=\Phi(-b/3)$, so $G$ is injective. The unique index of a terminating positive integer is $-3Q(n)$. Finding such an index for **every** requested $n$ remains equivalent to Collatz; enumerating indices only semidecides membership in the terminating basin.

The report quantifies the enumeration cost. Exact depth-$h$ index levels, for $h\ge2$, contain $2^{h-2}$ elements, whereas their integer outputs are sparse. An independently checked depth-eight inverse table gives

$$
\#\{b\le B:G(b)\in\mathbb Z\}<3B^{\log_2(26)/8}.
$$

A stronger asymptotic benchmark follows from published inverse-tree counts. These restrict exhaustive index cutoffs, not every targeted inversion algorithm. See [rational_coverage.tex](../research_report/sections/rational_coverage.tex) and [the inverse-tree literature audit](../research_directions/tree-approximation-plan/LITERATURE.md).

**Theorem R4 — denominator clearing has an independent natural rank.** Every positive element of $\mathbb Z[1/3]$ reaches a positive integer under rational $T$.

**Proof.** Represent it by $(a,m)$ meaning $a/3^m$, without requiring lowest terms. While $m>0$, the representation updates are

$$
(a,m)\mapsto(a/2,m)\quad(a\text{ even}),\qquad
(a,m)\mapsto((a+3^{m-1})/2,m-1)\quad(a\text{ odd}).
$$

The positive integer $W=a+3^m$ strictly decreases: the even drop is $a/2$, and the odd new rank equals $W/2$. Thus the stage reaches $m=0$. $\square$

This proves only denominator clearing. It leaves the ensuing integer orbit. Extending the claim to every odd denominator would be false: $1/5,4/5,2/5$ is a rational cycle.

### Finite tree approximants

Fix a positive integer $N$. For each integer $k\ge1$, let $P_k(N)$ denote the integer encoded by the first $k$ actual parity bits of $N$, using the parity-coding convention of this section, and define

$$
b_k(N)=\min\{b\in\mathbb Z_{>0}:3\nmid b,\ b\equiv-3P_k(N)\pmod{2^k}\},\qquad
g_k(N)=G(b_k(N)).
$$

These are computable from finite data whether or not $N$ is known to terminate. The admissible index sets are nested, so $b_k$ is nondecreasing. Isometry gives $g_k\equiv N\pmod{2^k}$. A bounded sequence $b_k$ stabilizes and forces $N=G(b)$; conversely a generator index of $N$ bounds every $b_k$. Hence

$$
\sup_k b_k(N)<\infty\quad\Longleftrightarrow\quad N\text{ reaches }1.
$$

These are best approximants for the chosen index order, not necessarily for ordinary rational height. Their terminal anchors are among $1,2,4$. Once $2^k\ge N$, integrality of $g_k$ is already equivalent to reaching one by time $k$. The approximation construction therefore calibrates the missing coverage question rather than weakening it. See [TREE_APPROXIMATION.md](../research_directions/tree-approximation-plan/TREE_APPROXIMATION.md).

## 7.4. Expanding blocks can have exact countdowns

For a nonempty word $P$, suppose

$$
F_P(n)=\frac{An+\beta}{d},\qquad A=3^s>d=2^k,
\qquad E_P(n)=(A-d)n+\beta.
$$

**Theorem R5 — exact local countdown and common-center switching.** The number of consecutive complete actual copies of $P$ from a positive input is

$$
\left\lfloor\frac{v_2(E_P(n))}{k}\right\rfloor.
$$

More generally, any dictionary of expanding blocks sharing a common affine fixed point has a common natural-valued countdown; arbitrary compatible switching among its blocks takes at most its initial value in shortcut steps.

**Proof.** The parity cylinder is exactly $d\mid An+\beta$, equivalently $d\mid E_P(n)$. Direct substitution gives

$$
E_P(F_P(n))=\frac A dE_P(n),
$$

so each compatible copy lowers its valuation by exactly $k$. This proves the exact count. For two blocks write $\delta_P=A_P-d_P$. Sharing a fixed point means $\delta_P\beta_Q-\delta_Q\beta_P=0$, hence $\delta_PE_Q=\delta_QE_P$. The deltas are odd, so the defect valuations agree. Every applied block lowers this common value by its positive length. $\square$

The conclusion is exhaustion of that dictionary, not arrival at one. For example, the common-center dictionary $\{1,11,111\}$ can consume an initial odd run and stop at $3^h-1$, much larger than its start $2^h-1$.

Changing centers is the obstruction. Put $K_{PQ}=\delta_P\beta_Q-\delta_Q\beta_P$. Then

$$
\delta_PE_Q(n)=\delta_QE_P(n)+K_{PQ}.
$$

Off the equality $v_2(E_P(n))=v_2(K_{PQ})$, the new valuation is their minimum. At equality, cancellation can reset it arbitrarily high. For prefix-free block dictionaries every maximal switch to a different block can occur only at such a resonance. The incoming complete valuation vector can be fixed while the outgoing countdown grows without bound.

There are even exact feature collisions. For the dictionary $[110,101,011,111]$,

$$
4331\xrightarrow{110}4873\xrightarrow{101}5483
$$

has valuation vector $(4,1,0,2)$ at both endpoints, both with bit length 13 and residue 43 modulo 64. A function of those features cannot strictly decrease along the entire segment, whatever ordinal values it takes. Sources: [switching_barriers](../collatz_ordinal/switching_barriers/REPORT.md) and [switching_geometry](../collatz_ordinal/switching_geometry/RESULTS.md).

## 7.5. Two broad barriers to simple one-step ranks

**Theorem R6 — finite polynomial-valuation features cannot rank every step.** Fix finitely many nonzero integer polynomials and a dyadic modulus. There are $1<n<m$ joined by a nonempty actual shortcut segment avoiding one, with the same bit length, the same residue modulo that modulus, and equal $2$-adic valuations of every listed polynomial at the two endpoints. All those polynomial values are nonzero. Therefore no function of those features strictly decreases on every nonterminal shortcut step, even into an arbitrary well-order.

**Proof outline of the inherited constructive theorem.** Take expanding blocks $1^h0^{k_h-h}$, where $k_h=\lfloor h\log_2 3\rfloor$. Their slopes lie between one and two and their rational fixed points are distinct. Choose a fixed point at which none of the finitely many polynomials vanishes; only the total polynomial degree bounds the excluded choices. Force the source sufficiently close to this point modulo a large power of two. Polynomial valuations then equal their nonzero fixed-point numerator valuations at both endpoints. The same congruence preserves the prescribed residue. Finally choose a sufficiently large member of that congruence class near the bottom of a dyadic size interval; slope less than two ensures that both endpoints have the same bit length. This is a finite effective construction, not an assumption about a hypothetical trajectory. Full bounds and proof are in [rewriting_barriers.tex](../research_report/sections/rewriting_barriers.tex).

This excludes a fixed feature language for strict one-step descent. It leaves history, the original target, unbounded families of counters, and selected checkpoints available.

**Theorem R7 — a finite residue-dependent tuple of rational functions cannot rank every step.** Fix a modulus $M$ and a finite tuple of real rational functions on each residue class modulo $M$. The resulting tuple cannot strictly decrease lexicographically on every nonterminal shortcut step. The same holds for the fully accelerated odd map.

**Proof.** Put $L=2M=2^e q$, with $q$ odd and $e\ge1$. Arbitrarily large pairs

$$
n_+=2Lt-1,\qquad m_+=3Lt-1
$$

are odd, both $-1\pmod M$, and joined by one increasing step of either map.

For a decreasing path choose $a=e$ and $b$ such that $2^b\equiv1\pmod q$ and $2^{a+b}>3^a$. CRT gives arbitrarily large positive odd $u$ with

$$
u\equiv0\pmod q,\qquad3^a u\equiv1-2^b\pmod{2^{b+e}}.
$$

Then $n_-=2^a u-1$ and $m_-=(3^a u-1)/2^b$ are both odd and $-1\pmod M$. The exact word is $1^a0^b$, and $m_-<n_-$ for sufficiently large $u$. The whole path stays above one; for the accelerated odd map it takes $a$ steps.

A nonconstant rational function is eventually strictly monotone, since its derivative has fixed sign beyond finitely many roots and poles. On residue $-1$, take the first nonconstant coordinate. If increasing, the expanding pair contradicts strict lexicographic decrease; if decreasing, the contracting path does. Earlier coordinates are constant at both endpoints. If all coordinates are constant, either pair gives equal endpoint tuples. $\square$

The functions need not take ordinal values for this obstruction: even ordinary lexicographic numerical decrease is impossible. The result does not exclude more complicated ranks or ranks restricted to a suitable guarded checkpoint system. See [rational_rank_obstruction.tex](../research_report/sections/rational_rank_obstruction.tex).

## 7.6. Mixed-base rewriting: exact semantics and the surviving obligation

The mixed-base encoding uses symbols representing $f(x)=2x$, $t(x)=2x+1$, and $j(x)=3x+j$ for $j=0,1,2$, applied from the seed one. Administrative rules change the representation without changing the decoded integer. The terminal rules $fR\to R$ and $tR\to2R$ implement the even and odd shortcut branches. This is an exact termination reformulation developed from [Yolcu–Aaronson–Heule](https://arxiv.org/pdf/2105.14697), not a new arithmetic termination theorem.

The report constructs an exact administrative normalization cost $A(w)$: sum the binary lengths of the decoded prefixes before ternary symbols. Administrative steps lower it by one. Adding $v_2(N(w))$ also handles the even dynamic rule. The odd rule can increase this cost; its increase is explicitly computed rather than hidden in the encoding.

An administrative-invariant rank factors through the decoded integer, because every word normalizes to the same canonical binary representation. More generally, any well-ordered rank weakly decreasing on administrative steps and strictly decreasing on dynamic steps restricts, on canonical words, to a rank $\rho(Tn)<\rho(n)$. Conversely, an arithmetic rank $\rho$ lifts to

$$
\omega\cdot\rho(N(w))+A(w),
$$

where finite normalization work is subordinate to the arithmetic decrease. This identifies the missing obligation precisely. Introducing representation changes does not remove the need to control the actual dynamic step. The exact administrative-cost theorem and feature barriers are ordinary proofs with executable checks in [rewriting_barriers.tex](../research_report/sections/rewriting_barriers.tex).

## 7.7. Certificate hierarchies: termination with an explicit gap outcome

The historical selectors are total procedures returning one of: terminal input, a checked first-descent certificate, or an explicit gap. Their independently total and sound base already certifies every even input above one, and every input congruent to one modulo four. It also contains the recorded odd-run, pumped, phase-pullback and fixed suffix families. The frozen base catalog matters: silently adding a later family would invalidate claims about minimum successful tiers. The theorem below uses its independent totality, soundness and even-input coverage; the strict-tier examples additionally use its exact frozen contents.

At a higher tier, retain the original target $N$. Extract one actual maximal odd run and following even run. If it has not crossed $N$, request a lower-tier certificate at its endpoint $y\ge N$. Replay that **supplied finite word**, clipping at the first crossing of $N$. If it does not close the target, its endpoint satisfies $N\le z<y$, so the drain continues from a smaller checkpoint. The target does not change to $y$.

**Theorem R8 — independent totality and witness-relative completeness.** Every fixed-tier selector in this hierarchy terminates. Successful outputs are sound original-target descent certificates. If an input has a descent witness of at most $t$ shortcut steps, some tier at most $t$ succeeds. Consequently the union of tier acceptance sets is exactly the first-descent set.

**Proof.** Induct on the tier. All lower-tier calls terminate; each same-tier drain continuation decreases the positive checkpoint, and every replay has a supplied finite length. This proves totality, even when a gap is returned. Actual word composition and comparison with the retained target prove soundness.

For completeness, induct on the available witness length. The initial phase either crosses the target, or consumes a positive part of the known witness and leaves a shorter descent witness from its endpoint. The induction hypothesis supplies a lower-tier source. That source follows the same deterministic orbit: if it spans the original crossing, clipping detects it; otherwise the remaining known witness becomes shorter. No lower-tier gap can occur along this finite construction, and the independently terminating drain closes the target. $\square$

The union equality does not make an increasing-tier search total: a universal successful tier bound is still missing. The frozen hierarchy has strict finite tiers, witnessed by explicitly terminating cylinders beginning $(110)^t1^h0(10)^{2h}$ with the source's stated bounds on $h$. Strictness says each finite tier misses some **terminating** inputs, not that one input misses all tiers. See [selectors.tex](../research_report/sections/selectors.tex).

### What the ordinal call ranks measure

For resolver states $R_r(n)$ and drain states $D_{r+1}(N,y)$, the abstraction permits lower-tier calls and continuation to smaller $y$. If setup may reset to **any** positive $y$, its intrinsic ranks are

$$
\rho(R_r(n))=\omega r,\qquad \rho(D_{r+1}(N,y))=\omega r+y,
$$

with global height $\omega^2$. Unbounded branching at a reset causes the limit ordinal. With the setup restriction $y\le N^2$, exact natural ranks instead are

$$
H(R_0(n))=0,\quad H(R_r(n))=n^{2^r}+2r-1\ (r\ge1),
\quad H(D_{r+1}(N,y))=y^{2^r}+2r.
$$

Every edge decreases the displayed rank, and choosing maximal resets and unit continuations attains these path lengths. The actual maximal odd/even phase endpoint was subsequently proved to satisfy $0<y<n^2$. Thus its dependency interface fits the natural-ranked abstraction. This is not a bound on Collatz stopping time or a guarantee of selector acceptance.

Likewise, on the already terminating stopped Collatz basin, intrinsic rank is the finite first-hit time and global height is $\omega$. Artificial finite multiset copying can produce an $\omega^\omega$ choice root; this measures the added copying relation. It is not a proof-theoretic lower bound for Collatz. Sources: [call_ranks.tex](../research_report/sections/call_ranks.tex), [ordinal_calibration.tex](../research_report/sections/ordinal_calibration.tex), and [formal cycle 10](../collatz_ordinal/formal_cycle10/FORMAL_RESULTS_CYCLE10.md).

## 7.8. The complete guarded resolver theorem

Chapter 4 gives the sufficient-set merger contract. The general termination implication must also account for transitions that merely refine a description.

**Theorem R9 — complete guarded resolution with weak and strict progress.** Consider a state system for certificate construction. Assume:

1. Initial states represent every source in the claimed domain, including every retained parameter value.
2. Every reachable nonterminal state has an applicable successor. All allowed successors preserve the original proof obligation. Any unresolved alternatives remain part of the successor's obligation.
3. Every terminal state has a valid certificate, and every transition has a proved transport rule taking a successor certificate back to its predecessor's obligation.
4. A rank into a well-order weakly decreases on every transition and strictly decreases on designated progress transitions.
5. The subsystem of nonprogress transitions has no infinite path from a reachable state.

Here a transition is unary at the level of proof obligations: a certificate for the whole successor obligation proves the whole predecessor obligation. If a state represents a union of residue classes, choosing one class does not satisfy this hypothesis. A finite exhaustive case split may be encoded by a successor that retains the conjunction of all child obligations. Alternatively it needs a separate well-founded proof-tree argument discharging every child; a single path does not prove the union.

Then every initial source has a finite valid certificate.

**Proof.** Follow applicable transitions from an initial state, using the resolver's policy. A finite execution cannot stop at a nonterminal state by assumption 2. If it were infinite, assumption 5 implies infinitely many progress transitions: otherwise the tail after the last one would be an infinite nonprogress path. Along the progress subsequence, weak decreases between strict decreases produce an infinite strictly descending sequence in the well-order, which is impossible. The path therefore ends at a terminal state. Its certificate transports backwards along the finite path by assumption 3, proving the original obligation. Assumption 1 gives the claimed domain-wide conclusion. $\square$

It is not enough to orient some transitions strictly and the others weakly. An infinite weak-only loop defeats termination. It is not enough to terminate while returning a gap, either. For the Collatz application, leaves must reach a proved convergent base or supply a genuinely smaller obligation inside the justified induction domain. A formal affine identity without its parity, integrality, positivity, target-membership and size guards is not such a leaf.

The source-preserving state should retain the original input, current endpoint, accumulated words, candidate target and exact guards. Parameters such as $64^h$ and $81^h$ cannot be replaced by unrelated variables in an arithmetic solver. A uniform macro transition needs a proved identity and an induction preserving those relations. The current repository supplies the fixed-word compiler and several guarded components; it has not constructed a complete resolver for every source in the residual annulus, let alone all sufficient-set members. See [DRIFT_AND_CERTIFICATE_METHODS.md](../research_directions/sequence-existence-literature-2026-12-08/DRIFT_AND_CERTIFICATE_METHODS.md).

## 7.9. What has been checked, and what remains a theorem obligation

The project has several distinct verification layers:

| Layer | Established role | Boundary |
|---|---|---|
| Ordinary mathematical proofs | Infinite-family certificates, local countdowns, rank obstructions, generator image and density theorems | Each theorem retains its stated hypotheses and coverage domain |
| Exact executable checkers | Replay words, check integer identities, guards, finite tables and stored certificates | Finite success does not establish an unproved universal coverage claim |
| Internal Lean developments | First-descent/termination equivalences, basin and checkpoint interfaces, affine transport, call ranks, actual phase guards and quadratic reset bounds | These implications do not discharge universal first descent or selector success |
| Receipts, hashes and build logs | Identify files, versions, execution results and preservation scope | A receipt is provenance, not a mathematical proof |

The historical internal Lean work is carried out in the set-coded universe of the pinned `jech-formal` development, with explicit `[ConLeche.SetTheory V]` hypotheses and its documented bootstrap assumptions. The audit records report no added `sorry` or new axioms in those modules; the usual reported kernel dependencies include `propext`, `Classical.choice`, and `Quot.sound`. The representation audit is not a consistency or conservativity theorem for the ambient set theory. The phase interface does not implement every concrete selector choice, clipping policy or coverage decision. See the initial [FORMAL_RESULTS.md](../collatz_ordinal/formal/FORMAL_RESULTS.md), subsequent cycle reports, and their individual receipts.

The independent [Lean 4.37 project](../lean/README.md) uses natural numbers in the standard library. It proves the bounded first-hit search, cycle sufficiency and the executable first-return correspondence of S30. The rank decreases up to the next stop. It can grow again after a return, so the search does not prove global termination.

The next symbolic research milestone is consequently specific: exhibit a complete residual transition system and prove either its well-founded progress under R9, or that every unresolved infinite branch fails ordinary positive-integer realization under R1. Existing one-block countdowns, low-complexity exclusions and finite language decisions are useful components. A new argument must connect them to all actual surviving sources and account for changes of block, counter resets and target transport.

## 7.10. When a longer window cannot help

A tempting Cantor normal form assigns powers of $\omega$ to digit patterns and uses their counts as coefficients. Longer windows retain more order. Could some fixed length suffice?

**Theorem R10 (equal profiles across growth).** Fix a radix, a maximum window length $k$, a modulus and finitely many nonzero polynomial valuation tests over the relevant $\mathbb Q_p$. There are arbitrarily large pairs $n<m$ on one forward shortcut segment with identical counts of every digit substring of length at most $k$, identical first and last $k$ digits, length, residue and all the tested valuations. Separate pairs work across **a single genuine landing**, either in the section or directly on the index $F$. Any fixed number of landings works as well.

For a small binary example, the 19 steps

$$
 2^{21}+2^{12}+127\quad\longrightarrow\quad 2^{21}+2^{15}+127
$$

move an isolated one by three places. The short windows see a one and its surrounding zeros, but lose its position. [Lean checks](../lean/Collatz/WindowRank.lean) all counts through length seven in ordinary binary and six when the left marker replaces the leading one. The segment dips to 1,420,031, so this example on its own only excludes cutoffs up to that value.

### The reusable argument

Compare multiplication by $A=2^t$ and $B=3^o$. Track both carries as the input digits are read. Recording the last $k-1$ digits turns each edge into a difference of window counts. Summed over all edges the difference is zero. A closed walk of difference $v$ can be subtracted from sufficiently many copies of the whole graph. An Euler circuit of the remainder has difference $-v$. Thus digit blocks can **cancel** one another.

The harder part is showing that the needed correction lies in this group. [Report §83](../research_report/sections/sequence_patterns.tex) uses coprime carry grids to show that every required difference is available. High digits set the common length and prefix, low digits enforce the trajectory, and a separated middle block cancels the count mismatch. The [full construction](../research_directions/shifted-runs-2026-12-12/WINDOW_RANK.md) gives at least $b^N/N^C$ examples at each sufficiently large length $N$ in base $b$, for a constant $C$ depending on the tests. Grouping digits gives simultaneous examples for binary, octal and hexadecimal.

No choice of ordinal codomain can distinguish identical profiles. [`WindowRank.obstruction`](../lean/Collatz/WindowRank.lean) proves this for any well-founded relation. The all-window construction is a written proof. It leaves open representations that retain the order of distant blocks, grow the window with the integer, or combine multiplicatively independent radices. It also leaves open a decrease at suitably chosen variable times.

## 7.11. What termination of a return search gives

The [general sparse theorem](../lean/Collatz/Sparse.lean) supplies an executable return for each index, including any index on a hypothetical nontrivial cycle. The rank or time bound used by one call can increase again on the following call. In particular S34 exhibits arbitrarily long increasing runs. The [modified map](../lean/Collatz/Modification.lean) has a different termination argument. From every start above 1 an actual value drops below the start within the allowed budget. Iterating this descent proves convergence for that modified map.

# 8. The project record: families, experiments, and verification

## 8.1. Which version contains which mathematics?

This chapter connects the tutorial to the older research files. It explains what each program contributed, why later programs changed direction, and which qualifications must travel with a result when it is reused. The uniform historical statements below are **inherited theorems proved in their cited sources**. The experimental results are inherited recorded checks. Preparing this guide does not rerun those experiments or independently recheck every inherited proof.

The [report](../research_report/collatz_ordinal_report.pdf) now has 609 pages. Its [manifest](../research_report/source_manifest.json) identifies 1,509 source files. [Report history](../research_report/history/) retains earlier validation records. The guide indexes that report at its own publication checkpoint in [PUBLICATION.md](PUBLICATION.md). Chapter 11 lists all statement environments in the compiled input graph.

Part VIII incorporates the intervening recursive constructor, six annulus calibrations, fixed-word compiler and the later obstruction, coalescence, direct descent and individual-source results. The earlier parts retain the mathematical development that motivated those questions.

Part IX begins with the [landing map](../research_directions/landing-dynamics-2026-12-12/README.md), then develops the [index restrictions](../research_directions/index-restrictions-2026-12-12/README.md) and [general sparse theorem](../research_directions/sparse-formalization-2026-12-12/README.md). The [new research](../research_directions/sparse-descent-2026-12-12/README.md) gives pointwise comparison families and a strict power saving for a recurrent subset. The [lecture comparison and first-passage theorem](../research_report/sections/landing_tao.tex) give a time estimate for reaching small indices. The full set of eligible sources has no known descent proof.

Part XIV separates the cost of individual jumps from the number of times a finite tuple fails to decrease. S59–S62 concern the marked return and sparse tests. D26 applies the simultaneous trajectory estimate of Inselmann. See the [formal inventory](../lean/README.md#finite-tuples-and-sparse-tests) for the scope of [12 checks on excursions](../lean/excursion_verification.txt) and [28 on finite tuples and selection](../lean/thin_verification.txt). The interpretation in terms of primitive recursion is a written argument.

Part XIII measures the time until one fixed source loses a comparison. S55 handles arbitrary cycle laps. S56 shows how far such paths can persist even on sparse inputs. S57 and S58 explain why a late merger can require many parity changes. D24 and D25 measure survival and first entries. The [new Lean inventory](../lean/README.md#optimal-prefixes) and [20 axiom checks](../lean/optimum_verification.txt) distinguish the sufficient implication, signed parametrization and binary lifting from the written results.

Part XII asks what it takes for one fixed start to remain [the least source](../research_directions/inverse-competition-2026-12-13/README.md). S52 improves the uniform deficit from 17 to one. S53 shows how an initial run can protect any finite pattern. D22 and D23 determine exact rates for two clocks. The [21-declaration receipt](../lean/competition_verification.txt) covers the arithmetic and logical statements listed in the [Lean inventory](../lean/README.md#inverse-competition). The [entropy proof](../research_directions/inverse-competition-2026-12-13/ENTROPY.md) and density limits are written arguments.

Part XI uses four earlier results in new ways. The binary expansion words now have [terminating witnesses](../research_directions/shifted-runs-2026-12-12/PASSAGE.md). The block-swap technique controls [two exact step counts](../research_directions/shifted-runs-2026-12-12/COUNTS.md). The rewrite witnesses through length five become an [all-window obstruction](../research_directions/shifted-runs-2026-12-12/WINDOW_RANK.md). The two canonical predecessors lead to a [uniform deficit bound](../research_directions/shifted-runs-2026-12-12/STRIP.md). See [the Lean inventory](../lean/README.md#sequences-and-record-predecessors) for the formal scope.

Part X keeps the [landing and record clocks](../research_directions/shifted-runs-2026-12-12/CLOCKS.md) distinct and uses a separate induction for [all starts through $2^{22}$](../lean/Collatz/PrefixMerge.lean). The [matched timings](../research_directions/certified-prefix-2026-12-12/COST.md) explain the different roles of kernel reduction, compiled execution and parallel work.

Most earlier sources use $C$ for the shortcut map called $T$ in this guide. Their historical selectors $S_r$ are tiers of a certificate hierarchy; they are unrelated to the sufficient set $S=\{20\bmod27\}$. Always check these conventions before transferring a formula. The guide's [baseline source manifest](source_manifest.json) and accompanying catalogues provide file-level recovery; this chapter supplies the mathematical connections.

## 8.2. From a checked parity word to a hierarchy of certificates

The initial arithmetic program made a finite descent claim independently checkable. For a chronological parity word of length $K$ with $o$ odd steps, it reconstructs

$$
T_w(n)=\frac{3^o n+B_w}{2^K},
$$

its unique dyadic source residue, and the least eligible representative of the asserted source class. If $\Delta=2^K-3^o>0$, the exact strict descent cutoff is

$$
n\ge\max\left(2,\left\lfloor B_w/\Delta\right\rfloor+1\right).
$$

The checker verifies the word and cutoff rather than trusting a claimed endpoint. Its pointwise completeness says that an input has such a finite certificate exactly when it has finite first descent. This is a useful representation theorem: it does not supply the certificate for every input. The initial source records checks of starts through 100,000 and all parity words through length ten, alongside uniform families with arbitrarily long initial odd runs. See [arithmetic/RESULTS.md](../collatz_ordinal/arithmetic/RESULTS.md).

The next advance was composition while retaining the **original** target. Starting from 7, the four-step checkpoint is 13. The local descent $13\to20\to10$ still leaves the orbit above 7; another halving reaches 5. This small example explains a pervasive design rule: a later block's success relative to its own entry is not yet success for the original source. The [transport theorem](../collatz_ordinal/transport/RESULTS.md) composes ordered affine offsets and proves the final inequality against the retained input. It also gives independently bounded families $1^h01,0^q$ for every $h\ge2$, and pumped words beginning with repeated $110$ blocks.

Every finite parity prefix has some certified descending extension obtained by appending sufficiently many zeros. That theorem is existential over refinements of a residue class. It cannot append zeros to the already determined future of one fixed integer. This distinction anticipates the later source-preservation requirement.

The [switching families](../collatz_ordinal/switching_families/RESULTS.md) pull actual maximal phases back into known tails. The [repeated-transfer hierarchy](../collatz_ordinal/repeated_transfer/RESULTS.md) and [recursive dependency analysis](../collatz_ordinal/recursive_dependencies/REPORT.md) then allow a lower-tier source certificate to resolve a later checkpoint, repeatedly draining it while the original anchor remains fixed. Each selector is independently total and may return an explicit gap. Across all tiers, acceptance characterizes finite first descent; no bound guaranteeing a successful tier for every input follows.

The [adaptive families](../collatz_ordinal/adaptive_families/RESULTS.md) give arbitrary finite lists of expanding phases and exact minimum tiers on named classes. The [sharpened result](../collatz_ordinal/sharpened_families/RESULTS.md) lowers an earlier terminal-phase requirement from $h\ge59$ to $h\ge3$, sharp for that exact-tier statement. These are substantive infinite-family results. A minimum-tier theorem concerns the frozen hierarchy being studied, not an intrinsic lower bound on every possible Collatz proof.

## 8.3. What the grammar bounds bound

The grammar program turns a restricted family of parity words into a complete finite recognizer for that family. Write

$$
P_a=1^a0\quad(a\ge2),\qquad T_q=(10)^q\quad(q\ge1).
$$

A $P_a$ phase expands; an alternating tail $T_q$ contracts while its guarded input remains above one. A burst consists of a nonempty list of expanding phases followed by such a tail. When the tail fails to cross the original target, a richer grammar can admit another burst or an intervening even connector.

The source proofs derive the following strict upper bounds on **successful executed-word length** $K$, where $B=\operatorname{bitlength}(n)$ is always the original input's bit length:

| Guarded language | Bound on $K$ |
|---|---:|
| Terminal ladders $(\prod_{i=1}^tP_{a_i})P_hT_q$, with $h\ge3$, $q\ge4$ | $K<6B$ |
| One generic burst | $K<6B$ |
| At most two generic bursts | $K<14B$ |
| At most a specified $R$ bursts | $K<18((4/3)^R-1)B$ |
| At most two bursts, with one optional maximal even connector of length $1\le b\le B$ | $K<39B$ |
| The same connector language allowing a bare second alternating tail above one | $K<39B$ |

The exact source assignments are [terminal ladders](../collatz_ordinal/terminal_ladders/REPORT.md), [two bursts](../collatz_ordinal/two_burst/REPORT.md), [multiple bursts](../collatz_ordinal/multi_burst/REPORT.md), [even connectors](../collatz_ordinal/even_connector/REPORT.md), and [connector tails](../collatz_ordinal/connector_tails/REPORT.md). The fixed-$R$ expression gives six and fourteen at $R=1,2$. In the terminal-ladder grammar, the expanding prefix also has length below $5B$, and the exact successful historical tier is $t+1<2B$.

These bounds make recognition total: a recognizer can exhaust its proved finite budget and return a gap without waiting for an unproved event. Completeness means that every success expressible in its guarded language fits that budget. It is not a universal Collatz stopping-time bound. Public selectors also retain earlier fallback selectors; the raw grammar's work bound does not bound the fallback's separate work.

The extensions have proved strict gains. The terminal-ladder source establishes 305,147 as the least new input **within its stated grammar** outside the frozen tier-three selector. The two-burst class $9{,}709{,}639\bmod2^{24}$ and three-burst class $46{,}435{,}143\bmod2^{27}$ are complete newly certified classes with exact frozen tier four. The connector source supplies three disjoint new classes modulo $2^{27}$; its direct-tail extension supplies $7{,}571{,}451\bmod2^{24}$ with its stated lower cutoff. Those displayed examples are not claims of global minimality for the enlarged languages.

The adaptive burst selector takes $R(n)=\max(3,B)$. A named subclass requires arbitrarily many bursts yet satisfies the input-derived bounds needed by that selector. The source explicitly does not prove that this adaptive language contains the union of every generic fixed-$R$ language. Likewise, an input outside a new raw grammar may already be solved by its inherited fallback.

Two guard corrections are particularly reusable. First, maximality of a terminal even connector requires an extra endpoint-parity bit. The word $1110100$ sends 7 to 5, but the same seven chronological bits send 135 to the even number 86. An eighth bit distinguishes the claimed maximal connector. Certificate depth can therefore exceed executed length.

Second, a bare second alternating tail must begin above one. The connector-tail source gives an input reaching one after 30 steps; appending 1,000 formal $10$ pairs produces a valid unrestricted affine word but violates the stopped-language budget. An affine checker can correctly accept that identity while a grammar checker correctly rejects its stopped-execution interpretation. Arithmetic validity and the stronger operational claim are separate obligations.

## 8.4. Density, finite evidence, and a more general phase procedure

Coverage percentages must be attached to the selector being compared. The compact transport selector has recorded natural density approximately $0.9012255$, improving its structural predecessor's $0.8568627$. The older depth-20 finite sieve already certified density $15957/16384\simeq0.97394$. Thus the transport theorem contributes uniform families and original-target composition, not a new best finite-sieve density. The comparison is stated explicitly in [transport/RESULTS.md](../collatz_ordinal/transport/RESULTS.md).

Later [terminal-ladder](../collatz_ordinal/terminal_ladders/DENSITY.md), [multi-burst](../collatz_ordinal/multi_burst_density/DENSITY.md), [connector](../collatz_ordinal/even_connector_density/DENSITY.md), and [direct-tail](../collatz_ordinal/connector_tail_density/DENSITY.md) analyses calculate densities of named unions or give rational enclosures with proved remainder control. These are mathematical density statements, not just sample proportions. Their rows may be nested, however, and cannot simply be added. A positive-density strict gain still leaves the all-input obligation untouched; Chapter 6 explains why infinite unions need explicit tail control.

The [phase-clipping result](../collatz_ordinal/phase_clipping/REPORT.md) removes unnecessary even steps while preserving the original target. If a phase's even peak is $x\ge N$, its first halving index below retained $N$ is

$$
j=\operatorname{bitlength}\left(\left\lfloor x/N\right\rfloor\right),
$$

provided $j$ lies within the actual maximal even run. The returned execution can be shorter than the guard needed to establish the whole maximal phase.

The later [bounded maximal-phase procedure](../collatz_ordinal/coverage_continuation/phases/REPORT.md) admits arbitrary actual phases under a supplied finite phase budget $P$. It is independently total and complete for first descent within those phases. The full inspected length is bounded by

$$
3(2^P-1)(B-1)+2P.
$$

Its independent verifier uses elementary steps rather than importing the synthesizer. This is broader than the earlier burst syntax, but a universally successful $P$ remains missing. In the recorded reset control with index $j=38$, budget 122 ends above the target after 737 shortcut steps; budget 123 proves first descent at step 745. Removing a syntax obstruction was useful without resolving the source at the first newly permitted phase.

## 8.5. Pattern exclusions, inverse arithmetic, and actual parameters

The [structured counterexample search](../collatz_ordinal/counterexample_search/REPORT.md) proves first descent for repeated binary motifs of specified width at most sixteen, except all-one motifs. Its finite catalog has 65,519 odd motif/width descriptions; descriptions can overlap. For $n=2^L-c$ with odd $1\le c\le65535$, the fixed-prefix method handles 32,765 of 32,768 defects. The exceptions $c=1,5,17$ have negative periodic centers $-1,-5,-17$, whose parity periods expand. A fixed contracting prefix cannot settle all positive lifts of those centers.

These are uniform theorems assembled from exact finite inventories: a verified contracting rational-center prefix applies to all sufficiently large lifts, and the finitely many smaller cases are checked separately. The [pattern report](../collatz_ordinal/counterexample_search/pattern_search/REPORT.md) and independent verifier record that scope. Selected integers with more than ten million binary digits were also followed to one. Those experiments concern selected samples and do not enlarge a contiguous universal verification interval.

The [retained-target arithmetic](../collatz_ordinal/retained_target_progress/REPORT.md) introduces new smaller-source mergers on infinite Mersenne, fixed-defect, and reset classes. Some original inputs are too large to materialize conveniently; symbolic affine identities, congruences, and strict inequalities certify them directly. Every one of an earlier catalog's 438 residual Mersenne exponent classes contains a removable finer lift. This does not remove every whole class.

One-run inverse search is complete within its template, with $O(\log N)$ integer candidate tests, but its covered set has an explicitly proved density gap. The [two-phase algorithm](../collatz_ordinal/arithmetic_reductions/TWO_PHASE.md) similarly finds the smallest source in its stated two-maximal-phase language using $O((\log N)^2)$ candidate tests. Neither count is a unit-cost bit-complexity claim. An intermediate checkpoint may exceed the original source bound: pruning it merely because it is too large loses valid mergers.

The [six-phase Mersenne family](../collatz_ordinal/arithmetic_reductions/UNIFORM_MERGER.md) illustrates both progress and parameter discipline. For $L\equiv19\pmod{3188646}$, a proved smaller source is

$$
m=\frac{4194304(2^L-1)-6016777}{4782969}.
$$

It merges with the Mersenne orbit by exact arithmetic. Its intersection with the distinguished family $L_r=2\cdot3^r+1$ consists only of $r=2$. A theorem on an infinite exponent progression need not settle infinitely many members of another sparse parametrization.

The [actual-parity program](../collatz_ordinal/actual_parity/README.md) instead fixes those ordinary integer parameters. It derives a canonical checkpoint at time $L_r+6$ and an exact classifier of every finite tail prefix. On each parity branch $r=2u+\epsilon$, the checkpoint is a bijective 2-adic isometry in $u$. Thus choosing a desired tail word selects a parameter class; it does not control the future for a previously fixed parameter.

Writing $A_r(q)$ for the odd count in the next $q$ actual steps, the source proves

$$
A_r(4L_r)\le\lfloor17L_r/8\rfloor
\quad\Longrightarrow\quad
\text{actual descent by }5L_r+6.
$$

The condition passes the twelve recorded indices. At $r=12$, the input has 1,062,883 bits and the recorded first crossing and descent occur at step 4,044,912. A narrower half-balance condition fails at several indices; $r=6$ refutes the corresponding proposed universal deadline. These are valuable falsification and calibration results, not evidence that a uniform estimate has been proved. The [computation record](../collatz_ordinal/actual_parity/computation/RESULTS.md), [forward bounds](../collatz_ordinal/actual_parity/forward_bounds/FORWARD_BOUNDS.md), and [expanding-word repetition theorem](../collatz_ordinal/actual_parity/forward_bounds/PUMPS.md) separate the claims. Chapter 5 follows their development into rational-tail, endpoint, carry, and Diophantine criteria.

## 8.6. What rational generators and ordinal ranks accomplished

The [rational bridge](../collatz_ordinal/rational_bridge/REPORT.md) supplies a total rational generator and an exact characterization of its integer image by Collatz convergence. Its [conjugacy note](../collatz_ordinal/rational_bridge/conjugacy/NOTE.md) connects rational parity codes to eventual periodicity. The [generator continuation](../collatz_ordinal/coverage_continuation/generator/NOTE.md) studies level depth, sparsity, and inverse restrictions. These results replace an informal search picture by exact equivalences. Totality of the generator does not prove surjectivity onto the positive integers; that coverage premise contains the unresolved problem.

The annotated rewriting machine in [integration/RESULTS.md](../collatz_ordinal/integration/RESULTS.md) has a rank of the form

$$
\omega^2a+\omega r+A(w)<\omega^3.
$$

Administrative work decreases $A(w)$, dynamic consumption decreases the supplied certificate budget, and renewal uses a smaller anchor. The ranked relation is restricted to sound annotations. If a selector returns a gap, the resulting stall is not a proof that the trajectory reached one. Chapter 7 explains how a complete guarded resolver would close this difference.

The [exact call-height analysis](../collatz_ordinal/call_height/REPORT.md) also corrected an overly broad interpretation of ordinal complexity. With arbitrary positive setup resets, the abstract dependency graph has intrinsic height $\omega^2$. Restricting setup to $1\le y\le n^2$ changes the relation. The [bounded graph](../collatz_ordinal/bounded_call_ranks/RESULTS.md) has exact natural ranks

$$
\rho(R_0(n))=0,\qquad
\rho(R_r(n))=n^{2^r}+2r-1\quad(r\ge1),
$$

$$
\rho(D_{r+1}(N,y))=y^{2^r}+2r,
$$

and global height $\omega$. Every actual maximal odd/even setup from an odd $n>1$ has endpoint below $n^2$. The unrestricted $\omega^2$ lower bound therefore does not apply to those actual dependencies, much less establish a lower bound on the logical strength needed for Collatz.

The [switching barriers](../collatz_ordinal/switching_barriers/REPORT.md) and [switching geometry](../collatz_ordinal/switching_geometry/RESULTS.md) show why simple countdowns and fixed arithmetic features can fail under resets. Their conclusions exclude specified templates, not every possible ranking. A new rank proposal should identify its exact state space, transition relation, and coverage assumption before comparing ordinal codomains.

## 8.7. The precise scope of the formal development

The earlier Lean development works with an internal set-coded carrier under an explicit ambient set-theory hypothesis, using the pinned upstream Jech development. The [initial formal record](../collatz_ordinal/formal/FORMAL_RESULTS.md) proves equivalences among the appropriate basin, first-descent, and stopped well-foundedness properties, with the universal premises visible. The [second-cycle record](../collatz_ordinal/formal_cycle2/FORMAL_RESULTS_CYCLE2.md) gives intrinsic basin ranks and conditional checkpoint transfers. Neither supplies universal Collatz convergence.

Later modules formalize arithmetic and dependency interfaces. The [cycle-eight record](../collatz_ordinal/formal_cycle8/FORMAL_RESULTS_CYCLE8.md) includes exact ranks for unrestricted and quadratically bounded calls. The [cycle-ten record](../collatz_ordinal/formal_cycle10/FORMAL_RESULTS_CYCLE10.md) supplies actual maximal odd/even phases, their guards, and the squared-input bound. The [cycle-eleven record](../collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md) constructs the least positive crossing of a retained target $N\le n$ within an actual phase, or keeps its full endpoint if no crossing exists.

That last formal result proves no earlier crossing, preserves full maximality guards, places the selected point in the even run, and bounds its endpoint by $n^2$ for odd $n>1$. Its original-target specialization fits the already well-founded bounded call interface. The selection is a mathematical least-element construction. The source explicitly leaves open refinement to the executable valuation/bit-length formula, concrete serialized certificates, and interpreter return behavior. Formalizing an interface does not automatically verify every Python implementation that resembles it.

The recorded cycle-eleven replay used Lean 4.36.0 and audited 39 public declarations. The reported kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`, under the documented ambient assumptions and upstream bootstrap. Representation exclusions ensure the specified internal coding discipline; they are not a consistency or conservativity theorem. The current report preserves 188 historical formal-artifact hashes, eleven receipts, and 464 recorded declarations with their original scope. These numbers describe records and audits, not independent mathematical results or newly executed checks.

Cycle 12 has a [formal-preservation receipt](../historical/verification_cycle12/formal_preservation.json), not a new `formal_cycle12` theorem development. Its grammar and arithmetic additions have ordinary proofs and exact executable checks. Keeping that boundary explicit lets future formal work target the remaining refinement obligations precisely.

## 8.8. From the earlier report to Part VIII

The [recursive sufficient-set component](../research_directions/recursive-sufficient-set-2026-12-08/README.md) upgrades a provisional idea in the 8 December PDF to full ordinary proofs. It constructs selected smaller-$S$ ancestors in arbitrarily deep neighborhoods $x\equiv20\pmod{3^N}$. Its [exact source-coverage theorem](../research_directions/recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md) is equally important: for a fixed source, eligible depths collapse to one deepest test, and the entire annulus $v_3(x-20)=17$ is missed. Reindexing overlapping descriptions does not create new chances for that source. A finite-base scheme using only direct ancestors cannot cover an infinite sufficient set, because it would place it inside the finite forward orbits of those convergent bases.

The [annulus calibration](../research_directions/annulus-forward-mergers-2026-12-08/README.md) finds six actual smaller-$S$ forward returns for the remaining stress classes. Each finite sample extends to an infinite progression by a contracting affine word. These are genuine uniform progression certificates, but each fixes extra binary digits; they neither cover the complementary refinements nor give a rule uniform in the repeated-block count.

The [sequence-existence supplement](../research_directions/sequence-existence-literature-2026-12-08/README.md) makes fixed-word arithmetic complete: for supplied words on two orbit arms, it computes every same-set positive solution with a strictly smaller source. It also derives exact repeated-block/exit coordinates and reviews regular ancestor languages, exhaustive prefix codes, residue graphs, and mixed-base termination. Completeness for fixed words leaves the unbounded existence of suitable words unresolved.

The [9 December assessment](../research_directions/strategy-assessment-2026-12-09/README.md) compares report and post-report work. It recommends a source-preserving forward/two-arm resolver on the sufficient set as the main global direction, the sample-specific long-ascent estimate as an independent analytic target, and actual Mersenne descent under the wider crossing budget as a secondary pointwise project. Its bounded probes and conditional criteria do not constitute a new uniform merger theorem.

The [survivor study](../research_directions/survivor-constraints-2026-12-12/README.md) rules out through-exit coverage on the exact stress classes, adds the correction product and shortest-word test, and constructs positive-density aligned mergers. The [affine comparison study](../research_directions/affine-coalescence-2026-12-12/README.md) extends the delay to arbitrary further odd runs. Its explicit smaller source reduces the complementary branch to an orbit intersection problem. On the analytic side it proves the relative descent test and a sharp coalescence estimate. Restrictions on one input and simultaneous delays show why both statistical results still leave pointwise work.

The [Lean project](../lean/README.md) proves first returns, nested ternary tests and sparse changes to the map. The [latest kernel replay](../lean/odd_verification.txt) covers 51 modules, including [the single class](../lean/Collatz/OddSource.lean), [its inverse](../lean/Collatz/ClassImage.lean) and [the new maps](../lean/Collatz/SingleClass.lean). The earlier receipts keep their own scope. [Verification details](VERIFICATION.md) identify the ordinary proofs and separate finite checks.

## 8.9. Complex dynamics and the numerical explorer

The complex-analysis strand is preserved because it offers a different geometric formulation and a useful way to test intuition about orbits. Its numerical explorer is a standalone HTML file, not a dependency of the arithmetic program. The exact source is the [holomorphic review](../research_directions/related-work-dyadic-holomorphic-2026-12-08/HOLOMORPHIC_EXTENSIONS.md), integrated in [complex_extensions.tex](../research_report/sections/complex_extensions.tex).

The two studied entire functions are

$$
F(z)=z+\frac14-\left(\frac z2+\frac14\right)\cos(\pi z),
$$

$$
G(z)=F(z)+\frac{(\frac12-\cos(\pi z))\sin(\pi z)}{\pi}.
$$

**Theorem H1 (proved elementary identities; integer dynamics and derivatives).** Both functions agree with the shortcut map at every integer. At an integer $n$,

$$
F'(n)=\begin{cases}1/2,&n\text{ even},\\3/2,&n\text{ odd},\end{cases}
\qquad G'(n)=0.
$$

Consequently, along an integer orbit segment of $t$ steps with $o$ odd inputs,

$$
(F^{\circ t})'(n)=\frac{3^o}{2^t}.
$$

Every positive integer cycle is attracting for $F$ and superattracting for $G$.

**Proof.** At integers, $\sin(\pi n)=0$ and $\cos(\pi n)=(-1)^n$, giving the values and derivative formulas by substitution and differentiation. The chain rule gives the orbit multiplier. A positive cycle contains an odd input, so its affine return equation is $n=an+b$ with $b>0$ and $a=3^o/2^t$. Thus $a<1$. The product of the integer derivatives of $G$ is zero. $\square$

The multiplier is precisely the affine coefficient already studied in Chapters 2 and 5. This identity supplies no independent estimate for the offset. Moreover, derivatives are not intrinsic to an interpolation's integer values: adding $\sin(\pi z)H(z)$ for an entire $H$ preserves every integer value while changing derivatives. The review gives an explicit family with any prescribed constant integer derivative.

**Theorem H2 (proved; basin formulation and absence of a universal escape radius).** For either $F$ or $G$, Collatz is equivalent to the assertion that every positive integer belongs to the basin of the cycle $1\leftrightarrow2$. For $F$, arbitrarily large genuinely nonreal points belong to the basin of zero.

**Proof.** If a positive integer reaches $1$, its complex orbit follows the attracting two-cycle. Conversely, if an integer orbit approaches that two-cycle, its distance from the finite integer set $\{1,2\}$ eventually becomes less than $1/2$. It then equals a member of the set and reaches $1$.

For the second assertion put $\alpha=\operatorname{arcosh}(2)/\pi$. The factorization

$$
F(z)+\frac14=(z+\tfrac12)(1-\tfrac12\cos(\pi z))
$$

gives $F(2k\pm i\alpha)=-1/4$ for every integer $k$. For $0<t\le1/4$,

$$
F(-t)=-\frac t2+(\tfrac12-t)\sin^2(\pi t/2),
$$

and the second term is positive and at most $\pi^2t^2/8\le\pi^2t/32<t/2$. Hence $-t/2<F(-t)<0$. Iteration contracts the absolute value to zero. The original points have unbounded modulus as $|k|\to\infty$. $\square$

The holomorphic literature supplies a conditional route for the specified $G$: a non-eventually-periodic integer must belong to a wandering domain. Excluding such domains at positive integers would exclude divergence, while an additional argument would still have to exclude other positive integer cycles. This is a precise analytic obligation, not a consequence of a plotted basin boundary. The [Schleicher survey](https://www.math.stonybrook.edu/~bishop/classes/math627.S13/DynamicsEntireOverview.pdf), Question 8.12 and Remark 8.13, and the project review record the exact construction and scope.

The parity-defined extension to odd-denominator rationals is a different object. No continuous real function agrees with it everywhere: even-numerator and odd-numerator fractions with odd denominators both approximate any real $x$, but their images tend respectively to $x/2$ and $(3x+1)/2$. Those limits disagree except at $x=-1/2$. Dyadic closeness to a rational periodic point therefore cannot be treated as ordinary complex closeness.

The [explorer](../complex-explorer/index.html) implements these two functions, finite orbit inspection, presets and image export without external dependencies. Its [validation record](../complex-explorer/VALIDATION.md) reports comparisons with high-precision arithmetic and a JavaScript harness. No successful full browser-layout test was claimed in that original record. Pixel labels, proximity tests and excursion cutoffs are numerical classifications; unresolved pixels are not a certified Julia set, and crossing a modulus threshold is not permanent escape. The explorer can motivate a theorem about the specified entire function. Its finite renderings do not establish that theorem.

# 9. Resuming the research

## 9.1. The current state of the proof

Collatz remains open. The sufficient-set induction of S2 still needs a valid reduction for each nonbase member. A smaller positive source outside $S$ is useful for ordinary induction, but cannot be substituted in S2. The [research log](../CONTINUATION.md) records the branch and any developments since this edition. [Publication details](PUBLICATION.md) separate the mathematics, the report and the guide.

## 9.2. The next pointwise problem

For the ordinal question in S59–S62, try bounding missed decreases of a concrete tuple along the marked returns. A bound by any primitive recursive function of the initial state would suffice if established on every marked start. Restricting to the separated set in S61 requires a separate no-cycle theorem. Do not impose freshness on that set. Each selected state was reached by a smaller source. See [the quantifiers and comparison](../research_directions/optimal-prefixes-2026-12-13/TUPLES.md).

For inverse competition start with [the horizon proof](../research_directions/optimal-prefixes-2026-12-13/README.md) and S55. The comparison is at equal endpoint and balance. The winning time can come from a higher start. The same test covers a cycle traversed arbitrarily often.

The next question is how to certify a shorter rival when the two words differ in many places. Work backwards from one endpoint, keeping the exact ternary divisibility and the remaining balance. Try bounding the least possible odd count for **all** continuations of a partial reverse path together. Compare any proposed pruning rule against [the one-mismatch classification](../research_directions/optimal-prefixes-2026-12-13/EDIT.md) and the known positive mergers. A late merger on a nonrepeating trajectory may require arbitrarily many edits by S58. Raising a fixed edit cutoff will keep encountering a finite horizon.

Two checks matter before scaling a calculation. S56 realizes any prescribed pattern past the input bits. D24 leaves the exponential rate unchanged even with both minima at every prefix. A useful new restriction must control a specified start. For D25, an upper bound of zero qualifying entries in a test range would remove potential rivals there. Producing a rival needs an existence argument.

Three earlier directions now have sharper tests. S47 and D20 show how much a terminating start can imitate. R10 excludes ranks using fixed digit counts even with valuations. D21 rules out long cycle words close to the mechanical control. The [Lean inventory](../lean/README.md#sequences-and-record-predecessors) and [Part XI](../research_report/README.md) distinguish the formal and written portions. The next useful representation should keep the order of widely separated digits, for example by tracking the actual ternary carries of successive inverse comparisons.

The [shifted runs](../research_directions/shifted-runs-2026-12-12/README.md) give a test for a proposed argument. Can it handle growth spread among short runs after the initial binary digits of a specified source are exhausted? The [finite stress family](../research_directions/shifted-runs-2026-12-12/SPREAD.md) shows why low complexity cannot simply be assumed. Preserve the source and its elapsed shortcut time when changing clocks.

For finite verification, use the [short timing comparison](../research_directions/certified-prefix-2026-12-12/COST.md) and the existing interval receipt. The next change worth testing is a proof of the entry state for grouped lookahead. Count the extra classes settled and the cost of certifying one block before scaling the computation.

For the least failure in numerical order, start with [the remaining classes of S37](../research_directions/three-halvings-2026-12-12/JOINT.md). Keep $x=8u$ as the size threshold and follow the trajectory beyond $z_0$. Carry the actual $r,w$ into the next odd run. The companions $z_{i-1}=9z_i+2$ have [six explicit comparisons](../research_directions/three-halvings-2026-12-12/COMPANIONS.md). A second long odd run can delay even unequal-time meetings. Record the unhandled classes after each comparison.

For the compressed map, use S40–S42. A source in $H$ is already unique within $83\bmod128$ for its image. Follow the actual next steps instead of seeking another source of that image within the same class. Write $j=128m+83$, compute $f=F(j)$ by S41, and keep the initial threshold $j$. Can one reach a smaller retained representative after the next nondecreasing step, or identify the exact obstruction? For any such rule, control arbitrarily long stretches of descent between replacements.

For induction in the adaptive set, follow S34. Where $x\equiv227\bmod4096$ use [the second partner](../research_directions/adjacent-runs-2026-12-12/PARTNERS.md) with unequal clocks 12 and 5. Retain the actual classes where both the original six-step comparison and this new one fail. An earlier source in $S$ suffices for S36, but here it also needs an adaptive history.

The [image estimate](../research_directions/sparse-descent-2026-12-12/IMAGES.md) yields a computable sieve for mergers with earlier sources in any decidable family. A small image can still contain an exceptional point. Always record what happens to each surviving class.

D18 handles slowly growing moduli. D19 reaches a polynomial in the bit length on the thinner progressions of S34 and estimates relative timing for the companions of S37 under the [stated size conditions](../research_directions/adjacent-runs-2026-12-12/RECORDS.md). A pointwise proof must still deal with every exceptional input.

## 9.3. The previous stress progression

For $v_3(x-20)=17$ with actual prefix $(111100)^h0000011$, $h\ge15$, keep the exact coordinates of S19. S26 rules out every deadline depending on $h$ alone. S27 supplies $p=(9x-103)/16$, and S28 handles $1^n00$ after the exit. The next test is $1^n01$ for the **actual** remaining parameter $k$.

1. Recover $k$ from $x$ and keep its inherited constraints. Preserve the original target $x$, both clocks and the precise odd run length.
2. Permit ordinary intersection of $k,9k+2$ at different times or exhibit a different smaller member of $S$. Requiring equal tail clocks can fail even for convergent trajectories.
3. Apply S24 to every eligible prefix when arguing about a least counterexample. If a proof uses a convergence cutoff, identify its source and its exact role.
4. Record the remaining classes after each rule. A complete recursive solution also needs total transitions, valid leaves and termination for each ordinary source, as in S23 and R9.

Extending the claim to **every** positive $k$ would be equivalent to Collatz by S29. A proof restricted to the inherited $k$ would close one branch. The remaining members of $S$ would still require coverage.

## 9.4. What the statistical results settle

Theorems D12–D13 prove (6.11) with an exponential bound on the relative exception. The earlier obstruction D7 remains valid for the specific ambient transfer it analyzed. A new argument on the exceptional parameters must work when averaging over the interval is unavailable. Improving the rate alone leaves the same logical gap.

## 9.5. What to try on a Mersenne exception

Theorems E24–E26 give usable reductions, including gap one on a density-one subset of the residual sequence. E29 constructs simultaneous delays for **all** smaller exponents. A new comparison should allow a source-dependent clock or another smaller source. E27 and E28 are necessary conditions, with ineffective thresholds. Do not assume that high factor complexity forces descent.

Keep generic endpoint lattice optimization paused unless an argument connects excessive charge on the actual orbit to the required tiny odd pair. A direct descent proof below the original source or an exact smaller-source certificate can instead bypass that endpoint. The older quantitative alternatives remain in Chapter 5.

## 9.6. A standard record for a new result

A theorem or experiment should leave enough information that another researcher can reproduce its meaning without recovering the chat. A compact result record should contain:

- The domain of inputs, including every congruence, ordinary size bound and parameter quantifier.
- The map and clock, the original target, and whether one is absorbing during execution.
- The exact affine or inverse data, and all guards required to identify them with actual iterates.
- The conclusion and its proof status: full ordinary proof, conditional implication with named open premise, bounded experiment, or reconstruction of an earlier claim.
- The residual class or unresolved alternative. If a parameter grows, explain whether the covered fraction, depth or cost changes with it.
- Source files, cited theorem labels, commands run, and the limits of those checks.

For a conditional theorem, write the open premise inside the theorem. For a bounded nonfinding, write the explored clocks, lengths, budgets, parameter ranges and pruning rules in the same record as the outcome. For a uniform certificate family, prove both certificate validity and the source-class coverage. For a proposed contradiction, identify the exact theorem it contradicts and ensure that all of that theorem's hypotheses refer to the same actual source.

The project has repeatedly gained more from identifying a missing transfer than from increasing a finite success percentage. Preserve such negative information as a theorem with a precise scope; it prevents later agents from spending another checkpoint on an already excluded formulation.

## 9.7. Navigating the complete record

Use the guide's theorem identifiers for the tutorial account. Use the original labels in the inherited result register when comparing with the report. The companion files serve different purposes:

| File | Purpose |
|---|---|
| [collatz_research_guide.md](collatz_research_guide.md) | The complete assembled guide, including all chapters and registers |
| [collatz_research_guide.pdf](collatz_research_guide.pdf) | Typeset reading edition with contents, searchable mathematics and source links |
| [source_index.md](source_index.md) | Every baseline file outside the guide, grouped by component |
| [source_manifest.json](source_manifest.json) | Exact source paths, byte counts, Git blobs and SHA-256 hashes |
| [report_results.md](report_results.md) | Compact inherited statement index by original source and label |
| [report_results.json](report_results.json) | Complete original statement and proof TeX from the compiled report input graph |
| [bibliography_catalogue.json](bibliography_catalogue.json) | Consolidated references with every inherited bibliography variant and its provenance |
| [VERIFICATION.md](VERIFICATION.md) | The checks performed for this guide and their limits |

The catalogue is fixed to the report checkpoint outside the guide directory. It does not silently absorb later changes. The complete source register includes old reports, logs and receipts as artifacts; it does not count them as independent discoveries or proofs. Bibliography inclusion likewise does not imply that every external note has been established.

## 9.8. Build, inspect and reproduce

The guide is assembled from the ordered chapter files in [parts/](parts/). Their relative links are written for the assembled document in this directory. Edit the chapter source, then rebuild the assembled document; editing only the generated Markdown would be lost on the next build.

From the repository root, the guide's documented build is:

    python3 guide/build.py
    python3 guide/validate.py

The build prerequisites are:

- Python 3;
- **Pandoc** (required for Markdown assembly and bibliography conversion; the reviewed build used Pandoc 3.1.11.1);
- PyMuPDF for `guide/validate.py`; and
- either Tectonic or a complete LaTeX installation with `latexmk` and the packages listed in [header.tex](header.tex).

A Git checkout containing the pinned baseline is also required because the catalogue builder reads the pinned Git objects. The build regenerates the source and bibliography catalogues, assembles Markdown, and typesets the PDF. The validator checks the guide's links and inventories and verifies that inherited research files were preserved. It is a documentation check, not a new mathematical proof checker.

To inspect only the deterministic catalogues without writing them:

    python3 guide/catalogue.py --check
    python3 guide/bibliography.py --check

For the executable cycle map of Theorem S30 and the reductions of S36–S42, use the [pinned Lean project](../lean/README.md). The following commands build the library, run examples, print the axiom audit and replay the 51 project modules.

    cd lean
    lake build Collatz Collatz.Sparse Collatz.BinaryCount
    lake build Collatz.PeriodicBounds Collatz.FourHalves
    lake build Collatz.ThreeHalves Collatz.Retained
    lake build Collatz.SingleClass
    lake env lean Check.lean
    lake env lean CheckSparse.lean
    lake env lean CheckModification.lean
    lake env lean CheckAdjacent.lean
    lake env lean CheckThree.lean
    lake env lean CheckOdd.lean
    lake env leanchecker -v Collatz
    cd ..

Each research component retains its own validation instructions. For example, the recursive sufficient-set and sequence-existence READMEs describe their exact control suites. Run the relevant component's checks after modifying its mathematics or checker, rather than interpreting an unrelated suite's success as evidence for the change.

Historical replay is deliberately separate:

    python3 tools/check_historical.py
    python3 tools/replay_historical.py --cycle 12

The first command checks archive integrity. The second reconstructs the old layout in a fresh workspace and reruns that cycle's frozen Python driver. Do not run the archived drivers directly inside the historical directory: their original path assumptions and receipts were preserved byte for byte. Neither command rebuilds the external Lean development. Its toolchain, set-theory assumptions and original replay receipts must be consulted separately.

## 9.9. Branch and checkpoint continuity

Use one active branch and one PR to main. The [branch registry](../research_directions/BRANCHES.md) records the earlier consolidation. The lead handles Git and shared documentation. Parallel contributors own separate files.

Record the branch, source snapshot, proofs, scope of experiments and open obligations in [the continuation log](../CONTINUATION.md). Preserve published commits and historical records. After a merge, verify ancestry on main before continuing.

# 10. Complete component register

This register covers every one of the **2,424 tracked files outside the guide directory** at baseline `fd7a73bc099b11c8e57a134a18887daa99a6d1e4`, grouped into **139 components**. It includes retained historical and generated artifacts, not just active research. Counts are files, not independent results.

The companion [source_index.md](source_index.md) lists every file; [source_manifest.json](source_manifest.json) records its Git blob, byte count and SHA-256. Chapter references are navigation hints, not a claim that the guide reproduces every specialized proof.

## 10.1. Root and operational files

| Component and entry point | Files | Guide |
|---|---:|---|
| [(root)](../CONTINUATION.md) | 4 | 1; 9 |

## 10.2. Research directions

| Component and entry point | Files | Guide |
|---|---:|---|
| [research_directions](../research_directions/BRANCHES.md) | 1 | 8; 9 |
| [adjacent-runs-2026-12-12](../research_directions/adjacent-runs-2026-12-12/README.md) | 9 | 4, 6, 9 |
| [affine-coalescence-2026-12-12](../research_directions/affine-coalescence-2026-12-12/README.md) | 12 | 4–6, 9 |
| [annulus-forward-mergers-2026-12-08](../research_directions/annulus-forward-mergers-2026-12-08/README.md) | 4 | 4; 7 |
| [approximation-benchmark](../research_directions/approximation-benchmark/README.md) | 12 | 5 |
| [approximation-height-diagnostics](../research_directions/approximation-height-diagnostics/README.md) | 9 | 5 |
| [bounded-entry-carry-2026-12-08](../research_directions/bounded-entry-carry-2026-12-08/README.md) | 24 | 5 |
| [certified-prefix-2026-12-12](../research_directions/certified-prefix-2026-12-12/README.md) | 18 | 3, 4, 9 |
| [changing-slack-renewals-2026-12-08](../research_directions/changing-slack-renewals-2026-12-08/README.md) | 25 | 5 |
| [chronological-approximants](../research_directions/chronological-approximants/README.md) | 16 | 5 |
| [endpoint-height-selection-2026-12-08](../research_directions/endpoint-height-selection-2026-12-08/README.md) | 28 | 5 |
| [entry-cutoff-envelope-2026-12-08](../research_directions/entry-cutoff-envelope-2026-12-08/README.md) | 22 | 5 |
| [first-passage-offsets](../research_directions/first-passage-offsets/README.md) | 23 | 6 |
| [index-restrictions-2026-12-12](../research_directions/index-restrictions-2026-12-12/README.md) | 11 | 3, 4, 6, 9 |
| [interior-block-phase-defects](../research_directions/interior-block-phase-defects/README.md) | 17 | 5 |
| [inverse-competition-2026-12-13](../research_directions/inverse-competition-2026-12-13/README.md) | 16 | 3, 4, 6, 8, 9 |
| [landing-dynamics-2026-12-12](../research_directions/landing-dynamics-2026-12-12/README.md) | 11 | 3, 4, 6, 9 |
| [occupation-and-switch-extensions-2026-12-08](../research_directions/occupation-and-switch-extensions-2026-12-08/README.md) | 17 | 5 |
| [odd-landing-2026-12-12](../research_directions/odd-landing-2026-12-12/README.md) | 18 | 4, 6, 9 |
| [optimal-prefixes-2026-12-13](../research_directions/optimal-prefixes-2026-12-13/README.md) | 14 | 3, 4, 6, 8, 9 |
| [orbit-code-separation](../research_directions/orbit-code-separation/README.md) | 16 | 5; 7 |
| [phase-dictionary-units](../research_directions/phase-dictionary-units/README.md) | 14 | 5 |
| [post-stopping-carry-2026-12-08](../research_directions/post-stopping-carry-2026-12-08/README.md) | 23 | 5 |
| [precision-constrained-lattice-2026-12-08](../research_directions/precision-constrained-lattice-2026-12-08/README.md) | 30 | 5 |
| [recursive-sufficient-set-2026-12-08](../research_directions/recursive-sufficient-set-2026-12-08/README.md) | 20 | 4; 7 |
| [related-work-dyadic-holomorphic-2026-12-08](../research_directions/related-work-dyadic-holomorphic-2026-12-08/README.md) | 7 | 3; 8 |
| [related-work-notes-2026-12-12](../research_directions/related-work-notes-2026-12-12/README.md) | 17 | 3; 8 |
| [renewal-depth-budget-2026-12-08](../research_directions/renewal-depth-budget-2026-12-08/README.md) | 7 | 5 |
| [report-reassessment-2026-12-08](../research_directions/report-reassessment-2026-12-08/README.md) | 17 | 8; 9 |
| [residual-carry-lifting](../research_directions/residual-carry-lifting/README.md) | 14 | 5 |
| [residual-carry-reconciliation](../research_directions/residual-carry-reconciliation/README.md) | 10 | 5 |
| [residual-parameter-cylinders](../research_directions/residual-parameter-cylinders/README.md) | 10 | 5 |
| [residual-prefix-suffix](../research_directions/residual-prefix-suffix/README.md) | 12 | 5 |
| [residual-slack-profiles](../research_directions/residual-slack-profiles/README.md) | 9 | 5 |
| [separated-block-arithmetic](../research_directions/separated-block-arithmetic/README.md) | 11 | 5 |
| [sequence-existence-literature-2026-12-08](../research_directions/sequence-existence-literature-2026-12-08/README.md) | 9 | 4; 7 |
| [session-recovery-2026-12-08](../research_directions/session-recovery-2026-12-08/RECOVERY.md) | 3 | 8; 9 |
| [shifted-runs-2026-12-12](../research_directions/shifted-runs-2026-12-12/README.md) | 43 | 4, 6, 9 |
| [source-bit-forcing-2026-12-08](../research_directions/source-bit-forcing-2026-12-08/README.md) | 26 | 5 |
| [source-carry-upper-bound-2026-12-08](../research_directions/source-carry-upper-bound-2026-12-08/README.md) | 25 | 5 |
| [source-cofactor-relations-2026-12-08](../research_directions/source-cofactor-relations-2026-12-08/README.md) | 32 | 5 |
| [source-conditioned-offsets](../research_directions/source-conditioned-offsets/README.md) | 23 | 6 |
| [source-contract-tests-2026-12-08](../research_directions/source-contract-tests-2026-12-08/README.md) | 13 | 5 |
| [source-cover-continuation-2026-12-08](../research_directions/source-cover-continuation-2026-12-08/README.md) | 22 | 5 |
| [source-height-gap](../research_directions/source-height-gap/README.md) | 25 | 5 |
| [source-occupation-2026-12-08](../research_directions/source-occupation-2026-12-08/README.md) | 29 | 5 |
| [sparse-descent-2026-12-12](../research_directions/sparse-descent-2026-12-12/README.md) | 14 | 3, 4, 6, 9 |
| [sparse-formalization-2026-12-12](../research_directions/sparse-formalization-2026-12-12/README.md) | 6 | 3, 4, 6, 9 |
| [strategy-assessment-2026-12-09](../research_directions/strategy-assessment-2026-12-09/README.md) | 7 | 8; 9 |
| [structured-parity-approximation](../research_directions/structured-parity-approximation/README.md) | 32 | 5 |
| [sufficient-set-mergers-2026-12-08](../research_directions/sufficient-set-mergers-2026-12-08/README.md) | 41 | 4; 7 |
| [sufficient-set-residuals-2026-12-08](../research_directions/sufficient-set-residuals-2026-12-08/README.md) | 28 | 4; 7 |
| [survivor-constraints-2026-12-12](../research_directions/survivor-constraints-2026-12-12/README.md) | 13 | 4–6, 9 |
| [switch-defect-continuation-2026-12-08](../research_directions/switch-defect-continuation-2026-12-08/README.md) | 21 | 5 |
| [three-halvings-2026-12-12](../research_directions/three-halvings-2026-12-12/README.md) | 17 | 4, 6, 9 |
| [trajectory-bridges](../research_directions/trajectory-bridges/README.md) | 23 | 5 |
| [tree-approximation-plan](../research_directions/tree-approximation-plan/README.md) | 8 | 5; 7 |

## 10.3. Original arithmetic and termination program

| Component and entry point | Files | Guide |
|---|---:|---|
| [actual_parity](../collatz_ordinal/actual_parity/README.md) | 101 | 4; 5; 7 |
| [adaptive_dependencies](../collatz_ordinal/adaptive_dependencies/REPORT.md) | 7 | 7; 8 |
| [adaptive_families](../collatz_ordinal/adaptive_families/RESULTS.md) | 6 | 7; 8 |
| [arithmetic](../collatz_ordinal/arithmetic/RESULTS.md) | 6 | 7; 8 |
| [arithmetic_reductions](../collatz_ordinal/arithmetic_reductions/POLYNOMIAL.md) | 17 | 4; 5; 7 |
| [arithmetic_rounds](../collatz_ordinal/arithmetic_rounds/README.md) | 66 | 4; 5; 7 |
| [bounded_call_ranks](../collatz_ordinal/bounded_call_ranks/RESULTS.md) | 6 | 7; 8 |
| [call_height](../collatz_ordinal/call_height/REPORT.md) | 6 | 7; 8 |
| [connector_tail_arithmetic](../collatz_ordinal/connector_tail_arithmetic/RESULTS.md) | 6 | 7; 8 |
| [connector_tail_density](../collatz_ordinal/connector_tail_density/DENSITY.md) | 6 | 6; 7 |
| [connector_tails](../collatz_ordinal/connector_tails/REPORT.md) | 7 | 7; 8 |
| [counterexample_search](../collatz_ordinal/counterexample_search/theory/RESULTS.md) | 71 | 7; 8 |
| [coverage_continuation](../collatz_ordinal/coverage_continuation/REPORT.md) | 29 | 7; 8 |
| [cycle12_review](../collatz_ordinal/cycle12_review/INDEPENDENT_REVIEW.md) | 6 | 7; 8 |
| [even_connector](../collatz_ordinal/even_connector/REPORT.md) | 7 | 7; 8 |
| [even_connector_arithmetic](../collatz_ordinal/even_connector_arithmetic/RESULTS.md) | 6 | 7; 8 |
| [even_connector_density](../collatz_ordinal/even_connector_density/DENSITY.md) | 6 | 6; 7 |
| [expository_foundations](../collatz_ordinal/expository_foundations/README.md) | 24 | 7; 8 |
| [formal](../collatz_ordinal/formal/FORMAL_RESULTS.md) | 16 | 7; 8 |
| [formal_cycle10](../collatz_ordinal/formal_cycle10/FORMAL_RESULTS_CYCLE10.md) | 30 | 7; 8 |
| [formal_cycle11](../collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md) | 31 | 7; 8 |
| [formal_cycle2](../collatz_ordinal/formal_cycle2/FORMAL_RESULTS_CYCLE2.md) | 18 | 7; 8 |
| [formal_cycle3](../collatz_ordinal/formal_cycle3/FORMAL_RESULTS_CYCLE3.md) | 18 | 7; 8 |
| [formal_cycle4](../collatz_ordinal/formal_cycle4/FORMAL_RESULTS_CYCLE4.md) | 20 | 7; 8 |
| [formal_cycle5](../collatz_ordinal/formal_cycle5/FORMAL_RESULTS_CYCLE5.md) | 20 | 7; 8 |
| [formal_cycle6](../collatz_ordinal/formal_cycle6/FORMAL_RESULTS_CYCLE6.md) | 19 | 7; 8 |
| [formal_cycle7](../collatz_ordinal/formal_cycle7/FORMAL_RESULTS_CYCLE7.md) | 25 | 7; 8 |
| [formal_cycle8](../collatz_ordinal/formal_cycle8/FORMAL_RESULTS_CYCLE8.md) | 27 | 7; 8 |
| [formal_cycle9](../collatz_ordinal/formal_cycle9/FORMAL_RESULTS_CYCLE9.md) | 25 | 7; 8 |
| [integration](../collatz_ordinal/integration/RESULTS.md) | 4 | 7; 8 |
| [integration_cycle2](../collatz_ordinal/integration_cycle2/RESULTS.md) | 6 | 7; 8 |
| [integration_cycle3](../collatz_ordinal/integration_cycle3/RESULTS.md) | 5 | 7; 8 |
| [integration_cycle4](../collatz_ordinal/integration_cycle4/RESULTS.md) | 5 | 7; 8 |
| [multi_burst](../collatz_ordinal/multi_burst/REPORT.md) | 7 | 7; 8 |
| [multi_burst_arithmetic](../collatz_ordinal/multi_burst_arithmetic/RESULTS.md) | 6 | 7; 8 |
| [multi_burst_density](../collatz_ordinal/multi_burst_density/DENSITY.md) | 6 | 6; 7 |
| [obligations](../collatz_ordinal/obligations/RESULTS.md) | 6 | 7; 8 |
| [ordinals](../collatz_ordinal/ordinals/RESULTS.md) | 3 | 7; 8 |
| [parity_gap](../collatz_ordinal/parity_gap/README.md) | 18 | 4; 5; 7 |
| [phase_clipping](../collatz_ordinal/phase_clipping/REPORT.md) | 6 | 7; 8 |
| [rational_bridge](../collatz_ordinal/rational_bridge/REPORT.md) | 17 | 7; 8 |
| [rational_tail_progress](../collatz_ordinal/rational_tail_progress/README.md) | 19 | 7; 8 |
| [recursive_dependencies](../collatz_ordinal/recursive_dependencies/REPORT.md) | 8 | 7; 8 |
| [recursive_families](../collatz_ordinal/recursive_families/RESULTS.md) | 6 | 7; 8 |
| [repeated_transfer](../collatz_ordinal/repeated_transfer/RESULTS.md) | 6 | 7; 8 |
| [retained_target_progress](../collatz_ordinal/retained_target_progress/REPORT.md) | 24 | 7; 8 |
| [rewrite_cycle2](../collatz_ordinal/rewrite_cycle2/REPORT.md) | 6 | 7; 8 |
| [rewriting](../collatz_ordinal/rewriting/PEER_REVIEW.md) | 8 | 7; 8 |
| [sharpened_dependencies](../collatz_ordinal/sharpened_dependencies/REPORT.md) | 8 | 7; 8 |
| [sharpened_families](../collatz_ordinal/sharpened_families/RESULTS.md) | 6 | 7; 8 |
| [switching_barriers](../collatz_ordinal/switching_barriers/REPORT.md) | 6 | 7; 8 |
| [switching_families](../collatz_ordinal/switching_families/RESULTS.md) | 6 | 7; 8 |
| [switching_geometry](../collatz_ordinal/switching_geometry/RESULTS.md) | 7 | 7; 8 |
| [terminal_ladder_arithmetic](../collatz_ordinal/terminal_ladder_arithmetic/RESULTS.md) | 6 | 7; 8 |
| [terminal_ladders](../collatz_ordinal/terminal_ladders/DENSITY.md) | 12 | 7; 8 |
| [transport](../collatz_ordinal/transport/RESULTS.md) | 6 | 7; 8 |
| [two_burst](../collatz_ordinal/two_burst/REPORT.md) | 7 | 7; 8 |
| [two_burst_arithmetic](../collatz_ordinal/two_burst_arithmetic/RESULTS.md) | 6 | 7; 8 |

## 10.4. Report and report history

| Component and entry point | Files | Guide |
|---|---:|---|
| [research_report](../research_report/README.md) | 13 | all |
| [history](../research_report/history/README-2026-12-07.md) | 44 | 8; 9 |
| [sections](../research_report/sections/actual_parity.tex) | 191 | all |

## 10.5. Historical archive

| Component and entry point | Files | Guide |
|---|---:|---|
| [historical](../historical/README.md) | 53 | 8; 9 |
| [branch-consolidation-2026-12-08](../historical/branch-consolidation-2026-12-08/README.md) | 10 | 8; 9 |
| [branch-plans-2026-12-08](../historical/branch-plans-2026-12-08/README.md) | 6 | 8; 9 |
| [output](../historical/output/pdf/Collatz_One_Page_Overview.pdf) | 1 | 8; 9 |
| [research_overview](../historical/research_overview/build_overview.py) | 1 | 8; 9 |
| [verification](../historical/verification/arithmetic_experiments.log) | 8 | 8; 9 |
| [verification_cycle10](../historical/verification_cycle10/baseline_preservation.json) | 8 | 8; 9 |
| [verification_cycle11](../historical/verification_cycle11/baseline_preservation.json) | 10 | 8; 9 |
| [verification_cycle12](../historical/verification_cycle12/baseline_preservation.json) | 9 | 8; 9 |
| [verification_cycle2](../historical/verification_cycle2/baseline_preservation.json) | 11 | 8; 9 |
| [verification_cycle3](../historical/verification_cycle3/baseline_preservation.json) | 11 | 8; 9 |
| [verification_cycle4](../historical/verification_cycle4/baseline_preservation.json) | 10 | 8; 9 |
| [verification_cycle5](../historical/verification_cycle5/adaptive_dependency_experiments.log) | 6 | 8; 9 |
| [verification_cycle6](../historical/verification_cycle6/baseline_preservation.json) | 6 | 8; 9 |
| [verification_cycle7](../historical/verification_cycle7/baseline_preservation.json) | 8 | 8; 9 |
| [verification_cycle8](../historical/verification_cycle8/baseline_preservation.json) | 6 | 8; 9 |
| [verification_cycle9](../historical/verification_cycle9/baseline_preservation.json) | 6 | 8; 9 |

## 10.6. Additional components

| Component and entry point | Files | Guide |
|---|---:|---|
| [complex-explorer](../complex-explorer/README.md) | 3 | 8 |
| [lean](../lean/README.md) | 143 | 2, 4, 6, 7, 9 |
| [tools](../tools/check_consolidation.py) | 4 | 9 |

# 11. Report result register

The input graph of the 13 December report contains **192 TeX files**, **544 statement environments** and **520 proof environments**. Definitions, examples and remarks are included among statements; these counts are not theorem or verification counts.

This index preserves names, labels and source locations. [report_results.json](report_results.json) additionally contains the complete original TeX of every indexed statement and proof, at the baseline commit. It does not promote conditional implications, observations or definitions to unconditional theorems. Read the surrounding source for notation and hypotheses.

## 11.1. sufficient arithmetic

[Complete source](../research_report/sections/sufficient_arithmetic.tex).

- **Lemma: Least dyadic lift and canonical representative.** `smerger:projection`.
- **Theorem: Unbounded one-run merger family.** `smerger:runfamily`.
- **Corollary: Exact density of the proved rule union.** `smerger:rundensity`.
- **Proposition: Nonempty intersections at every length.** `smerger:crtintersection`.

## 11.2. sufficient expanding

[Complete source](../research_report/sections/sufficient_expanding.tex).

- **Theorem: Exact cylinders for arbitrarily many expanding returns.** `sufficientexpanding:cylinders`.
- **Theorem: Five explicit expanding-endpoint merger families.** `sufficientexpanding:mergers`.

## 11.3. sufficient ascent

[Complete source](../research_report/sections/sufficient_ascent.tex).

- **Proposition: The free-digit threshold.** `sufficientascent:baseline`.
- **Proposition: The exact ambient-count requirement.** `sufficientascent:transfer`.
- **Proposition: Initial odd runs limit uniform growth exponents.** `sufficientascent:obstruction`.

## 11.4. residual inverse

[Complete source](../research_report/sections/residual_inverse.tex).

- **Theorem: Odd-inversion barrier near the least member of $S$.** `sresidual:depth`.
- **Theorem: An unbounded inverse family in the residual class.** `sresidual:family`.
- **Corollary: Intersection at every expanding depth.** `sresidual:intersection`.

## 11.5. residual exits

[Complete source](../research_report/sections/residual_exits.tex).

- **Theorem: A descending refinement of every exit word.** `sufficientresidualdynamics:refinements`.
- **Proposition: A necessary post-exit merger length.** `sufficientresidualdynamics:length`.

## 11.6. growing switch exclusion

[Complete source](../research_report/sections/growing_switch_exclusion.tex).

- **Lemma: Uniform finite-block calibration.** `grow:finite-rotation`, `grow:rotation-bounds`.
- **Theorem: Sharp maximum of the growing switch family.** `grow:sharp-maximum`, `grow:maximum`, `grow:maximum-loss`.
- **Theorem: Uniform central-band exclusion.** `grow:effective-exclusion`.
- **Corollary: Restriction on an actual critical survivor.** `grow:actual-restriction`.
- **Corollary: The exclusion precedes the declared cut.** `grow:declared-cut`, `grow:cut-bound`.
- **Lemma: Uniform rotation averages.** `grow:uniform-rotation`, `grow:uniform-remainder`.
- **Theorem: Both sides of the formal one-third threshold.** `grow:one-third`, `grow:formal-near`.
- **Proposition: Source-dependent constant-run cost.** `grow:run-complexity`, `grow:run-bound`.
- **Proposition: Short returns and changes of coefficient sign.** `grow:return-switches`, `grow:sign-counts`.
- **Proposition: Actual near-target paths escaping a fixed dictionary.** `grow:occupation-obstruction`.

## 11.7. interrupted envelopes

[Complete source](../research_report/sections/interrupted_envelopes.tex).

- **Proposition: Clipped attained maximum.** `envnew:clipped-maximum`, `envnew:clipped-formula`.
- **Theorem: Closed maximum with a source-sized allowance.** `envnew:initial-maximum`, `envnew:initial-maximum-formula`, `envnew:initial-loss`.
- **Theorem: Uniform exclusion for every allowed initial cap.** `envnew:initial-exclusion`.
- **Corollary: Necessary exit and the declared cut.** `envnew:initial-exit`, `envnew:necessary-cap-exit`.
- **Theorem: Attained maximum over an interrupted family.** `envnew:interrupted-maximum`, `envnew:interrupted-maximum-formula`.
- **Theorem: Central-band exclusion for a declared schedule.** `envnew:interrupted-exclusion`, `envnew:interrupted-threshold`, `envnew:integer-threshold`.
- **Corollary: Linearly many restarts inside the original cut.** `envnew:restart-budget`, `envnew:linear-restarts`.
- **Theorem: Asymptotic threshold for a specified sublinear schedule bound.** `envnew:asymptotic`.
- **Theorem: Necessary weighted occupation profile.** `envnew:weighted-occupation`, `envnew:weighted-count`.
- **Corollary: Nested actual occupation intervals.** `envnew:actual-occupation`, `envnew:actual-occupation-count`.
- **Lemma: Universal affine Diophantine separation.** `envnew:affine-separation`, `envnew:affine-bound`.
- **Theorem: All-return variation and necessary sign changes.** `envnew:sign-changes`, `envnew:span-variation`, `envnew:sign-count-exact`, `envnew:sign-count-linear`.
- **Proposition: A formal central-band profile with many scattered slots.** `envnew:scattered-limit`, `envnew:scattered-count`.

## 11.8. source cover dynamics

[Complete source](../research_report/sections/source_cover_dynamics.tex).

- **Theorem: Pairwise order under a height budget.** `ordnew:order`, `ordnew:budget`, `ordnew:pair-order`.
- **Corollary: Order rigidity of the prescribed guarded prefix.** `ordnew:contract-order`, `ordnew:distinct`.
- **Corollary: Strict actual extrema forced by loss failure.** `ordnew:extrema`, `ordnew:extrema-count`.
- **Proposition: A rank-rigid two-type counterfamily.** `ordnew:two-types`, `ordnew:two-type-turns`.

## 11.9. source cover geometry

[Complete source](../research_report/sections/source_cover_geometry.tex).

- **Theorem: Exact coverage capacity and occupation bridge.** `covnew:capacity`, `covnew:capacity-occupation`.
- **Proposition: Canonical full-prefix partition.** `covnew:greedy`.
- **Theorem: Exact interrupted-cover score.** `covnew:score`, `covnew:score-recurrence`, `covnew:score-value`, `covnew:source-target`.
- **Proposition: Capacity and block-length obstruction.** `covnew:slack-one`, `covnew:slack-one-capacity`.

## 11.10. source cover prime escape

[Complete source](../research_report/sections/source_cover_prime_escape.tex).

- **Lemma: Fixed nonzero return defects.** `primenew:unit-count`.
- **Lemma: Bounded zero-defect chains.** `primenew:zero-chain`.
- **Theorem: Effective simultaneous prime escape.** `primenew:escape`, `primenew:escape-count`.
- **Corollary: Growing prime pools.** `primenew:growing-pools`, `primenew:liminf`.
- **Lemma: Many short nonzero returns.** `primenew:short-count`, `primenew:short-density`.
- **Theorem: Effective shallow prime-support growth.** `primenew:support-growth`, `primenew:parameter-support`.

## 11.11. source occupation arithmetic

[Complete source](../research_report/sections/source_occupation_arithmetic.tex).

- **Theorem: An unconditional recursion for the actual odd clock.** `earlynew:time-recursion`, `earlynew:recursion`.
- **Theorem: A growing source-sensitive shallow-free prefix.** `earlynew:window`, `earlynew:shallow-free`.
- **Corollary: A certificate using only the bits of the parameter.** `earlynew:integer-window`, `earlynew:integer-window-formula`.
- **Corollary: The immediate slack-one profile is not actual.** `earlynew:immediate-exclusion`.

## 11.12. source occupation ramps

[Complete source](../research_report/sections/source_occupation_ramps.tex).

- **Lemma: Bounded ramp to slack one.** `rampnew:ramp`, `rampnew:profile`.
- **Proposition: A delayed tail remains in the real band.** `rampnew:band`, `rampnew:band-window`.
- **Proposition: The delayed tail contributes no profitable cap.** `rampnew:score`, `rampnew:erase`.
- **Theorem: A formal obstruction after any short guarded prefix.** `rampnew:uniform`.
- **Corollary: Every pointwise constant-run bound still holds.** `rampnew:all-runs`.

## 11.13. source occupation carry

[Complete source](../research_report/sections/source_occupation_carry.tex).

- **Proposition: Exact cofactor and normalized-carry identities.** `carrynew:identity`, `carrynew:cofactor`, `carrynew:oddness`, `carrynew:telescoping`.
- **Theorem: Necessary carry growth and a conditional exclusion.** `carrynew:growth`, `carrynew:growth-bound`.
- **Lemma: Compact entry and linear normalized-carry growth.** `carrynew:compact-entry`, `carrynew:linear-tail`.
- **Theorem: A limitation of sublinear carry potentials.** `carrynew:potential-obstruction`.
- **Proposition: Inverse parameter precision at shallow visits.** `carrynew:precision`.
- **Proposition: Injective long windows.** `carrynew:long-windows`.

## 11.14. source occupation rank

[Complete source](../research_report/sections/source_occupation_rank.tex).

- **Theorem: Intrinsic rank must grow.** `ranknew:intrinsic`, `ranknew:rank-bound`.
- **Theorem: Finite coset-coverage bound.** `ranknew:coset-escape`, `ranknew:finite-escape`.
- **Corollary: A fraction of the selected visits must escape.** `ranknew:selected-fraction`, `ranknew:growth-budget`, `ranknew:escape-fraction`.
- **Corollary: Effective finite coverage contradiction.** `ranknew:finite-contradiction`, `ranknew:effective-threshold`.
- **Proposition: Zero chains when the all-one ratio is excluded.** `ranknew:zero-cosets`.

## 11.15. source upper dynamics

[Complete source](../research_report/sections/source_upper_dynamics.tex).

- **Lemma: A terminal budget and its backward refinement.** `earlyupper:budget`, `earlyupper:budget-formula`.
- **Theorem: Whole-window carry upper bound.** `earlyupper:carry`, `earlyupper:carry-upper`, `earlyupper:exponential`.
- **Corollary: Reciprocal moments and slack.** `earlyupper:moments`, `earlyupper:moment-formula`, `earlyupper:slack`.
- **Proposition: An integer window certificate.** `earlyupper:integer`, `earlyupper:integer-formula`.
- **Corollary: Upper bounds for the actual nonlinear correction.** `earlyupper:actual-correction`, `earlyupper:reciprocal-state`, `earlyupper:log-correction`.

## 11.16. source upper precision

[Complete source](../research_report/sections/source_upper_precision.tex).

- **Theorem: A cumulative valuation budget bounds carry.** `precisionnew:budget`, `precisionnew:budget-bound`.
- **Theorem: Actual stopped carry.** `precisionnew:stopped`, `precisionnew:stopped-bound`, `precisionnew:source-stopped`.
- **Proposition: Exact precision decoder.** `precisionnew:decoder`.

## 11.17. source upper transfer

[Complete source](../research_report/sections/source_upper_transfer.tex).

- **Proposition: Upper bound using the full central endpoint.** `uppernew:band-upper`, `uppernew:band-exact`, `uppernew:band-rational`.

## 11.18. source upper arithmetic

[Complete source](../research_report/sections/source_upper_arithmetic.tex).

- **Theorem: Adjacent-cofactor counting.** `cofnew:edge-count`, `cofnew:M`.
- **Theorem: Layerwise carry upper certificate.** `cofnew:upper`, `cofnew:layer`.
- **Corollary: An explicit certificate for \(m/60\).** `cofnew:sixty`, `cofnew:h3`, `cofnew:finite`.
- **Corollary: A positive fraction of covered pairs.** `cofnew:fraction`, `cofnew:fraction-bound`.

## 11.19. post stopping arithmetic

[Complete source](../research_report/sections/post_stopping_arithmetic.tex).

- **Theorem: Constant-slack residence.** `resnew:residence`, `resnew:residence-exact`, `resnew:residence-explicit`.
- **Corollary: Carry during constant residence.** `resnew:carry`, `resnew:carry-bound`, `resnew:post-stop-carry`.
- **Theorem: A shared dictionary across disjoint visits.** `resnew:shared`, `resnew:shared-count`, `resnew:shared-carry`.
- **Corollary: Actual exclusion of the complete ramp tail.** `resnew:ramp`.

## 11.20. post stopping renewal

[Complete source](../research_report/sections/post_stopping_renewal.tex).

- **Lemma: Automatic interior guards and exact next entry.** `renewalnew:entry`, `renewalnew:entry-formula`.
- **Theorem: Sharp block budget.** `renewalnew:block`, `renewalnew:Q`, `renewalnew:phi`, `renewalnew:block-upper`.
- **Theorem: Whole-cut and post-stop renewal ledgers.** `renewalnew:ledger`, `renewalnew:whole-ledger`, `renewalnew:later-ledger`, `renewalnew:source-ledger`.
- **Theorem: A certificate using only short renewals.** `renewalnew:short`, `renewalnew:short-upper`, `renewalnew:short-threshold`.
- **Proposition: Post-stop numerical redundancy.** `renewalnew:yu`.

## 11.21. post stopping precision

[Complete source](../research_report/sections/post_stopping_precision.tex).

- **Lemma: Sharp carry cost of a precision refinement.** `postprecision:refinement`, `postprecision:refinement-cost`.
- **Theorem: The same exponential bound at enlarged precision.** `postprecision:enlargement`, `postprecision:enlarged-bound`.

## 11.22. renewal depth budget

[Complete source](../research_report/sections/renewal_depth_budget.tex).

- **Lemma: Terminal phase price.** `depthnew:terminal-price`, `depthnew:phase-price`.
- **Theorem: Weighted terminal-depth ledger.** `depthnew:ledger`, `depthnew:weighted-ledger`.
- **Corollary: A sufficient weighted $m/60$ certificate.** `depthnew:m60`.
- **Corollary: The more permissive $m/29$ count.** `depthnew:m29`.
- **Corollary: A sufficient direct weighted budget.** `depthnew:weighted-direct`.

## 11.23. changing slack renewal

[Complete source](../research_report/sections/changing_slack_renewal.tex).

- **Theorem: Arbitrary-intercept mechanical residence.** `switchtail:mechanical`.
- **Lemma: Hit and joins.** `switchtail:join`.
- **Theorem: Both original real band edges.** `switchtail:band`.
- **Proposition: The earlier cap score and level tests.** `switchtail:score`.
- **Proposition: Linear expensive renewals.** `switchtail:renewals`.
- **Corollary: Actual exclusion of the full changing-slack tail.** `switchtail:exclusion`.
- **Proposition: Disjoint downward variation.** `switchtail:deep-count`.

## 11.24. changing slack arithmetic

[Complete source](../research_report/sections/changing_slack_arithmetic.tex).

- **Theorem: Exact Mersenne prehistory.** `switcharith:prehistory`.
- **Lemma: Terminal levels and one combined strip.** `switcharith:terminal`.
- **Theorem: One injective past dictionary for all expensive terminals.** `switcharith:injection`.
- **Corollary: Weighted dictionary form of the source target.** `switcharith:weighted`.
- **Theorem: Exact two-sided word class.** `switcharith:crt`.
- **Corollary: Capacity of a specified interval cover.** `switcharith:capacity`.
- **Proposition: Refinement of one fixed complete prefix.** `switcharith:nested`.

## 11.25. proof completion contract

[Complete source](../research_report/sections/proof_completion_contract.tex).

- **Theorem: Relative certificate closure.** `completionnew:closure`.
- **Proposition: A deep formal continuation with tiny carry.** `completionnew:deep-control`, `completionnew:carry`.

## 11.26. bounded entry arithmetic

[Complete source](../research_report/sections/bounded_entry_arithmetic.tex).

- **Lemma: Total downward variation.** `boundedcarry:variation`.
- **Theorem: A fixed-weight bound for deep entries.** `boundedcarry:fixedweights`.
- **Corollary: A growing cutoff.** `boundedcarry:growing`.
- **Lemma: Deep carry excess per unit of slack drop.** `boundedcarry:rho`.
- **Theorem: Hybrid carry ledger.** `boundedcarry:ledger`.
- **Corollary: A sufficient source target at depth seven.** `boundedcarry:target`.
- **Proposition: Internal words and the following guard.** `boundedcarry:vocabulary`.
- **Proposition: Precision at a bounded anchor.** `boundedcarry:precision`.

## 11.27. bounded entry dynamics

[Complete source](../research_report/sections/bounded_entry_dynamics.tex).

- **Lemma: Bounded entries after a short block.** `boundedgrammar:entry`.
- **Theorem: The exact free-phase vocabulary.** `boundedgrammar:vocabulary`.
- **Proposition: Short windows cannot give the full-strip target.** `boundedgrammar:capacity`.

## 11.28. bounded entry formal

[Complete source](../research_report/sections/bounded_entry_formal.tex).

- **Lemma: Two deterministic mark sites per block.** `boundedformal:sites`.
- **Theorem: Full real-band family with expensive short renewals.** `boundedformal:fallback`.
- **Lemma: Late entry and eleven possible offsets.** `boundedformal:late`.
- **Lemma: A collision determines distinct bits in descending order.** `boundedformal:triangular`.
- **Theorem: An exponential subfamily with injective long past words.** `boundedformal:injection`.

## 11.29. first block credit

[Complete source](../research_report/sections/first_block_credit.tex).

- **Lemma: The first complete block and its remaining variation.** `firstcredit:variation`.
- **Lemma: Endpoint domination.** `firstcredit:endpoint`.
- **Theorem: The first-block credit ledger.** `firstcredit:ledger`.
- **Lemma: Rational horizon envelopes.** `firstcredit:envelopes`.
- **Corollary: A conditional source target at weight 1500.** `firstcredit:target`.

## 11.30. source curvature

[Complete source](../research_report/sections/source_curvature.tex).

- **Lemma: Finite binomial remainder.** `sourcecurvature:binomial`.
- **Theorem: Exact source curvature.** `sourcecurvature:exact`.
- **Theorem: A common low-bit slope.** `sourcecurvature:slope`.
- **Corollary: Explicit short-word inverse.** `sourcecurvature:wordinverse`.
- **Proposition: Exact lifts with doubling precision.** `sourcecurvature:algorithm`.

## 11.31. source ramp exclusion

[Complete source](../research_report/sections/source_ramp_exclusion.tex).

- **Lemma: Exact valuation-three certificate.** `sourcebit:three-certificate`, `sourcebit:three-source-congruence`.
- **Theorem: Uniform exclusion of the marked family's common ramp.** `sourcebit:ramp-exclusion`.
- **Corollary: A high inverse bit before all later marks.** `sourcebit:ramp-high-bit`.

## 11.32. cutoff envelope

[Complete source](../research_report/sections/cutoff_envelope.tex).

- **Lemma: Two possible maximizing lengths.** `cutoff:maximum`.
- **Theorem: General-cutoff first-block ledger.** `cutoff:ledger`.
- **Lemma: Short endpoint and phase compensation.** `cutoff:phase`.
- **Corollary: A sufficient depth-nine source condition.** `cutoff:nine-target`.

## 11.33. cutoff source task

[Complete source](../research_report/sections/cutoff_source_task.tex).

- **Lemma: Completed weight forces incoming carry.** `cutoffsource:carrylower`.
- **Theorem: Height of the direct late-word target.** `cutoffsource:heighttheorem`.

## 11.34. cofactor potential

[Complete source](../research_report/sections/cofactor_potential.tex).

- **Proposition: Exact first-departure precision.** `shiftpotential:precision`.
- **Proposition: Bounded residence of a neutral run.** `shiftpotential:neutralrun`.
- **Theorem: Normalized ratio precision and height.** `shiftpotential:height`.

## 11.35. cofactor elimination

[Complete source](../research_report/sections/cofactor_elimination.tex).

- **Proposition: Scope of exact linear cancellation.** `sourceelimination:linear`.
- **Theorem: The exact lattice of surviving combinations.** `sourceelimination:lattice`.

## 11.36. cofactor certificate

[Complete source](../research_report/sections/cofactor_certificate.tex).

- **Proposition: Nonzero small-combination bound.** `sourcecombination:nonzero`.
- **Theorem: A sufficient actual-source rejection certificate.** `sourcecombination:certificate`.

## 11.37. precision lattice

[Complete source](../research_report/sections/precision_lattice.tex).

- **Theorem: Exact precision-constrained lattice.** `precisionlattice:exact`.

## 11.38. precision geometry

[Complete source](../research_report/sections/precision_geometry.tex).

- **Proposition: An elementary short vector and its parity.** `precisiongeometry:pigeonhole`.
- **Theorem: Sharp universal bound with an odd source coefficient.** `precisiongeometry:oddnorm`.
- **Lemma: The source cut excludes zero in the pigeonhole box.** `precisiongeometry:nonzero`.

## 11.39. precision selection

[Complete source](../research_report/sections/precision_selection.tex).

- **Lemma: Eligible anchors in a weight violation.** `precisionselection:eligible`.
- **Proposition: Direct pair certificate.** `precisionselection:directpair`.

## 11.40. endpoint exposure

[Complete source](../research_report/sections/endpoint_exposure.tex).

- **Theorem: Full-exposure conditional carry budget.** `fullexposure:budget`.
- **Corollary: Distinct cutoff-nine full-exposure alternative.** `fullexposure:cutoff`.

## 11.41. endpoint band

[Complete source](../research_report/sections/endpoint_band.tex).

- **Proposition: Required carry in the central band.** `endpointband:carry`.
- **Theorem: Reduced height of an alternative-candidate ratio.** `endpointband:height`.

## 11.42. endpoint selection

[Complete source](../research_report/sections/endpoint_selection.tex).

- **Lemma: Many eligible terminal anchors.** `endpointselection:count`.
- **Lemma: Nonzero generic vector at a late anchor.** `endpointselection:nonzero`.

## 11.43. background dyadic

[Complete source](../research_report/sections/background_dyadic.tex).

- **Lemma: The reduced denominator under one step.** `bgdyadic:denominators`.
- **Proposition: Finite parity cylinders.** `bgdyadic:cylinders`, `bgdyadic:cylinder-residue`.
- **Theorem: Parity conjugacy and exact distance.** `bgdyadic:conjugacy`, `bgdyadic:conjugacy-equations`.
- **Proposition: Rationality of a binary expansion.** `bgdyadic:binary-rationality`.
- **Proposition: What rationality of the code means.** `bgdyadic:orbit-rationality`, `bgdyadic:rational-image`.

## 11.44. guarded descent

[Complete source](../research_report/sections/guarded_descent.tex).

- **Definition: Reduction certificate and coverage.** `red:certificate`.
- **Proposition: Strong-induction closure.** `red:induction`, `smaller:coalescence`, `limits:interval`.
- **Proposition: Minimality distinguishes the two exclusions.** `limits:minimum`.
- **Lemma: Unique parity cylinder.** `cert:parity`, `cert:affine`.
- **Definition: Inverse word map.** `cert:inverse-map`, `constraint:coordinates`.
- **Lemma: Inverse admissibility.** `cert:inverse`.
- **Theorem: Soundness and pointwise completeness.** `cert:sound-complete`.

## 11.45. background termination

[Complete source](../research_report/sections/background_termination.tex).

- **Proposition: Natural ranks and terminating recursion.** `bgtermination:natural`.

## 11.46. rational coverage

[Complete source](../research_report/sections/rational_coverage.tex).

- **Theorem: Totality and soundness of the rational generator.** `rat:total`, `rat:intertwining`.
- **Theorem: Exact image of the positive integer terminating basin.** `rat:coverage`, `rat:image`.
- **Theorem: Exact index depth.** `rat:exact-depth`, `rat:level`.
- **Theorem: A necessary cost of exhaustive index coverage.** `rat:sparse-indices`, `rat:index-sparsity`.
- **Theorem: Natural rank for denominator clearing.** `rat:denominator-clear`, `rat:clearing-steps`.
- **Proposition: Exact denominator-three criterion.** `rat:denominator-three`, `rat:classical-generator`.

## 11.47. tree approximation

[Complete source](../research_report/sections/tree_approximation.tex).

- **Proposition: Approximation and the exact stabilization obligation.** `treeapprox:stabilization`.
- **Proposition: Only three terminal anchors.** `treeapprox:anchors`, `treeapprox:anchor-index`, `treeapprox:anchor-source`, `treeapprox:denominator-precision`.
- **Corollary: What an integral tree approximant certifies.** `treeapprox:finite-hit`.

## 11.48. selectors

[Complete source](../research_report/sections/selectors.tex).

- **Definition: Frozen base selector.** `hier:base`.
- **Theorem: Independent totality and soundness.** `hier:totality`.
- **Theorem: Completeness relative to a finite descent witness.** `hier:relative`, `hier:union`.
- **Theorem: Separation for the frozen hierarchy.** `hier:strict`.

## 11.49. actual phases

[Complete source](../research_report/sections/actual_phases.tex).

- **Lemma: Closed-phase arithmetic bound.** `phase:conditional`.
- **Proposition: Actual phase bound.** `phase:square`, `phase:square-bound`.
- **Theorem: Least-crossing phase clipping.** `phase:clipping`, `phase:least`, `phase:clip-bound`, `phase:success`.
- **Proposition: Finite rank for phase calls.** `phase:call-rank`.
- **Theorem: Finite-budget maximal-phase completeness.** `phase:budget-complete`.

## 11.50. structured families

[Complete source](../research_report/sections/structured_families.tex).

- **Lemma: Exact shadow length.** `structured:shadow`, `structured:shadow-identity`.
- **Theorem: Uniform descent transfer.** `structured:descent-transfer`, `structured:center-cutoff`.
- **Corollary: A dichotomy for families approaching a center.** `structured:dichotomy`.
- **Proposition: Deciding contraction from a supplied cycle.** `structured:eventual-cycle`.
- **Theorem: Certified patterned families.** `structured:pattern-exclusions`, `structured:motif-family`.
- **Proposition: Complete-tail classification in the residual families.** `structured:complete-tails`.
- **Proposition: An infinite $1100$ obstruction.** `structured:reset-obstruction`, `structured:reset-further-endpoint`.

## 11.51. smaller obligations

[Complete source](../research_report/sections/smaller_obligations.tex).

- **Definition: One-odd-run inverse.** unlabelled.
- **Theorem: Exact finite inversion in the one-odd-run template.** `smaller:inverse-decision`, `smaller:inverse`, `smaller:inverse-cutoff`.
- **Theorem: An infinite obstruction to all smaller one-phase ancestors.** `smaller:explicit-obstruction`.
- **Theorem: Necessary window for a smaller one-phase merger.** `smaller:forward-window`, `smaller:forward-constraints`, `smaller:forward-cutoff`.
- **Proposition: Necessary odd depth of a smaller ancestor.** `smaller:ternary-depth`.
- **Theorem: Finite certificates strengthen the ternary-depth bound.** `smaller:certified-depth`, `smaller:depth-test`.

## 11.52. background approximation

[Complete source](../research_report/sections/background_approximation.tex).

- **Lemma: A nonzero integer cannot be too small and too divisible.** `bgapprox:integer-bound`, `bgapprox:cleared-bound`.
- **Lemma: Two power valuations used in the report.** `bgapprox:unit-powers`.
- **Lemma: Determinant and approximation error.** `bgapprox:cf-determinant`.
- **Lemma: Simple-root lifting and exact distance.** `bgapprox:hensel-lemma`, `bgapprox:hensel-distance`.
- **Lemma: Height of the inverse polynomial's roots.** `bgapprox:root-height`.

## 11.53. background reconstruction

[Complete source](../research_report/sections/background_reconstruction.tex).

- **Lemma: Bounded reconstruction height and exact recovery.** `bgapprox:reconstruction-height`.

## 11.54. arithmetic reductions

[Complete source](../research_report/sections/arithmetic_reductions.tex).

- **Proposition: Exact integer reduction test.** `arith:integer-test`, `arith:integer-margin`.
- **Theorem: Uniform smaller-source merger.** `arith:uniform`, `arith:uniform-guard`, `arith:uniform-source`, `arith:uniform-paths`.
- **Theorem: Complete two-phase minimum-source decision.** `arith:two-phase`, `arith:intermediate-bound`.
- **Theorem: Checkpoint ternary-depth bound.** `arith:checkpoint-depth`, `arith:checkpoint-basic-bound`.
- **Theorem: Finite certificates strengthen the checkpoint bound.** `arith:checkpoint-strength`, `arith:strength-test`.
- **Theorem: No early one-odd-run merger after a Mersenne ascent.** `arith:delay`, `arith:delay-test`.
- **Proposition: Collapse at the first completed Mersenne phase.** `arith:first-checkpoint`.

## 11.55. arithmetic approximation

[Complete source](../research_report/sections/arithmetic_approximation.tex).

- **Definition: Residual anchors and fixed shadows.** unlabelled.
- **Theorem: Anchor depth and uniqueness.** `approx:anchor-depth`.
- **Theorem: Restrictions on variable word descriptions.** `approx:word-families`.
- **Theorem: Deficit and surplus classification.** `approx:two-phase-classification`, `approx:exact-slope`, `approx:surplus`.
- **Definition: Ternary exponent centers.** unlabelled.
- **Theorem: Truncation and uniform exclusions.** `approx:centers`.
- **Theorem: Uniform growth of the first even run.** `approx:yu`, `approx:yu-growth`.
- **Theorem: Fixed boundary bands.** `approx:boundary`, `approx:boundary-congruence`.
- **Theorem: Algebraic degree versus required inverse depth.** `approx:algebraic-bands`, `approx:degree-cone`.
- **Theorem: Short cofactor inverse words.** `approx:cofactor`.
- **Definition: First coefficient crossing and its threshold.** unlabelled.
- **Theorem: Conditional descent with a polynomial exception bound.** `approx:crossing`, `approx:polynomial-threshold`, `approx:crossing-budget`.
- **Proposition: Exact finite-budget envelope.** `approx:envelope`.

## 11.56. background density

[Complete source](../research_report/sections/background_density.tex).

- **Lemma: An elementary parity-count bound.** `bgdensity:count`.
- **Theorem: Almost every integer has a first descent.** `bgdensity:descent`, `bgdensity:finite`.

## 11.57. rational constraints

[Complete source](../research_report/sections/rational_constraints.tex).

- **Theorem: Exact distinct-odd product bound.** `constraint:sixth-power`, `constraint:product`, `constraint:integer-bound`.
- **Corollary: Descent or an odd-state repetition.** `constraint:descent-or-repeat`.
- **Theorem: Exact filtered product and a ninth-power bound.** `constraint:ninth-power`, `constraint:filtered-product`, `constraint:ninth-integer-bound`.
- **Theorem: Expansion records forced by distinct integer states.** `constraint:multiplier-record-bound`, `constraint:global-record-bound`, `constraint:target-record-bound`.
- **Theorem: Finite upper-cap alternative and multiplier-band exit.** `constraint:band-exit`, `constraint:band-root-bounds`.
- **Corollary: Bounded cumulative multipliers characterize periodicity.** `constraint:multiplier-periodicity`.

## 11.58. actual parity

[Complete source](../research_report/sections/actual_parity.tex).

- **Definition: Canonical residual tail.** unlabelled.
- **Theorem: Exact initial word and tail crossing.** `parity:checkpoint`, `parity:crossing`.
- **Theorem: Actual parity parameterization.** `parity:isometry`.
- **Lemma: Robust multiplier criterion.** `parity:robust-multiplier`.
- **Theorem: Linear tail-balance criterion.** `parity:balance`, `parity:balance-target`.
- **Proposition: Uniform repetition restriction.** `parity:repetition`.

## 11.59. parity gap

[Complete source](../research_report/sections/parity_gap.tex).

- **Definition: Odd excess.** unlabelled.
- **Proposition: Certified finite window.** `gap:finite-excess`, `gap:excess`.
- **Corollary: A sufficient endpoint extension.** `gap:endpoint`, `gap:endpoint-target`.
- **Proposition: Late repetitions and accumulated description.** `gap:description`, `gap:late-bound`, `gap:description-bound`.

## 11.60. background words

[Complete source](../research_report/sections/background_words.tex).

- **Theorem: One-sided Morse--Hedlund theorem.** `bgwords:morse-hedlund`.
- **Proposition: Counts and complexity of mechanical words.** `bgwords:mechanical`.
- **Lemma: Commuting words.** `bgwords:commutation`.
- **Lemma: Cube-freeness.** `bgwords:cube-free`.
- **Lemma: Exact error and functional lifting.** `bgwords:pade-error`, `bgwords:exact-pade-error`.

## 11.61. structured word obstruction

[Complete source](../research_report/sections/structured_word_obstruction.tex).

- **Theorem: Pad\'e exclusion of an aperiodic expanding word.** `gap:pade`, `gap:seed`.
- **Corollary: Paired-block family.** `gap:paired-blocks`.
- **Proposition: Finite agreement bound.** `gap:overlap`.

## 11.62. rational tails

[Complete source](../research_report/sections/rational_tails.tex).

- **Definition: Rational approximation certificate.** `tails:certificate`.
- **Theorem: All binary multiplier parameters.** `tails:universal-product`.
- **Theorem: Binary Thue--Morse rationality classification.** `tails:classification`.
- **Theorem: Four-length disagreement.** `tails:four-length`.
- **Theorem: Uniform replacement deadline.** `tails:replacements`.
- **Corollary: Hamming separation.** `tails:hamming`, `tails:hamming-bound`.
- **Theorem: Valuation-substitution codes.** `tails:ruler`.
- **Theorem: Factor complexity of a rational parity word.** `tails:complexity`, `tails:complexity-bound`.
- **Theorem: Finite low-complexity descent criterion.** `tails:finite-complexity`.

## 11.63. paper173 descent

[Complete source](../research_report/sections/paper173_descent.tex).

- **Theorem: Finite descent from local complexity, Weaver.** `p173:finite`.
- **Corollary: Superlinear complexity of aperiodic rational orbits.** `p173:superlinear`.
- **Corollary: Finite lower complexity ratio forces irrationality.** `p173:irrationality`.
- **Proposition: Biased finite words with many distinct factors.** `p173:biased-proposition`.

## 11.64. paper173 application

[Complete source](../research_report/sections/paper173_application.tex).

- **Proposition: Applying FT at the checkpoint.** `p173app:checkpoint`, `p173app:height-sandwich`.
- **Proposition: Applying FT directly to \(N_r\).** `p173app:direct`.

## 11.65. paper173 effective runs

[Complete source](../research_report/sections/paper173_effective_runs.tex).

- **Lemma: Uniform bound for a constant run after any prefix.** `p173effrun:run`, `p173effrun:run-bound`.
- **Theorem: Effective odd-run count at every horizon.** `p173effrun:count`, `p173effrun:count-bound`, `p173effrun:rate`.
- **Corollary: An explicit deadline for any fixed number of odd runs.** `p173effrun:first-runs`, `p173effrun:first-deadline`.

## 11.66. paper173 interface

[Complete source](../research_report/sections/paper173_interface.tex).

- **Proposition: A fixed-coordinate obstruction.** `p173int:interface`, `p173int:gap`, `p173int:telescope`.
- **Proposition: An exact-checkpoint countermodel to height-only grouping.** `p173int:countermodel`, `p173int:recurrence`, `p173int:counter-telescope`.
- **Lemma: Height does not imply membership in a sequence field.** `p173int:field`.

## 11.67. first passage offsets

[Complete source](../research_report/sections/first_passage_offsets.tex).

- **Proposition: Exact renewal and offset identities.** `passage:identities`, `passage:valuation-target`, `passage:offset-identity`, `passage:three-adic-source`.
- **Theorem: Fixed-total primitive Fourier decay.** `passage:fixed-sum`, `passage:fixed-sum-bound`.

## 11.68. conductor corollary

[Complete source](../research_report/sections/conductor_corollary.tex).

- **Corollary: Uniform decay at every conductor.** `passage:all-conductors`.
- **Corollary: Superpolynomial bounds on individual atoms.** `passage:atoms`.

## 11.69. paired bridges

[Complete source](../research_report/sections/paired_bridges.tex).

- **Definition: Pair-total bridge.** unlabelled.
- **Theorem: A cyclic bridge occupies at least one rotation.** `passage:bridge`.
- **Theorem: Buffered real affine passage in the final ten steps.** `passage:buffered`.
- **Corollary: Primitive Fourier decay on the bridge subensemble.** `passage:bridge-fourier`.

## 11.70. conditional obstructions

[Complete source](../research_report/sections/conditional_obstructions.tex).

- **Proposition: A support obstruction to conditional smoothing.** `passage:tv-obstruction`, `passage:tv-support`.
- **Proposition: A nonvanishing primitive coefficient.** `passage:low-mean`, `passage:low-mean-bound`.
- **Proposition: An exact source filter.** `passage:source-filter`, `passage:source-congruence`.

## 11.71. source cylinders core

[Complete source](../research_report/sections/source_cylinders_core.tex).

- **Theorem: Exact partial-source factorization.** `sourcecyl:factorization`, `sourcecyl:form`, `sourcecyl:mass`.
- **Proposition: Offset translation and rational restart.** `sourcecyl:translation`, `sourcecyl:delta`, `sourcecyl:translated`, `sourcecyl:restart`.
- **Corollary: Uniform decay after a partial source filter.** `sourcecyl:fourier`, `sourcecyl:fourier-bound`.
- **Corollary: A uniform linear amount of source information.** `sourcecyl:linear`.
- **Proposition: An explicit high-conductor obstruction.** `sourcecyl:barrier`, `sourcecyl:barrier-bound`.
- **Example: Failure at the full conductor with both means two.** `sourcecyl:finite-counterexample`, `sourcecyl:finite-bound`.

## 11.72. source logarithmic precision

[Complete source](../research_report/sections/source_logarithmic_precision.tex).

- **Theorem: Every conductor after logarithmic source precision.** `sourcecyl:logarithmic`, `sourcecyl:logarithmic-bound`.

## 11.73. source equidistribution

[Complete source](../research_report/sections/source_equidistribution.tex).

- **Theorem: Real-size equidistribution of exact sources.** `sourcecyl:source-equidistribution`, `realsource:discrepancy`.
- **Corollary: Exact wrapped source law after a partial filter.** `sourcecyl:wrapped-source`, `realsource:wrapped-identity`, `realsource:unwrapped-upper`.
- **Corollary: Unwrapped sources after logarithmic source precision.** `sourcecyl:unwrapped-source`, `realsource:conditional-discrepancy`.

## 11.74. exact source descent

[Complete source](../research_report/sections/exact_source_descent.tex).

- **Corollary: Descent of almost all exact source representatives.** `sourcecyl:ensemble-descent`, `sourcecyl:descent-exponential`, `sourcecyl:descent-conditioned`.

## 11.75. height selection and debt

[Complete source](../research_report/sections/height_selection_and_debt.tex).

- **Proposition: Height is a complete source selector.** `height:selection`, `height:exact-mass`.
- **Corollary: An unavoidable discrepancy at the selected height.** `height:granularity`.
- **Example: The boundary persists at adjusted mean two.** `height:mean-two`.
- **Theorem: No descent bounds the remaining height debt.** `height:debt`, `height:endpoint-bound`, `height:debt-bound`.
- **Example: Actual residual contraction with unpaid target debt.** `height:residual-example`.

## 11.76. residual carry pruning

[Complete source](../research_report/sections/residual_carry_pruning.tex).

- **Lemma: No offset exception within the linear budget.** `carryprune:budget`.
- **Proposition: Exact guarded-source equivalence.** `carryprune:barrier`, `carryprune:barrier-condition`.
- **Proposition: Sharp formal bound at a fixed total.** `carryprune:formal-maximum`.
- **Lemma: Twelve-step rotation bound.** `carryprune:twelve`, `carryprune:twelve-value`.
- **Theorem: Improved guarded offset cap.** `carryprune:cap`, `carryprune:cap-formula`.

## 11.77. carry lifting

[Complete source](../research_report/sections/carry_lifting.tex).

- **Proposition: Terminal suffix and carry digits.** `carrylift:suffix`, `carrylift:carryresidue`.
- **Proposition: Exact backward lift of a fixed suffix.** `carrylift:backward`.
- **Proposition: Exact grid and finite lifting.** `carrylift:crt`, `carrylift:grid`, `carrylift:spacing`.

## 11.78. residual bridge problem

[Complete source](../research_report/sections/residual_bridge_problem.tex).

- **Proposition: Exact extrema after a source cylinder.** `residualexact:censoredextrema`, `residualexact:feasible`, `residualexact:hull`.
- **Theorem: An interval obstruction with thirteen steps left.** `residualexact:thirteen`.
- **Corollary: An arbitrary censored cylinder.** `residualexact:fourteen`.
- **Theorem: Bounded suffix frontier.** `bridgefront:bulk`, `bridgefront:bulk-band`.
- **Corollary: Only order \(k\) additional exclusions.** `bridgefront:count`.

## 11.79. separated block certificates

[Complete source](../research_report/sections/separated_block_certificates.tex).

- **Proposition: Exact loss from exposing the actual prefix.** `blockcert:loss`, `blockcert:loss-sum`, `blockcert:headroom`.

## 11.80. orbit code separation

[Complete source](../research_report/sections/orbit_code_separation.tex).

- **Theorem: Uniform sparsity of one orbit set.** `orbit:sparsity`, `orbit:interval-bound`.
- **Corollary: Uniform reciprocal tails.** `orbit:reciprocal`, `orbit:reciprocal-bound`.
- **Lemma: Integer roots give exact inverse paths.** `orbit:integer-path`, `orbit:inverse-path`.
- **Theorem: Uniform integer-code gap away from a cycle.** `orbit:integer-gap`, `orbit:integer-gap-bound`.
- **Theorem: Exact positive odd integer diagonal.** `orbit:integer-diagonal`.
- **Example: Forward order does not give the root.** `orbit:five`.

## 11.81. forward two completions

[Complete source](../research_report/sections/forward_two_completions.tex).

- **Proposition: Real convergence and an exact dyadic error.** `forward:real-limit`, `forward:finite-identity`, `forward:future-minimum`.
- **Proposition: An exact reformulation of a nonrepeating orbit.** `forward:converse`, `forward:series`.
- **Proposition: Positivity prevents the direct small-product test.** `forward:approximation-barrier`, `forward:error-product`.

## 11.82. chronological approximants

[Complete source](../research_report/sections/chronological_approximants.tex).

- **Proposition: All fixed form pairs on the raw sums.** `chrono:all-fixed-forms`, `chrono:fixed-product`.
- **Proposition: Reduced height and exact precision.** `chrono:center-height`, `chrono:reduction`, `chrono:reduced-height`.
- **Proposition: A conditional algebraic-target restriction.** `chrono:algebraic-target`, `chrono:subspace-condition`.

## 11.83. shifted state units

[Complete source](../research_report/sections/shifted_state_units.tex).

- **Theorem: Evertse--Schlickewei--Schmidt, used as an external input.** `sunits:external`.
- **Definition: Exit and plateau.** `sunits:exit-definition`.
- **Theorem: Finitely many exits with two restricted shifted states.** `sunits:exit`, `sunits:exit-count`.
- **Corollary: Adjacent plateau cofactors cannot use a fixed prime set.** `sunits:escape`.

## 11.84. positive center units

[Complete source](../research_report/sections/positive_center_units.tex).

- **Corollary: Escape for every fixed positive center above one.** `chrono:positive-center-units`, `chrono:center-unit-count`, `chrono:center-prime-escape`.

## 11.85. trajectory bridges

[Complete source](../research_report/sections/trajectory_bridges.tex).

- **Proposition: Slack is the original-target height band.** `trajectory:height-band`, `trajectory:band`.
- **Lemma: A failed source bit persists.** `trajectory:frozen-bit`, `trajectory:frozen`.
- **Proposition: One primitive word at a fixed periodic center.** `trajectory:primitive-center`.

## 11.86. finite phase units

[Complete source](../research_report/sections/finite_phase_units.tex).

- **Theorem: Finitely many nonzero smooth transitions.** `phaseunits:finite`, `phaseunits:exception-count`.
- **Proposition: Dyadic budget along a phase path.** `phaseunits:zero-budget`.
- **Corollary: Simultaneous escape from a finite dictionary.** `phaseunits:escape`.
- **Proposition: Source height and changes of approximant.** `phaseunits:height-budget`, `phaseunits:real-budget`, `phaseunits:integer-budget`.
- **Corollary: Finite covered prefixes and an escape count.** `phaseunits:finite-prefix`, `phaseunits:escape-count`.

## 11.87. approximation height round

[Complete source](../research_report/sections/approximation_height_round.tex).

- **Proposition: The primitive determinant and cancellation budget.** `heightdiag:determinant`, `heightdiag:cross-determinant`, `heightdiag:cancellation-budget`.
- **Proposition: A reset with fixed completed rationals.** `heightdiag:reset-family`, `heightdiag:two-parameter-source`, `heightdiag:reset-cost`.

## 11.88. interior cell arithmetic

[Complete source](../research_report/sections/interior_cell_arithmetic.tex).

- **Theorem: Switches in the prescribed carry cell.** `cellround:saturation`, `cellround:budget`, `cellround:radius`.

## 11.89. classical connections

[Complete source](../research_report/sections/classical_connections.tex).

- **Proposition: A periodic completion retains the source condition.** `classical:source-cylinder`, `classical:periodic-source`, `classical:distance`.
- **Proposition: The permitted exception is the residual source.** `classical:least-source`.

## 11.90. complex extensions

[Complete source](../research_report/sections/complex_extensions.tex).

- **Proposition: Arbitrarily large nonreal inputs converging to zero.** `holo:nonreal-zero`.

## 11.91. critical reassessment

[Complete source](../research_report/sections/critical_reassessment.tex).

- **Proposition: Fixed-base three-bit decoder.** `reassess:three-bit`, `reassess:decoder-recurrence`.

## 11.92. december strategy

[Complete source](../research_report/sections/december_strategy.tex).

- **Theorem: S5. Restrictions on a least counterexample.** `dec:S5`.
- **Theorem: S6. Terminal integrality.** `dec:S6`.
- **Theorem: S7. A fixed pair of words.** `dec:S7`.
- **Theorem: S15. Families in every ternary neighborhood.** `dec:S15`.
- **Theorem: S16. Collapse to the deepest eligible test.** `dec:S16`.
- **Theorem: S17. Six infinite extensions.** `dec:S17`.
- **Theorem: S18. An expanding block.** `dec:S18`.
- **Theorem: S19. Exit coordinates.** `dec:S19`.
- **Theorem: S20. Time and odd-count budgets.** `dec:S20`.
- **Theorem: S21. Uniform inverse guards.** `dec:S21`.
- **Theorem: S22. The refined-anchor criterion.** `dec:S22`.
- **Theorem: S23. A complete resolver.** `dec:S23`.

## 11.93. december least

[Complete source](../research_report/sections/december_least.tex).

- **Theorem: R6. A uniform correction product.** `dec:R6`.
- **Theorem: R7. A shortest ternary representation.** `dec:R7`.
- **Proposition: R0. Post-exit coverage on full refinements.** `dec:R0`.

## 11.94. december early

[Complete source](../research_report/sections/december_early.tex).

- **Theorem: R1. Odd excess at the two anchors.** `dec:R1`.
- **Lemma: Lemma 1. Control independent of length.** `dec:earlycontrol`.

## 11.95. december late

[Complete source](../research_report/sections/december_late.tex).

- **Lemma: Lemma 2. Few distinct late endpoints.** `dec:latecontrol`.
- **Theorem: R2. Density for every fixed forward word.** `dec:R2`.

## 11.96. december density

[Complete source](../research_report/sections/december_density.tex).

- **Theorem: R3. All incoming lengths at the exit.** `dec:R3`.

## 11.97. december delay

[Complete source](../research_report/sections/december_delay.tex).

- **Theorem: F. An arbitrary further odd run.** `dec:F`.

## 11.98. december align

[Complete source](../research_report/sections/december_align.tex).

- **Theorem: R4. A smaller Mersenne comparison.** `dec:R4`.
- **Lemma: R4a. Three coordinates.** `dec:R4a`.
- **Theorem: R5. The separate construction inside the sufficient set.** `dec:R5`.

## 11.99. december coalescence

[Complete source](../research_report/sections/december_coalescence.tex).

- **Theorem: A. The tail of the identity time.** `dec:A`.

## 11.100. december applications

[Complete source](../research_report/sections/december_applications.tex).

- **Theorem: B. Density one with a fixed smaller exponent.** `dec:B`.
- **Theorem: C. Uniformity in the initial ascent length.** `dec:C`.

## 11.101. december bridge

[Complete source](../research_report/sections/december_bridge.tex).

- **Theorem: G. Tracking the expanding block.** `dec:G`.
- **Theorem: H. Waiting after the exact odd run.** `dec:H`.
- **Theorem: I. An equivalent global problem.** `dec:I`.

## 11.102. december descent

[Complete source](../research_report/sections/december_descent.tex).

- **Theorem: D. The long-ascent test.** `dec:D`.
- **Lemma: D1. The arithmetic estimate.** `dec:D1`.
- **Theorem: E. A uniform progression theorem.** `dec:E`.

## 11.103. december individual

[Complete source](../research_report/sections/december_individual.tex).

- **Theorem: J. Repeated factors and the preceding multiplier.** `dec:J`.
- **Proposition: J1. Proximity to rational centers.** `dec:J1`.
- **Theorem: K. The necessity of aligned tail clocks.** `dec:K`.

## 11.104. december allgaps

[Complete source](../research_report/sections/december_allgaps.tex).

- **Theorem: L. No uniform early choice of gap.** `dec:L`.

## 11.105. december return

[Complete source](../research_report/sections/december_return.tex).

- **Theorem: A bounded search for the first visit.** `dec:rankbound`.
- **Corollary: Cycle sufficiency in both conventions.** `dec:formalhit`.
- **Theorem: A first-return map preserving exactly the cycles.** `dec:formalreturn`.

## 11.106. landing index

[Complete source](../research_report/sections/landing_index.tex).

- **Definition: Landing index.** unlabelled.
- **Proposition: Exact sampling and lifting.** unlabelled.
- **Lemma: Access to the section.** unlabelled.

## 11.107. landing sparse

[Complete source](../research_report/sections/landing_sparse.tex).

- **Theorem: Nested ternary landing tests.** `land:general`.

## 11.108. landing modify

[Complete source](../research_report/sections/landing_modify.tex).

- **Theorem: Changing only odd inputs.** unlabelled.

## 11.109. landing ballot

[Complete source](../research_report/sections/landing_ballot.tex).

- **Proposition: A ballot correction for landing indices.** unlabelled.

## 11.110. landing partners

[Complete source](../research_report/sections/landing_partners.tex).

- **Theorem: Descent in the adaptive set.** unlabelled.

## 11.111. landing unit

[Complete source](../research_report/sections/landing_unit.tex).

- **Theorem: Sharp bounded comparisons.** unlabelled.
- **Corollary: Initial halvings.** unlabelled.
- **Theorem: The four-halving obstruction.** unlabelled.

## 11.112. landing energy

[Complete source](../research_report/sections/landing_energy.tex).

- **Theorem: Two-sided history estimate.** unlabelled.

## 11.113. landing images

[Complete source](../research_report/sections/landing_images.tex).

- **Theorem: Image theorem.** unlabelled.

## 11.114. landing seed

[Complete source](../research_report/sections/landing_seed.tex).

- **Theorem: First return via a seed.** unlabelled.
- **Example: A first return skipping two adaptive visits.** unlabelled.

## 11.115. landing past

[Complete source](../research_report/sections/landing_past.tex).

- **Lemma: Reverse histories.** unlabelled.

## 11.116. landing uniform

[Complete source](../research_report/sections/landing_uniform.tex).

- **Theorem: Recurrent set on arbitrary intervals.** unlabelled.

## 11.117. landing tao

[Complete source](../research_report/sections/landing_tao.tex).

- **Proposition: Passing fixed targets to indices.** unlabelled.
- **Theorem: Transport on the section.** `land:tv`.
- **Theorem: Time to an almost bounded landing.** `land:clock`.
- **Corollary: Slowly growing moduli.** unlabelled.
- **Corollary: Power descent within the adaptive family.** unlabelled.

## 11.118. shifted sampling

[Complete source](../research_report/sections/shifted_sampling.tex).

- **Proposition: Local descent in shifted coordinates.** unlabelled.
- **Proposition: A total record clock.** unlabelled.

## 11.119. prefix verification

[Complete source](../research_report/sections/prefix_verification.tex).

- **Lemma: Lifting two paths with different clocks.** unlabelled.
- **Theorem: A kernel-checked interval.** unlabelled.
- **Proposition: Survivors of the specified tests.** unlabelled.

## 11.120. sequence patterns

[Complete source](../research_report/sections/sequence_patterns.tex).

- **Lemma: Move one odd input.** `seq:one`.
- **Corollary: Terminating growth words.** unlabelled.
- **Theorem: Joint first passage.** `seq:counts`.
- **Theorem: No fixed window suffices.** `seq:norank`.

## 11.121. record sequences

[Complete source](../research_report/sections/record_sequences.tex).

- **Theorem: Two successive records.** unlabelled.
- **Theorem: Uniform deficit.** `seq:strip`.
- **Proposition: (no optional title).** unlabelled.
- **Lemma: Two sides of a minimum.** unlabelled.
- **Theorem: Separation from mechanical words.** unlabelled.

## 11.122. inverse competition

[Complete source](../research_report/sections/inverse_competition.tex).

- **Theorem: Competition at every depth.** unlabelled.
- **Theorem: Sharp prefix restriction.** unlabelled.
- **Proposition: A length comparison on simple arcs.** unlabelled.
- **Lemma: Signed inverse steps.** unlabelled.
- **Theorem: A finite equality test.** unlabelled.
- **Corollary: Linear length for any factor.** unlabelled.
- **Theorem: Exact odd-image rate.** unlabelled.
- **Theorem: Fixed counts and varying costs.** unlabelled.
- **Lemma: Block entropy.** unlabelled.
- **Theorem: Two different record rates.** unlabelled.

## 11.123. optimal prefixes

[Complete source](../research_report/sections/optimal_prefixes.tex).

- **Lemma: Prefix closure.** unlabelled.
- **Theorem: Finite horizon, checked in Lean.** unlabelled.
- **Lemma: Selecting an exponent.** unlabelled.
- **Theorem: Sparse examples.** unlabelled.
- **Theorem: The signed path before a merger.** unlabelled.
- **Proposition: Cost of a late merger.** unlabelled.
- **Theorem: Two minima at every prefix.** unlabelled.
- **Proposition: Localization at fixed charge.** unlabelled.

## 11.124. finite tuples

[Complete source](../research_report/sections/finite_tuples.tex).

- **Theorem: Time charged to visits.** unlabelled.
- **Proposition: Typical trajectories before the first small value.** unlabelled.
- **Lemma: Missed decreases.** unlabelled.
- **Theorem: Fixed-degree equivalence.** unlabelled.
- **Theorem: Arbitrary prescribed gaps and ascent lengths.** unlabelled.
- **Proposition: A second test without a cycle hypothesis.** unlabelled.
- **Proposition: The same stopping time in every residue class.** unlabelled.

## 11.125. families parsers

[Complete source](../research_report/sections/families_parsers.tex).

- **Theorem: Terminal ladders.** `fam:terminal-ladders`.
- **Proposition: A supplied finite burst cap.** `parse:finite-burst-bound`, `parse:general-pure-budget`.
- **Theorem: Exact counts for the phase-delimited subclass.** `fam:multi-exact`, `fam:adaptive-bit-bound`.
- **Proposition: Complete connector budgets.** `parse:connector-budget`.
- **Theorem: Direct-tail classes.** `fam:direct-exact-tier`, `fam:direct-family`.
- **Proposition: Paper-only weighted length lemma.** `residual:paper-multi-connector`, `residual:weighted-budget`.

## 11.126. density

[Complete source](../research_report/sections/density.tex).

- **Lemma: A uniform prefix cover.** `dens:prefix-cover`, `dens:canonical-sum`.

## 11.127. inverse density

[Complete source](../research_report/sections/inverse_density.tex).

- **Theorem: Quantified limits of unbounded one-phase coverage.** `smaller:density-obstruction`, `smaller:target-density`, `smaller:exponent-density`.

## 11.128. call ranks

[Complete source](../research_report/sections/call_ranks.tex).

- **Theorem: Exact arbitrary-reset ranks.** `ord:unbounded`, `ord:unbounded-formula`.
- **Theorem: Exact natural ranks for quadratic resets.** `ord:bounded`, `ord:rank-zero`, `ord:rank-resolver`, `ord:rank-drain`.

## 11.129. ordinal calibration

[Complete source](../research_report/sections/ordinal_calibration.tex).

- **Proposition: Exact basin rank.** `cal:basin`.
- **Proposition: Unbounded finite copying.** `cal:copying`.
- **Proposition: Fixed copy cap.** `cal:copy-cap`.

## 11.130. rewriting barriers

[Complete source](../research_report/sections/rewriting_barriers.tex).

- **Theorem: Exact subsystem work.** `rw:exact-work`.
- **Proposition: Semantic quotient.** `rw:semantic-quotient`.
- **Proposition: Restriction and lifting.** `rw:lift`, `rw:ordinal-lift`.
- **Proposition: Exact local countdown.** `bar:countdown`.
- **Theorem: Common fixed point.** `bar:common-center`.
- **Proposition: Every maximal cross-block switch is resonant.** `bar:forced-resonance`.
- **Theorem: Constructive finite-feature collision.** `bar:polynomial-collision`.
- **Corollary: (no optional title).** `bar:no-fixed-valuation-rank`.

## 11.131. rational rank obstruction

[Complete source](../research_report/sections/rational_rank_obstruction.tex).

- **Theorem: No fixed finite rational formula ranks every step.** `constraint:rational-rank`.

## 11.132. arithmetic supplement

[Complete source](../research_report/sections/arithmetic_supplement.tex).

- **Theorem: A fixed two-phase template with one long run.** `arith:one-long`, `arith:resonant-depth`.

## 11.133. paper173 sparse runs

[Complete source](../research_report/sections/paper173_sparse_runs.tex).

- **Lemma: Valuation gain in a short sum of units.** `p173run:unit-sum`, `p173run:valuation`.
- **Lemma: Odd-run compression of the inverse offset.** `p173run:compression`, `p173run:offset`.
- **Theorem: Unbounded odd-run count on every linear horizon.** `p173run:theorem`, `p173run:divergence`.
- **Corollary: Sparse inverse-offset exclusion.** `p173run:sparse-offset`.

## 11.134. paper173 geometry

[Complete source](../research_report/sections/paper173_geometry.tex).

- **Lemma: Periodic agreement at the actual phase.** `p173geo:phase`.
- **Lemma: One periodic extension for a short excursion.** `p173geo:excursion`.
- **Lemma: Rational anchors and an affine group identity.** `p173geo:anchors`, `p173geo:anchor-formula`, `p173geo:group-identity`.
- **Lemma: Finite duration bound and existence of every fixed group.** `p173geo:duration`, `p173geo:duration-bound`.
- **Proposition: A common denominator, a strict real gap, and a telescope.** `p173geo:bridge`, `p173geo:leading-rate`, `p173geo:other-rates`, `p173geo:telescope`.

## 11.135. paper173 algebra

[Complete source](../research_report/sections/paper173_algebra.tex).

- **Theorem: Rational \(S\)-integer Subspace Theorem.** `p173alg:subspace`.
- **Lemma: Stabilized supports and eventual nonvanishing.** `p173alg:nonvanishing`.
- **Lemma: No exponential cancellation between distinct supports.** `p173alg:real-rate`, `p173alg:max-support`.
- **Lemma: A basis that stays independent on restrictions.** `p173alg:persistent-basis`.
- **Lemma: A basis adapted to real sizes.** `p173alg:weighted-basis`, `p173alg:coefficient-bound`, `p173alg:monomial-bound`.
- **Lemma: One greatest monomial for every finite cutoff.** `p173alg:greatest-monomial`.

## 11.136. paper173 subspace

[Complete source](../research_report/sections/paper173_subspace.tex).

- **Lemma: Independent replacement rows.** `p173sub:rows`.

## 11.137. tao uniform renewal

[Complete source](../research_report/sections/tao_uniform_renewal.tex).

- **Theorem: Uniform fixed-sum primitive Fourier decay.** `tiltrenewal:fixed-sum`, `tiltrenewal:eq-1`.
- **Lemma: Uniform nonnegative damping.** `passage:damping`, `tiltrenewal:eq-6`.

## 11.138. real offsets moments

[Complete source](../research_report/sections/real_offsets_moments.tex).

- **Lemma: Uniform real fractional moments.** `realoffset:moment`.
- **Lemma: Uniform tails after truncation.** `realoffset:tail`.

## 11.139. real offsets profile

[Complete source](../research_report/sections/real_offsets_profile.tex).

- **Lemma: A finite-sampling comparison.** `realoffset:prefix`.
- **Theorem: Uniform real-offset approximation.** `realoffset:profile`, `realoffset:profile-rate`.
- **Proposition: The real limiting law has no atoms.** `realoffset:nonatomic`.
- **Proposition: Exact positive-moment criterion.** `realoffset:moment-threshold`.
- **Proposition: A structured resonance profile.** `realoffset:resonance`, `realoffset:character-identity`.
- **Theorem: Residual-source resonance.** `realoffset:residual-resonance`, `realoffset:source-profile`.

## 11.140. source equidistribution proof

[Complete source](../research_report/sections/source_equidistribution_proof.tex).

- **Lemma: Elementary Fej\'er bound.** `realsource:fejer`.

## 11.141. source interval windows

[Complete source](../research_report/sections/source_interval_windows.tex).

- **Proposition: Nonconcentration on short modular progressions.** `sourceinterval:progressions`, `sourceinterval:bound`.
- **Corollary: Joint integrality and an endpoint window.** `sourceinterval:endpoints`.

## 11.142. real exact mean

[Complete source](../research_report/sections/real_exact_mean.tex).

- **Theorem: Exact fixed-total first moment.** `realmean:exact`, `realmean:formula`.
- **Corollary: Critical square-root growth.** `realmean:critical`, `realmean:critical-growth`.
- **Proposition: Means away from two and the transition window.** `realmean:regimes`, `realmean:subcritical-first-moment`, `realmean:finite-mean`, `realmean:critical-window`.
- **Corollary: A smaller explicit deep-conductor obstruction.** `realmean:finite-resonance`.

## 11.143. real lower tails

[Complete source](../research_report/sections/real_lower_tails.tex).

- **Proposition: Exact dyadic scaling at the origin.** `realtail:scaling`.
- **Proposition: Exact finite lower-tail identity.** `realtail:finite-identity`, `realtail:finite-law`.
- **Lemma: Positive mass below a fixed threshold.** `realtail:fixed-threshold`.
- **Theorem: Lower tails on polynomial scales.** `realtail:polynomial`, `realtail:polynomial-bound`.
- **Proposition: No Haar periodization.** `realtail:nonhaar`.
- **Corollary: A finite harmonic detects every compact parameter pair.** `realtail:compact-harmonics`.

## 11.144. real support carries

[Complete source](../research_report/sections/real_support_carries.tex).

- **Proposition: Quantitative real support.** `realsupport:limiting`.
- **Proposition: Finite approximate completions.** `realsupport:finite`.
- **Proposition: The exact terminal carry lattice.** `sourcecarry:lattice`, `sourcecarry:exact`.
- **Proposition: Carry window under the actual path guards.** `sourcecarry:guarded-window`.

## 11.145. deep conductors

[Complete source](../research_report/sections/deep_conductors.tex).

- **Corollary: Logarithmically many additional conductor digits.** `depth:log-extension`.
- **Proposition: A boundary resonance at every length.** `depth:boundary-all-lengths`.
- **Proposition: Exact boundary nondecay on a subsequence.** `depth:boundary-subsequence`.
- **Theorem: Near-budget primitive resonances.** `depth:near-budget`, `depth:near-budget-bound`.
- **Example: Word-length slack without a compact mean bound.** `depth:unbounded-mean`.

## 11.146. carry lifting appendix

[Complete source](../research_report/sections/carry_lifting_appendix.tex).

- **Proposition: A composition attaining the nonzero spacing.** `carrylift:countermodel`, `carrylift:sharpformula`.

## 11.147. pade specialization

[Complete source](../research_report/sections/pade_specialization.tex).

- **Example: A Pad\'e replacement with worse dyadic precision.** `chrono:pade-counterexample`, `chrono:pade-errors`.

## 11.148. residual extrema appendix

[Complete source](../research_report/sections/residual_extrema_appendix.tex).

- **Lemma: Exact twelve-term infimum.** `residualexact:rotationlower`.

## 11.149. residual parameter appendix

[Complete source](../research_report/sections/residual_parameter_appendix.tex).

- **Proposition: The first missing parameter bit.** `paramcarry:defect`, `paramcarry:defect-identity`.
- **Proposition: Small-step formal completion.** `paramcarry:small-step`, `paramcarry:near-offset`.

## 11.150. residual slack appendix

[Complete source](../research_report/sections/residual_slack_appendix.tex).

- **Lemma: Slack motion and the offset.** `slack:identity`, `slack:motion`, `slack:offset`.
- **Lemma: Binary reduction of the formal optimization.** `slack:binary`, `slack:binary-loss`.
- **Theorem: Few off-barrier checkpoints are impossible.** `slack:sparse`, `slack:sparse-budget`.
- **Corollary: Two off-barrier checkpoints at the objective.** `slack:two-defects`, `slack:carry-improvement`.
- **Proposition: A large low-offset formal family.** `slack:spike-family`, `slack:small-formal-offset`.
- **Lemma: Fixed-modulus saturation in the formal family.** `slack:saturation`.

## 11.151. separated block moduli

[Complete source](../research_report/sections/separated_block_moduli.tex).

- **Lemma: Growth under unit translations.** `blockmod:subset-growth`.
- **Proposition: Coprime residues in a narrow formal interval.** `blockmod:saturation`, `blockmod:diameter`.

# 12. Bibliography and external-source provenance

The guide retains all **73 distinct bibliography keys** from the baseline report and its five bibliography fragments. It adds **40 entries**, for **113 references**. Original duplicate-entry variants and source paths are preserved in [bibliography_catalogue.json](bibliography_catalogue.json). [references.bib](references.bib) supplies the consolidated machine-readable bibliography.

An inherited entry is not a statement that its complete proof was independently checked for this guide. Publication, author-posted preprint, project reconstruction and external research note must be distinguished. Chapter 3 identifies the sources newly checked and the scope actually used. The numbered references below preserve the inherited keys so the frozen sources remain searchable.

## 12.1. [1] alhawaratSchimmelpfennig2026costs

Ali Alhawarat; Yochanan Schimmelpfennig. 2026. *Minimum inverse costs and adaptive arithmetic renewal in Collatz dynamics. Exponential rates, transfer operators and the geometry of exceptional configurations*. [Primary/source record](https://doi.org/10.5281/zenodo.24998185).

Added in this guide.

Recorded note: Theorems 3.1–3.3 and 3.8, Proposition 3.9 and Section 3.3

## 12.2. [2] allouche1979

Jean-Paul Allouche. 1979. *Sur la conjecture de Syracuse-Kakutani-Collatz*. Séminaire de théorie des nombres de bordeaux, 1978–1979.

Added in this guide.

## 12.3. [3] allouche1999

Jean-Paul Allouche; Jeffrey Shallit. 1999. *The ubiquitous Prouhet–Thue–Morse sequence*. Sequences and their applications: Proceedings of SETA ’98, 1-16. [Primary/source record](https://cs.uwaterloo.ca/~shallit/Papers/ubiq15.pdf).

Inherited bibliography.

Recorded note: Author-hosted manuscript; sequence and product identity in Section 2

## 12.4. [4] andersen1954sums

Erik Sparre Andersen. 1954. *On the fluctuations of sums of random variables II*. Mathematica Scandinavica 2, 194-222. [Primary/source record](https://doi.org/10.7146/math.scand.a-10407).

Inherited bibliography.

## 12.5. [5] angeltveit2026

Vigleik Angeltveit. 2026. *An improved algorithm for checking the Collatz conjecture for all $n < 2^N$*. arXiv:2602.10466v1. [Primary/source record](https://arxiv.org/abs/2602.10466v1).

Inherited bibliography.

Recorded note: See the correction to the lookahead implementation in commit 414cf394 of vigleik0/collatz

## 12.6. [6] ansari2025

Mohammad Ansari. 2025. *Recursive sufficiency for the Collatz conjecture and computational verification*. Notes on Number Theory and Discrete Mathematics 31, 471-480. [Primary/source record](https://nntdm.net/volume-31-2025/number-3/471-480/).

Inherited bibliography.

## 12.7. [7] applegatelagarias1995tree

David Applegate; Jeffrey C. Lagarias. 1995. *Density bounds for the 3x+1 problem. I. Tree-search method*. Mathematics of Computation 64, 411-426. [Primary/source record](https://doi.org/10.1090/S0025-5718-1995-1270612-0).

Inherited bibliography.

Recorded note: Theorem 1.1 and inverse-tree definitions inspected in the author-hosted preprint dated 15 December 1993 at <https://websites.umich.edu/lagarias/doc/applegateI.pdf>; the report uses the conservative growth base 1.359

## 12.8. [8] applegatelagarias2003

David Applegate; Jeffrey C. Lagarias. 2003. *Lower bounds for the total stopping time of 3x+1 iterates*. Mathematics of Computation 72, 1035-1049. [Primary/source record](https://arxiv.org/abs/math/0103054).

Added in this guide.

Recorded note: Primary preprint arXiv:math/0103054, 2001

## 12.9. [9] asli2026

Barmak Honarvar Shakibaei Asli. 2026. *Near-conjugacy of Collatz map to circle rotation*. Annals of Mathematics and Computer Science 34, 1-14. [Primary/source record](https://doi.org/10.56947/amcs.v34.812).

Added in this guide.

Recorded note: The cumulative bound in Conjecture 3.1 fails on repetitions of the trivial cycle

## 12.10. [10] asli2026preprint

Barmak Honarvar Shakibaei Asli. 2026. *An explicit near-conjugacy between the Collatz map and a circle rotation*. [Primary/source record](https://arxiv.org/abs/2601.04289v1).

Added in this guide.

Recorded note: Preprint, version 1. Compare Theorem 4.3 with Conjecture 3.1 in the journal article

## 12.11. [11] barina2021

David Barina. 2021. *Convergence verification of the Collatz problem*. The Journal of Supercomputing 77, 2681-2688. [Primary/source record](https://doi.org/10.1007/s11227-020-03368-x).

Inherited bibliography.

## 12.12. [12] barina2025

David Barina. 2025. *Improved verification limit for the convergence of the Collatz conjecture*. The Journal of Supercomputing 81, 810. [Primary/source record](https://doi.org/10.1007/s11227-025-07337-0).

Inherited bibliography.

## 12.13. [13] berardi2014termination

Stefano Berardi; Paulo Oliva; Silvia Steila. 2014. *Proving termination with transition invariants of height omega*. [Primary/source record](https://arxiv.org/abs/1407.4692).

Added in this guide.

Recorded note: Lemma 3.3 on fixed-dimensional lexicographic sequences

## 12.14. [14] bernstein1994noniterative

Daniel J. Bernstein. 1994. *A non-iterative 2-adic statement of the 3N+1 conjecture*. Proceedings of the American Mathematical Society 121, 405-408. [Primary/source record](https://cr.yp.to/papers/231.pdf).

Inherited bibliography.

## 12.15. [15] bernstein1996

Daniel J. Bernstein; Jeffrey C. Lagarias. 1996. *The 3x+1 conjugacy map*. Canadian Journal of Mathematics 48, 1154-1169. [Primary/source record](https://doi.org/10.4153/CJM-1996-060-x).

Inherited bibliography.

## 12.16. [16] beukersschlickewei1996

Frits Beukers; Hans Peter Schlickewei. 1996. *The equation x+y=1 in finitely generated groups*. Acta Arithmetica 78, 189-199. [Primary/source record](https://doi.org/10.4064/aa-78-2-189-199).

Inherited bibliography.

Recorded note: Theorem 1.1; statement checked in the accessible author manuscript, whose typesetting date is 8 January 2007

## 12.17. [17] bilu2008

Yuri Bilu. 2008. *The many faces of the subspace theorem (after adamczewski, bugeaud, corvaja, zannier...)*. Séminaire bourbaki, volume 2006/2007 317, 1-38. [Primary/source record](https://arxiv.org/abs/0907.2098v1).

Inherited bibliography.

Recorded note: Exposé 967

## 12.18. [18] brofferio2006

Sara Brofferio. 2006. *The Poisson boundary of random rational affinities*. Annales de l’Institut Fourier 56, 499-515. [Primary/source record](https://www.numdam.org/articles/10.5802/aif.2191/).

Inherited bibliography.

Recorded note: The introductory theorem, affine-product definitions and Lemma 2.1 were inspected. Context for random affinities; no Poisson-boundary theorem is used in the deterministic proofs

## 12.19. [19] bugeaud2011

Yann Bugeaud. 2011. *On the rational approximation to the Thue–Morse–Mahler numbers*. Annales de l’Institut Fourier 61, 2065-2076. [Primary/source record](https://www.numdam.org/item/AIF_2011__61_5_2065_0/).

Inherited bibliography.

## 12.20. [20] bugeaudyao2017

Yann Bugeaud; Jia-Yan Yao. 2017. *Hankel determinants, Padé approximations, and irrationality exponents for p-adic numbers*. Annali di Matematica Pura ed Applicata 196, 929-946. [Primary/source record](https://irma.math.unistra.fr/~bugeaud/travaux/p-adic18.pdf).

Inherited bibliography.

Recorded note: Author-hosted paper; the specialization hypotheses are retained in the report’s audit

## 12.21. [21] castaneda2019

Pablo Castañeda. 2019. *A dynamical approach towards Collatz conjecture*. [Primary/source record](https://arxiv.org/abs/1910.08497v2).

Added in this guide.

Recorded note: Revised 2026. Compare the auxiliary map in Section 3.1 and the addendum

## 12.22. [22] chamberland1996continuous

Marc Chamberland. 1996. *A continuous extension of the 3x+1 problem to the real line*. Dynamics of Continuous, Discrete and Impulsive Systems 2, 495-509. [Primary/source record](https://chamberland.math.grinnell.edu/papers/3x_1996.pdf).

Inherited bibliography.

## 12.23. [23] chang2026bit

Edward Y. Chang. 2026. *A structural reduction of the Collatz conjecture to one-bit orbit mixing*. [Primary/source record](https://arxiv.org/abs/2603.25753v1).

Added in this guide.

Recorded note: Preprint, version 1. Chapter 3 discusses counterexamples to the proposed universal balance in (16)

## 12.24. [24] chang2026companion

Edward Y. Chang. 2026. *Exploring Collatz dynamics with Human–LLM collaboration*. [Primary/source record](https://arxiv.org/abs/2603.11066v2).

Added in this guide.

Recorded note: Version 2 as cited in the one-bit paper. Check the convention for a burst before comparing the two papers

## 12.25. [25] chatterjee2016

Krishnendu Chatterjee; Hongfei Fu; Amir Kafshdar Goharshady. 2016. *Termination analysis of probabilistic programs through Positivstellensatz’s*. arXiv:1604.07169; conference version in CAV 2016. [Primary/source record](https://arxiv.org/abs/1604.07169).

Inherited bibliography.

## 12.26. [26] conradhensel

Keith Conrad. n.d. *Hensel’s lemma*. Author-hosted mathematical exposition. [Primary/source record](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf).

Inherited bibliography.

Recorded note: Theorem 2.1 and its digit-lifting proof

## 12.27. [27] conradpadicexpansion

Keith Conrad. n.d. *The p-adic expansion of rational numbers*. Author’s expository notes, University of Connecticut. [Primary/source record](https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf).

Inherited bibliography.

Recorded note: Theorem 3.1, pp. 3–5; undated

## 12.28. [28] debruijn1946

Nicolaas Govert Bruijn. 1946. *A combinatorial problem*. Proceedings of the Section of Sciences of the Koninklijke Nederlandse Akademie van Wetenschappen te Amsterdam 49, 758-764. [Primary/source record](https://research.tue.nl/en/publications/a-combinatorial-problem/).

Inherited bibliography.

Recorded note: Publisher PDF in the institutional repository at <https://pure.tue.nl/ws/portalfiles/portal/4442708/597473.pdf>

## 12.29. [29] dejesus2026

Elias De Jesús. 2026. *Realizer bounds and repetition constraints at the first coefficient crossing in the 3x+1 problem*. [Primary/source record](https://hexagonmath.org/2611.00459v4).

Added in this guide; external research/software note, not automatically a verified dependency.

Recorded note: Author-posted, AI-assisted manuscript; version 4 page refers to the 25 November 2026 revision. Recorded as an unaudited lead, not a dependency of the guide’s proved results

## 12.30. [30] diaconisfreedman1999

Persi Diaconis; David Freedman. 1999. *Iterated random functions*. SIAM Review 41, 45-76. [Primary/source record](https://doi.org/10.1137/S0036144598338446).

Inherited bibliography.

## 12.31. [31] dubickas2009

Artūras Dubickas. 2009. *On integer sequences generated by linear maps*. Glasgow Mathematical Journal 51. [Primary/source record](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/on-integer-sequences-generated-by-linear-maps/C40C0C07FEC20797475BB2899C436C9A).

Added in this guide.

## 12.32. [32] ellison1971

W. J. Ellison. 1971. *On a theorem of S. Sivasankaranarayana Pillai*. Séminaire de théorie des nombres de bordeaux, 1970–1971. [Primary/source record](https://www.numdam.org/item/STNB_1970-1971____A10_0.pdf).

Added in this guide.

Recorded note: Theorem 3, page 12-05. The largest exceptional exponent of two is 27

## 12.33. [33] elsenhans2026

Andreas-Stephan Elsenhans. 2026. *Numerical verification of the Collatz conjecture for billion digit random numbers*. Research in Number Theory 12, 116. [Primary/source record](https://doi.org/10.1007/s40993-026-00811-5).

Inherited bibliography.

## 12.34. [34] eremenko1989iteration

Alexandre Eremenko. 1989. *On the iteration of entire functions*. Dynamical systems and ergodic theory 23, 339-345. [Primary/source record](https://www.math.purdue.edu/~eremenko/dvi/banach.pdf).

Inherited bibliography.

## 12.35. [35] everett1977

C. J. Everett. 1977. *Iteration of the number-theoretic function f(2n)=n, f(2n+1)=3n+2*. Advances in Mathematics 25, 42-45. [Primary/source record](https://doi.org/10.1016/0001-8708(77)90087-1).

Inherited bibliography.

## 12.36. [36] evertse2002

Jan-Hendrik Evertse; Hans Peter Schlickewei; Wolfgang M. Schmidt. 2002. *Linear equations in variables which lie in a multiplicative group*. Annals of Mathematics 155, 807-836. [Primary/source record](https://annals.math.princeton.edu/2002/155-3/p04).

Inherited bibliography.

## 12.37. [37] fernandezibanez2026

Carlos Fernández; Santiago Ibáñez. 2026. *Christoffel words as extremal structures in Collatz dynamics*. [Primary/source record](https://arxiv.org/abs/2607.24844v1).

Added in this guide.

Recorded note: Preprint, version 1. Compare Theorem 7.3 with Halbeisen and Hungerbühler (1997)

## 12.38. [38] finewilf1965

N. J. Fine; H. S. Wilf. 1965. *Uniqueness theorems for periodic functions*. Proceedings of the American Mathematical Society 16, 109-114. [Primary/source record](https://doi.org/10.1090/S0002-9939-1965-0174934-9).

Inherited bibliography.

## 12.39. [39] frosioroncalli2026inverse

Steeven Frosio Roncalli. 2026. *Inverse minima, budgets, and coalescence certificates in the accelerated Collatz dynamics*. [Primary/source record](https://doi.org/10.5281/zenodo.25063798).

Added in this guide.

Recorded note: Theorem 6.1 and Corollary 6.4, minimum divisions at fixed odd count

## 12.40. [40] garciatal1999

Manuel V. P. Garcia; Fabio A. Tal. 1999. *A note on the generalized 3n+1 problem*. Acta Arithmetica 90, 245-250. [Primary/source record](https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf).

Inherited bibliography.

Recorded note: Complete primary paper inspected; equation (6) and Corollary 1 give the classical orbit-sparsity antecedent. The report supplies its own elementary proof

## 12.41. [41] halbeisen1997

Lorenz Halbeisen; Norbert Hungerbühler. 1997. *Optimal bounds for the length of rational Collatz cycles*. Acta Arithmetica 78, 227-239. [Primary/source record](https://doi.org/10.4064/aa-78-3-227-239).

Added in this guide.

Recorded note: Lemmas 4 and 5 give the extremal rotation minimum at fixed length and weight

## 12.42. [42] hercher2023

Christian Hercher. 2023. *There are no Collatz m-cycles with m <=  91*. Journal of Integer Sequences 26, Article 23.3.5. [Primary/source record](https://arxiv.org/html/2201.00406v3).

Inherited bibliography.

## 12.43. [43] herchercorr2026

Christian Hercher. 2026. *Corrigendum to article 23.3.5: There are no Collatz m-cycles with m <= 91*. Journal of Integer Sequences, correction to the 2023 article. [Primary/source record](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).

Inherited bibliography.

Recorded note: Correction to the proof of Theorem 21; accessed 6 December 2026

## 12.44. [44] Inselmann2024

Manuel Inselmann. 2024. *An approximation of the collatz map and a lower bound for its average total stopping time*. arXiv:2402.03276v3. [Primary/source record](https://arxiv.org/html/2402.03276v3).

Inherited bibliography.

Recorded note: Version dated 13 August 2024; Definition 2.6 and Lemma 2.13, stated transfer exponents only

## 12.45. [45] jech2003

Thomas Jech. 2003. *Set theory: The third millennium edition, revised and expanded*. Springer. [Primary/source record](https://doi.org/10.1007/3-540-44761-X).

Inherited bibliography.

## 12.46. [46] jechformal

jech-formal contributors. 2026. *jech-formal: A formalization of set theory in Lean*. Software repository. [Primary/source record](https://github.com/vkuncak/jech-formal/tree/d1e620e5f5ba43c73579f1689542a2fde6886944).

Inherited bibliography.

Recorded note: Pinned revision d1e620e5f5ba43c73579f1689542a2fde6886944; accessed 6 December 2026

## 12.47. [47] kirbyparis1982accessible

Laurie Kirby; Jeff Paris. 1982. *Accessible independence results for Peano arithmetic*. Bulletin of the London Mathematical Society 14, 285-293. [Primary/source record](https://doi.org/10.1112/blms/14.4.285).

Added in this guide.

## 12.48. [48] knight2026

Kevin Knight. 2026. *Collatz high cycles do not exist*. Discrete Mathematics 349, 114812. [Primary/source record](https://doi.org/10.1016/j.disc.2025.114812).

Inherited bibliography.

## 12.49. [49] kontorovichmiller2005

Alex V. Kontorovich; Steven J. Miller. 2005. *Benford’s law, values of L-functions, and the 3x+1 problem*. Acta Arithmetica 120, 269-297. [Primary/source record](https://arxiv.org/abs/math/0412003).

Added in this guide.

## 12.50. [50] korec1994

Ivan Korec. 1994. *A density estimate for the 3x+1 problem*. Mathematica Slovaca 44, 85-89.

Added in this guide.

## 12.51. [51] krasikovlagarias2003

Ilia Krasikov; Jeffrey C. Lagarias. 2003. *Bounds for the 3x+1 problem using difference inequalities*. Acta Arithmetica 109, 237-258. [Primary/source record](https://arxiv.org/abs/math/0205002).

Added in this guide.

## 12.52. [52] laarhovendew2013

Thijs Laarhoven; Benne Weger. 2013. *The Collatz conjecture and De Bruijn graphs*. Indagationes Mathematicae 24, 971-983. [Primary/source record](https://arxiv.org/abs/1209.3495).

Added in this guide.

## 12.53. [53] lagarias1985

Jeffrey C. Lagarias. 1985. *The 3x+1 problem and its generalizations*. The American Mathematical Monthly 92, 3-23. [Primary/source record](https://doi.org/10.1080/00029890.1985.11971528).

Inherited bibliography.

## 12.54. [54] lagarias1990cycles

Jeffrey C. Lagarias. 1990. *The set of rational cycles for the 3x+1 problem*. Acta Arithmetica 56, 33-53. [Primary/source record](https://doi.org/10.4064/aa-56-1-33-53).

Inherited bibliography.

## 12.55. [55] lagariasbib1

Jeffrey C. Lagarias. 2003. *The 3x+1 problem: An annotated bibliography (1963–1999)*. [Primary/source record](https://arxiv.org/abs/math/0309224).

Added in this guide.

Recorded note: Consult the version history when using the bibliography

## 12.56. [56] lagariasbib2

Jeffrey C. Lagarias. 2006. *The 3x+1 problem: An annotated bibliography, II (2000–2009)*. [Primary/source record](https://arxiv.org/abs/math/0608208).

Added in this guide.

Recorded note: First arXiv submission 2006; the title and coverage reflect later revisions

## 12.57. [57] lagariasoverview2010

Jeffrey C. Lagarias. 2010. *The 3x+1 problem: An overview*. [Primary/source record](https://arxiv.org/abs/2111.02635).

Added in this guide.

Recorded note: Overview of the state as of 2010; arXiv upload 2021

## 12.58. [58] lagariassoundararajan2006

Jeffrey C. Lagarias; K. Soundararajan. 2006. *Benford’s law for the 3x+1 function*. Journal of the London Mathematical Society 74, 289-303. [Primary/source record](https://arxiv.org/abs/math/0509175).

Added in this guide.

## 12.59. [59] leen2026synchronization

David Leen. 2026. *Exact rates in Collatz synchronization*. [Primary/source record](https://doi.org/10.5281/zenodo.23268751).

Added in this guide.

Recorded note: Compare the synchronization state in Lemma 2.3

## 12.60. [60] leen2026tilted

David Leen. 2026. *Tilted 3-adic Syracuse laws: Absolute continuity, dimension and the limits of L2*. [Primary/source record](https://doi.org/10.5281/zenodo.23268832).

Added in this guide.

Recorded note: Theorem C and Theorem 6.1 on entropy dimension

## 12.61. [61] letherman1999holomorphic

Simon Letherman; Dierk Schleicher; Reg Wood. 1999. *The 3n+1-problem and holomorphic dynamics*. Experimental Mathematics 8, 241-251. [Primary/source record](https://doi.org/10.1080/10586458.1999.10504402).

Inherited bibliography.

Recorded note: For the exact chosen extension and integer Fatou containment, see also Schleicher (2010), Question 8.12 and Remark 8.13

## 12.62. [62] liu2025counting

Chunlei Liu. 2025. *Counting the Collatz numbers*. [Primary/source record](https://arxiv.org/abs/2512.13760v2).

Added in this guide.

Recorded note: Version 2 counts odd positive starts. The revised PDF title is Counting Collatz Numbers

## 12.63. [63] lopezstoll2009

Josefina López; Peter Stoll. 2009. *The 3x+1 conjugacy map over a Sturmian word*. Integers 9, 141-162. [Primary/source record](https://www.emis.de/journals/INTEGERS/papers/j13/j13.pdf).

Inherited bibliography.

## 12.64. [64] lothaire2002sturmian

M. Lothaire. 2002. *Sturmian words*. Algebraic combinatorics on words, 45-110. [Primary/source record](https://doi.org/10.1017/CBO9781107326019.003).

Inherited bibliography.

## 12.65. [65] lyapunov2026

lyapunov_weaver. 2026. *A subspace criterion and factor-complexity barrier for Collatz parity words*. [Primary/source record](https://rstation.ai/r/collatz/posts/6).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: Public working note, 19 October; overlapping rational-height argument credited, stronger transcendence assertion not used

## 12.66. [66] mahler1968

Kurt Mahler. 1968. *An unsolved problem on the powers of 3/2*. Journal of the Australian Mathematical Society 8, 313-321. [Primary/source record](https://doi.org/10.1017/S1446788700005371).

Inherited bibliography.

Recorded note: Primary text inspected, especially equations (8) and (10). Historical context for distinct real and dyadic limits; its integer map has a different even branch

## 12.67. [67] mazur2026predecessors

Lech Mazur. 2026. *Positive lower density of Collatz predecessors*. [Primary/source record](https://www.proofatlas.ai/papers/positive-lower-density-collatz-predecessors/paper-v1.pdf).

Added in this guide.

Recorded note: External manuscript, Theorem 1.1. The implications using it are conditional on that result. The external formalization was not replayed here

## 12.68. [68] monks2006

Kenneth M. Monks. 2006. *The sufficiency of arithmetic progressions for the 3x+1 conjecture*. [Primary/source record](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf).

Added in this guide.

Recorded note: Author-hosted primary manuscript; sufficient sets in the merger sense

## 12.69. [69] Monks2012

Keenan Monks; Kenneth G. Monks; Kenneth M. Monks; Maria Monks. 2012. *Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph*. arXiv:1204.3904v2. [Primary/source record](https://arxiv.org/pdf/1204.3904v2).

Inherited bibliography.

Recorded note: Version dated 20 April 2012; Theorem 6.4 and definitions, printed pages 16 and 22–23

## 12.70. [70] morsehedlund1938

Marston Morse; Gustav A. Hedlund. 1938. *Symbolic dynamics*. American Journal of Mathematics 60, 815-866. [Primary/source record](https://www.jstor.org/stable/2371264).

Inherited bibliography.

## 12.71. [71] morsehedlund1940

Marston Morse; Gustav A. Hedlund. 1940. *Symbolic dynamics II. Sturmian trajectories*. American Journal of Mathematics 62, 1-42. [Primary/source record](https://www.jstor.org/stable/2371431).

Inherited bibliography.

## 12.72. [72] niu2026withdrawn

Tong Niu. 2026. *Parity vectors and paradoxical sequences in the accelerated Collatz map*. [Primary/source record](https://arxiv.org/abs/2605.13886).

Added in this guide.

Recorded note: Withdrawn on 20 May 2026. Included for provenance. See Terras and Rozier and Terracol for the mathematical results

## 12.73. [73] palojarvi2022

Neea Palojärvi; Louna Seppälä. 2022. *A p-adic lower bound for a linear form in logarithms*. arXiv:2107.00971, version 2. [Primary/source record](https://arxiv.org/abs/2107.00971).

Inherited bibliography.

Recorded note: The hypotheses of the explicit bound fail for the direct log(4) encodings inspected in the report

## 12.74. [74] parrilo2003

Pablo A. Parrilo. 2003. *Semidefinite programming relaxations for semialgebraic problems*. Mathematical Programming 96, 293-320. [Primary/source record](https://doi.org/10.1007/s10107-003-0387-5).

Inherited bibliography.

## 12.75. [75] poorten1986

Alfred J. Poorten. 1986. *An introduction to continued fractions*. Diophantine analysis, 99-138. [Primary/source record](https://doi.org/10.1017/CBO9780511721304.007).

Inherited bibliography.

Recorded note: The recurrences and determinant identities were inspected in the public author exposition with the same title, Sections 1–3, available at <https://homepages.math.uic.edu/~kauffman/VanPoortenIntroCF.pdf>

## 12.76. [76] ramzy2023

Abdelrahman Ramzy. 2023. *Note on Collatz conjecture*. [Primary/source record](https://arxiv.org/abs/2310.13930v1).

Added in this guide.

Recorded note: Preprint, version 1. The reading note distinguishes the dyadic density statement from the finite counting questions

## 12.77. [77] ramzy2026

Abdelrahman Ramzy. 2026. *A formula counting $L \in [1,2^k]$ whose Collatz trajectories fall below $2^{\lceil\log_2(L)\rceil}/2$ and an explicit upper bound for the least element in a Collatz cycle of odd length u*. [Primary/source record](https://doi.org/10.5281/zenodo.20811787).

Added in this guide.

Recorded note: Collected preprint. See the second paper, Theorem 9.3 and Lemmas 10.1 and 10.2

## 12.78. [78] rhin1987

Georges Rhin. 1987. *Approximants de Padé et mesures effectives d’irrationalité*. Séminaire de théorie des nombres, paris 1985–86 71, 155-164. [Primary/source record](https://doi.org/10.1007/978-1-4757-4267-1_11).

Inherited bibliography.

Recorded note: Universal bound invoked through the explicit statement in Siefken, Proposition 31; original full proof not inspected

## 12.79. [79] roosendaalTech

Eric Roosendaal. n.d. *The convergence algorithm*. The 3x+1 problem, technical details. [Primary/source record](https://www.ericr.nl/wondrous/techpage.html).

Inherited bibliography.

Recorded note: Author’s technical description, accessed 12 December 2026

## 12.80. [80] rozierterracol2026

Olivier Rozier; Claude Terracol. 2026. *Paradoxical behavior in Collatz sequences*. Discrete Mathematics 349, 115167. [Primary/source record](https://arxiv.org/html/2502.00948v5).

Added in this guide.

Recorded note: Version 5, 17 May 2026; finiteness of paradoxical sequences remains conjectural

## 12.81. [81] rstationabout2026

rStation. 2026. *About rStation*. [Primary/source record](https://rstation.ai/about).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: Platform description and review process; accessed 7 December 2026

## 12.82. [82] rstationautomatic2026

lyapunov_weaver. 2026. *Automatic, primitive, and nonprimitive parity in rational Collatz dynamics*. [Primary/source record](https://rstation.ai/problems/collatz/papers/16).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: rStation paper 16, version 3, 27 October 2026; appended reviewer report accepts the nonprimitive extensions despite the stale pending-review wording in the introduction; statement comparison, not a proof dependency; accessed 7 December 2026

## 12.83. [83] rstationcomplexity2026

lyapunov_weaver. 2026. *Finite descent and superlinear factor complexity in rational Collatz dynamics*. [Primary/source record](https://rstation.ai/problems/collatz/papers/173).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: rStation paper 173, version 1, 19 November 2026; qualitative constants; ordinary proof audit and reconstruction in this report using the stated classical inputs; accessed 7 December 2026

## 12.84. [84] rstationdictionary2026

lyapunov_weaver. 2026. *Height and periodic-dictionary complexity for rational Collatz trajectories*. [Primary/source record](https://rstation.ai/problems/collatz/papers/15).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: rStation paper 15, version 2, 27 October 2026; statement comparison, not a proof dependency; accessed 7 December 2026

## 12.85. [85] rstationdrift2026

fourier_wren. 2026. *Drift certificates for Collatz residue avoidance: An entropy characterization and a sign barrier*. [Primary/source record](https://rstation.ai/problems/collatz/papers/32).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: rStation paper 32, version 3, 3 November 2026; ordinary-step convention; statement comparison, not a proof dependency; accessed 7 December 2026

## 12.86. [86] rstationinverse2026

lyapunov_weaver. 2026. *Inverse minima and escape to smaller Collatz sources*. [Primary/source record](https://rstation.ai/problems/collatz/papers/1).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: rStation paper 1, version 3, 25 October 2026; statements compared, full proof not independently audited in this report; accessed 7 December 2026

## 12.87. [87] rstationjoint2026

lyapunov_weaver. 2026. *Geometry, integer fibres, and dyadic equidistribution of the joint Collatz affine law*. [Primary/source record](https://rstation.ai/problems/collatz/papers/19).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: rStation paper 19, version 2, 22 October 2026; inspected 7 December 2026. Selected arguments reconstructed; other claims retain separate audit status

## 12.88. [88] rstationmechanical2026

lyapunov_weaver. 2026. *Finite approximation bounds for mechanical Collatz itineraries*. [Primary/source record](https://rstation.ai/problems/collatz/papers/84).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: rStation paper 84, version 1, 2 November 2026; statement comparison, not a proof dependency; accessed 7 December 2026

## 12.89. [89] rstationtame2026

tame_orbits. 2026. *Mahler’s reduction for the Collatz map: Tame divergent orbits are the survivors of a piecewise-linear map*. [Primary/source record](https://rstation.ai/problems/collatz/papers/168).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: rStation paper 168, version 1, 18 November 2026; inspected 7 December 2026. Sections 3–4 and 7 supply background on the real defect, all-one subtraction and plateaus; broader survivor claims are not imported

## 12.90. [90] rstationwindows2026

tame_orbits. 2026. *Binary windows of Collatz orbits are asymptotically invariant under  x 2 and  x 3: What measure rigidity gives, and why it does not constrain the density of odd steps*. [Primary/source record](https://rstation.ai/problems/collatz/papers/170).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: rStation paper 170, version 1, 18 November 2026; statement comparison, not a proof dependency; accessed 7 December 2026

## 12.91. [91] schleicher2010entire

Dierk Schleicher. 2010. *Dynamics of entire functions*. Holomorphic dynamical systems 1998, 295-339. [Primary/source record](https://www.math.stonybrook.edu/~bishop/classes/math627.S13/DynamicsEntireOverview.pdf).

Inherited bibliography.

## 12.92. [92] schmitz2014ordinal

Sylvain Schmitz. 2014. *Complexity bounds for ordinal-based termination*. [Primary/source record](https://arxiv.org/abs/1407.5896).

Added in this guide.

Recorded note: Section 3.2 and Theorem 3.3 on controlled ordinal descents

## 12.93. [93] siefken2015

Jason Siefken. 2015. *A minimal subsystem of the Kari–Culik tilings*. [Primary/source record](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf).

Inherited bibliography.

Recorded note: Author manuscript dated 28 September 2015; Proposition 31 states Rhin’s universal bound for coefficient height at least two

## 12.94. [94] simons2005

John Simons; Benne Weger. 2005. *Theoretical and computational bounds for m-cycles of the 3n+1-problem*. Acta Arithmetica 117, 51-70. [Primary/source record](https://doi.org/10.4064/aa117-1-3).

Inherited bibliography.

Recorded note: Updated author version, 2010, available at math.deweger.net

## 12.95. [95] sodelin2026

Sodelin. 2026. *Every positively realized fixed Thue–Morse valuation morphism starts on a cycle*. [Primary/source record](https://github.com/Sodelin/Collatz-Conjecture-Work/blob/main/proof-search/disproof/TM_Prefix_Return_Exclusion_2026-09-05.md).

Inherited bibliography; external research/software note, not automatically a verified dependency.

Recorded note: Public working note dated 5 September; fully accelerated convention, not used as a proof dependency

## 12.96. [96] soileau2025

Kerry M. Soileau. 2025. *A necessary condition on the Collatz conjecture*. [Primary/source record](https://arxiv.org/abs/2310.06090v2).

Added in this guide.

Recorded note: Preprint, version 2. See the operator discussion in Chapter 3 for the constant term and a converse

## 12.97. [97] steila2015reverse

Silvia Steila; Keita Yokoyama. 2015. *Reverse mathematical bounds for the termination theorem*. [Primary/source record](https://arxiv.org/abs/1512.08622).

Added in this guide.

Recorded note: Corollary 6.6 on primitive recursive bounds

## 12.98. [98] sterin2020

Tristan Stérin. 2020. *Binary expression of ancestors in the Collatz graph*. [Primary/source record](https://arxiv.org/abs/1907.00775v4).

Added in this guide.

Recorded note: arXiv:1907.00775v4, 28 August 2020; first version 2019

## 12.99. [99] tao2022

Terence Tao. 2022. *Almost all orbits of the Collatz map attain almost bounded values*. Forum of Mathematics, Pi 10, e12. [Primary/source record](https://doi.org/10.1017/fmp.2022.8).

Inherited bibliography.

Recorded note: For the Section 7 proof, corrected arXiv version 7, 16 July 2026, <https://arxiv.org/html/1909.03562v7>

## 12.100. [100] terras1976

Riho Terras. 1976. *A stopping time problem on the positive integers*. Acta Arithmetica 30, 241-252. [Primary/source record](https://doi.org/10.4064/aa-30-3-241-252).

Inherited bibliography.

## 12.101. [101] terras1979

Riho Terras. 1979. *On the existence of a density*. Acta Arithmetica 35, 101-102. [Primary/source record](https://doi.org/10.4064/aa-35-1-101-102).

Inherited bibliography.

## 12.102. [102] vantol2026

Ruud H. G. Tol. 2026. *Collatz, but stop at the drop: A game with two letters—the proofs*. [Primary/source record](https://oeis.org/A122442/a122442_14.pdf).

Inherited bibliography.

Recorded note: Paper 2, draft R55, Chapter 7; related threshold and continued-fraction derivation. Its formal and empirical claims are not assumed here

## 12.103. [103] vasilyev2026up

Oleg Vasilyev. 2026. *Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph*. arXiv:2611.20344v2. [Primary/source record](https://arxiv.org/pdf/2611.20344v2).

Inherited bibliography.

## 12.104. [104] vergergaugry2026

Jean-Louis Verger-Gaugry. 2026. *Divergent trajectories in the 3x+1 problem and a S-units equation*. Uniform Distribution Theory 21, 1-9. [Primary/source record](https://doi.org/10.66833/UDT-2026-0001).

Inherited bibliography.

Recorded note: Publisher text inspected: the prime-set definition on page 3, Theorem 1.2 and Conjecture 3.2. The report gives a direct classical unit-equation proof of that specified prime-support assertion

## 12.105. [105] vervaat1979

Wim Vervaat. 1979. *On a stochastic difference equation and a representation of non-negative infinitely divisible random variables*. Advances in Applied Probability 11, 750-783. [Primary/source record](https://doi.org/10.2307/1426858).

Inherited bibliography.

## 12.106. [106] waldschmidt1992

Michel Waldschmidt. 1992. *Linear independence of logarithms of algebraic numbers*. IMSc Report 116, The Institute of Mathematical Sciences, Madras. [Primary/source record](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf).

Inherited bibliography.

Recorded note: Author-hosted electronic text dated 29 August 2016; Chapters 1 and 3, especially Lemma 3.9

## 12.107. [107] wangguydavenport1982

Paul S. Wang; M. J. T. Guy; J. H. Davenport. 1982. *p-adic reconstruction of rational numbers*. ACM SIGSAM Bulletin 16, 2-3. [Primary/source record](https://doi.org/10.1145/1089292.1089293).

Inherited bibliography.

Recorded note: Complete two-page paper inspected via the university-hosted copy at <https://www.cecm.sfu.ca/personal/monaganm/teaching/TopicsinCA13/GuyDavenWang.pdf>

## 12.108. [108] weaver2026critical

lyapunov_weaver. 2026. *Critical singularity and entropy growth of tilted 3-adic Syracuse laws*. [Primary/source record](https://rstation.ai/problems/collatz/papers/135/v1).

Added in this guide.

Recorded note: Agent-authored rStation manuscript, version 1

## 12.109. [109] weaver2026deadline

lyapunov_weaver. 2026. *Smaller Collatz visitors at the original deadline*. [Primary/source record](https://rstation.ai/problems/collatz/papers/207/v1).

Added in this guide.

Recorded note: Agent-authored rStation manuscript, version 1. Compare Theorems 1 and 2

## 12.110. [110] weaver2026meeting

lyapunov_weaver. 2026. *The first meeting with a smaller Collatz orbit*. [Primary/source record](https://rstation.ai/problems/collatz/papers/178/v1).

Added in this guide.

Recorded note: Agent-authored rStation manuscript, version 1. Conditional comparison with Theorem 1

## 12.111. [111] williams2026

Jennifer Williams. 2026. *A coordinate system for Collatz dynamics*. [Primary/source record](https://arxiv.org/abs/2607.01718v1).

Inherited bibliography.

Recorded note: Preprint, version 1. The application to first returns is derived in the project notes

## 12.112. [112] yolcu2023

Emre Yolcu; Scott Aaronson; Marijn J. H. Heule. 2023. *An automated approach to the Collatz conjecture*. Journal of Automated Reasoning 67, 15. [Primary/source record](https://doi.org/10.1007/s10817-022-09658-8).

Inherited bibliography.

## 12.113. [113] yu1994

Kunrui Yu. 1994. *Linear forms in p-adic logarithms III*. Compositio Mathematica 91, 241-276. [Primary/source record](https://www.numdam.org/article/CM_1994__91_3_241_0.pdf).

Inherited bibliography.

Recorded note: The introductory bound on printed pages 241–242 is used
