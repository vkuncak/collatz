# The finite factor graph, its terminal factor, and bounded excursions

**Status.** Sections 1--5 are unconditional, self-contained finite
combinatorics. Section 6 proves an elementary implication **conditional
on Assumption FT**, the finite descent theorem stated in rStation
paper 173/v1. This first component does not itself audit the deep proof.
The subsequent ordinary proof reconstruction is now complete in
[paper173/](paper173/); the report adopts FT with its full hypotheses
and qualitative constants. The conditional organization below is
retained to make this elementary component's dependencies explicit.

The source being compared is Lyapunov Weaver, *Finite descent and
superlinear factor complexity in rational Collatz dynamics*, paper 173,
version 1, 19 November 2026:
<https://rstation.ai/problems/collatz/papers/173>.
Our graph statements reproduce its elementary interface with explicit
constants and boundary conventions. No priority claim is made.

## 1. Finite words and the actual graph walk

Let \(w=w_0\cdots w_{T-1}\) be a nonempty binary word. For
\(1\le k\le T\), let \(\mathcal F_w(k)\) be its distinct
contiguous factors of length \(k\), and put

\[
p_w(k)=|\mathcal F_w(k)|,\qquad p_w(T+1)=0.
\]

The order-\(k\) factor graph has vertices \(\mathcal F_w(k)\).
Each distinct length-\((k+1)\) factor is an edge from its length-\(k\)
prefix to its length-\(k\) suffix. Edges are factors, not occurrences.
Every vertex has outdegree zero, one, or two.

The observed word nevertheless specifies an occurrence walk

\[
v_i=w_i\cdots w_{i+k-1},\qquad 0\le i\le T-k.
\]

It traverses the edge beginning at position \(i\) for
\(0\le i<T-k\), and ends at the terminal vertex
\(\tau=v_{T-k}\). The terminal vertex may also occur earlier;
its outdegree need not be zero. This is the boundary issue that matters.

## 2. Branching and the terminal correction

Let \(R(k)\) be the number of vertices with outdegree two and
\(D(k)\) the number with outdegree zero.

**Lemma 1.** For every \(1\le k\le T\),

\[
R(k)=p_w(k+1)-p_w(k)+D(k),\qquad D(k)\le1.
\tag{1}
\]

**Proof.** Any occurrence before position \(T-k\) supplies an
outgoing edge. Hence a vertex with no outgoing edge can only be
\(\tau\), giving \(D(k)\le1\). Counting edges by their source
gives

\[
p_w(k+1)=2R(k)+\bigl(p_w(k)-R(k)-D(k)\bigr),
\]

which rearranges to (1). This also covers \(k=T\): there is one
vertex, no edge, and \(D(T)=1\). \(\square\)

For finite words, complexity need not be nondecreasing. For example,
\(w=01\) has \(p_w(1)=2\), \(p_w(2)=1\), and \(D(1)=1\).
Dropping \(D(k)\) from (1) would give an impossible negative number
of branching vertices. The usual infinite-word right-extension argument
does not justify dropping this term in a finite window.

We also need a finite replacement for monotonicity.

**Lemma 2.** If \(1\le k\le n\le T\), then

\[
p_w(k)\le p_w(n)+n-k.
\tag{2}
\]

**Proof.** A length-\(k\) factor with an occurrence beginning no
later than \(T-n\) is the prefix of a length-\(n\) factor.
There are at most \(p_w(n)\) such distinct prefixes. Any remaining
factor must occur in one of the \(n-k\) final starting positions
\(T-n+1,\ldots,T-k\). Count those positions individually.
\(\square\)

## 3. An order with few branching vertices

**Proposition 3.** Suppose \(T\ge n\ge2\), set
\(F=p_w(n)\ge1\), \(m=\lfloor n/2\rfloor\), and
\(a=\lceil n/2\rceil\). Some \(a\le k<n\) satisfies

\[
R(k)\le1+\left\lfloor\frac{F-1}{m}\right\rfloor,
\qquad
p_w(k)\le F+n-k.
\tag{3}
\]

If \(F\le An\), the same choice satisfies

\[
R(k)\le3A+1,\qquad p_w(k)\le(2A+1)k.
\tag{4}
\]

**Proof.** Sum (1) over the \(m=n-a\) orders from \(a\)
through \(n-1\). Telescoping and \(p_w(a)\ge1\) give

\[
\sum_{j=a}^{n-1}R(j)
=F-p_w(a)+\sum_{j=a}^{n-1}D(j)
\le F-1+m.
\]

Some integer \(R(k)\) is at most the floor of this average.
The bound on \(p_w(k)\) is (2). Since \(n/m\le3\) for
\(n\ge2\), the first inequality in (4) follows. Since
\(n\le2k\),

\[
p_w(k)\le An+n-k\le(2A+1)k.
\]

No recurrence, minimality, or infinite extension of \(w\) has been
assumed. \(\square\)

## 4. Mark the terminal vertex even when it has outgoing edges

Fix an order \(k\). Mark every branching vertex and also \(\tau\),
counting it once if it is already branching. Let \(M\) be the marked
set, \(B=|M|\), and \(P=p_w(k)\). Then

\[
1\le B\le R(k)+1.
\]

Every unmarked vertex has exactly one outgoing edge: it is not branching,
and by Lemma 1 the only possible dead end is the marked terminal vertex.

**Lemma 4 (no repeated unmarked vertex in an excursion).** In the
observed walk, the path before the first marked visit contains no
repeated unmarked vertex. Nor does the interior of a path between two
consecutive marked visits.

**Proof.** Suppose an unmarked vertex repeats before the next marked
visit. Because each unmarked vertex has a unique outgoing edge, the
walk has entered a deterministic cycle containing only unmarked
vertices. All subsequent vertices are then unmarked. But the finite
walk ends at \(\tau\in M\), a contradiction. The next marked visit
exists even for the initial segment because the final visit is marked.
\(\square\)

**Proposition 5 (bounded excursions and arc types).** The initial
path to a mark has at most \(P-B\) edges. A path between consecutive
marked visits has at most \(P-B+1\) edges. There are at most \(2B\)
distinct such paths, where a path type retains its source, edge sequence,
and destination.

**Proof.** If the first mark is at occurrence position \(i\), the
\(i\) preceding vertices are distinct and unmarked by Lemma 4.
There are \(P-B\) unmarked vertices in total. For consecutive
marked visits at positions \(i<j\), the \(j-i-1\) interior vertices
are distinct and unmarked, so \(j-i\le P-B+1\).

For the type count, fix a marked source and one of its outgoing edges.
Following that edge determines the entire continuation until the next
mark, since all interior vertices have unique outgoing edges. Such a
continuation reaches a mark: the edge occurs in the observed word, and
that occurrence has a later marked visit. Thus each marked outgoing
edge determines exactly one path type. Conversely each type begins
with such an edge. There are at most two outgoing edges per mark.
\(\square\)

This proof counts types, not the number of visits. The same arc may be
used arbitrarily often. At the order in Proposition 3, one obtains the
explicit bounds

\[
B\le2+\left\lfloor\frac{F-1}{m}\right\rfloor,
\qquad
B\le3A+2\quad\text{if }F\le An.
\]

Thus low local complexity gives boundedly many arc types of length
\(O_A(n)\). It does not supply a bounded-length sequence of arc labels.

### Why the terminal mark is indispensable

Take \(w=01010\), \(k=2\). The graph has vertices \(01,10\)
and edges \(01\to10\to01\). There is no branching vertex and no
dead end. The terminal factor \(01\) has an outgoing edge because
it also occurred earlier. Marking only branching vertices, or only
branching vertices and dead ends, produces no mark at all. Marking the
terminal factor gives two occurrences of the length-two arc labelled
\(01\), and the terminal factor is retained separately. This example
also attains the bound \(P-B+1=2\).

## 5. Exact labels and reconstruction

If a compressed arc runs from occurrence position \(i\) to \(j\),
label it with

\[
w_iw_{i+1}\cdots w_{j-1}.
\]

This is the sequence of first letters of the visited factor vertices,
excluding the terminal vertex of that arc. Its length is the number
of graph edges, \(j-i\). Let \(i_0\) be the first marked position,
let \(Q_1,\ldots,Q_h\) be the actual arc-label sequence, and let
\(S=w_{T-k}\cdots w_{T-1}\). Then the exact string identity is

\[
w=(w_0\cdots w_{i_0-1})\,Q_1\cdots Q_h\,S.
\tag{5}
\]

It holds by partitioning the positions before \(T-k\); \(S\)
supplies the final \(k\) positions. An empty initial segment or empty
arc sequence is allowed. Omitting \(S\) would lose actual parity bits
at precisely the endpoint relevant to a finite divisibility argument.

These results concern the original finite word. They do not license an
arbitrary infinite continuation of the compressed graph, a claim about
the sign of the odd-count excess, or identification of a repeated word
with a repeated Collatz state.

## 6. Conditional implication: finite descent gives all-length superlinearity

This section uses one explicitly unproved assumption. It is the
finite theorem stated in Section 1 of paper 173/v1, expressed in a form
suited to the implication below. The proof of that external theorem,
including its unit equations and Subspace-Theorem applications, is not
part of this component.

**Assumption FT.** For every \(A>0\), \(0<\eta\le1\), and
\(b\ge0\), there are integers \(K\ge2,X_0\ge4\) such that:
if a signed rational \(y\) has reduced odd denominator at most
\(|y|^b\), \(|y|\ge X_0\), and
\(n=\lfloor\log_2|y|\rfloor\), then

\[
|C^t(y)|\ge|y|^\eta\quad(0\le t\le Kn)
\quad\Longrightarrow\quad
p_{w_y(Kn)}(n)>An.
\tag{FT}
\]

Here \(w_y(Kn)\) is the first \(Kn\) shortcut parity bits, with
finite factors wholly contained in this word.

We first establish the elementary orbit facts used in the transfer.
Write a signed rational start as \(x_0=a_0/d\), where \(d>0\)
is odd, and retain that fixed denominator. The shortcut recurrence is

\[
x_t=a_t/d,\qquad
a_{t+1}=
\begin{cases}
a_t/2,&a_t\text{ even},\\
(3a_t+d)/2,&a_t\text{ odd}.
\end{cases}
\tag{6}
\]

Thus every \(a_t\) is an integer, and every reduced denominator
divides \(d\). Also

\[
|C(x)|\le\tfrac32|x|+\tfrac12.
\tag{7}
\]

Call the orbit aperiodic when no state repeats. In that case the
\(a_t\) are pairwise distinct. Only finitely many integers have
magnitude at most any fixed bound; hence

\[
|x_t|\longrightarrow\infty.
\tag{8}
\]

**Conditional Proposition 6.** Assume FT. For every aperiodic signed
rational shortcut orbit with odd denominator, the factor complexity
\(P(n)\) of its entire one-sided parity word satisfies

\[
\lim_{n\to\infty}P(n)/n=\infty.
\tag{9}
\]

**Proof.** Fix \(A>0\), and choose FT's constants for
\(\eta=1,b=1\). Consider any sufficiently large integer \(n\)
such that

\[
2^n>|x_0|,\qquad 2^n\ge\max(X_0,d),\qquad n\ge1.
\]

By (8), there is a last index \(j_n\) with \(|x_{j_n}|<2^n\).
It exists because \(x_0\) satisfies this inequality. Every subsequent
state has magnitude at least \(2^n\), while (7) gives

\[
2^n\le|x_{j_n+1}|
<\tfrac32\,2^n+\tfrac12<2^{n+1}.
\tag{10}
\]

The tail beginning at \(j_n+1\) attains a minimum magnitude: its
magnitudes tend to infinity, so a minimum is attained in a finite
initial portion. Let \(y=x_{s_n}\) be a state attaining it. Then

\[
2^n\le|y|<2^{n+1},\qquad
|C^t(y)|\ge|y|\quad(t\ge0).
\tag{11}
\]

Its reduced denominator is at most \(d\le|y|\), its magnitude is
at least \(X_0\), and its FT length parameter is exactly the chosen
integer \(n\). Assumption FT therefore gives
\(p_{w_y(Kn)}(n)>An\). Every factor in that finite tail window is a
factor of the original infinite parity word, so \(P(n)>An\).

This holds for every sufficiently large integer \(n\). Since
\(A>0\) was arbitrary, it proves (9). \(\square\)

The index \(s_n\) is not bounded quantitatively by this argument.
No such bound is needed for (9), but the proof cannot supply the report's
explicit residual deadlines. Nor does it prove FT, a low-complexity
premise for an actual tail, absence of nontrivial cycles, or the Collatz
conjecture.

## 7. Verification and classical ingredients

The graph proofs use the pigeonhole principle, edge counting, and the
determinism of a finite walk with one outgoing edge per unmarked vertex.
The orbit transfer uses only the fixed-denominator integer lattice,
the triangle inequality, and attainment of a minimum for a sequence
tending to infinity. All of these steps are proved above. The classical
infinite-word complexity setting is described by Morse and Hedlund,
*Symbolic Dynamics* (1938),
<https://doi.org/10.2307/2371264>; no infinite-word theorem is applied
without a finite boundary correction.

`verify_factor_graph.py` checks the graph statements on every binary
word of lengths 1 through 12. It explicitly checks terminal factors
of outdegree zero, one, and two, and the recurring terminal-factor
example above. `receipt.json` records the exact finite scope and hashes.
These controls can expose an endpoint or counting error; they are not
a computational proof of the arbitrary-length lemmas or Assumption FT.
