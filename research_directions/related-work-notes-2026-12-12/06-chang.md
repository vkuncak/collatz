# 6. What a single bit tells us about a Syracuse orbit

Edward Y. Chang, [*A Structural Reduction of the Collatz Conjecture to One-Bit Orbit Mixing*](https://arxiv.org/abs/2603.25753v1),
24 March 2026. References to pages and numbered claims are to
[v1](https://arxiv.org/pdf/2603.25753v1). For reference [3] we used
[the cited companion paper, v2](https://arxiv.org/pdf/2603.11066v2).

**Assessment.** The bit identifies a genuine local event. Its two
outcomes are equally likely under the classical law for random odd
starts. The proposed reduction to pointwise balance fails. Every finite
string of outcomes occurs as the **entire** sample on some arbitrarily
large starts that reach 1. All the observations can even be made at
landings in $20\bmod 27$. There is a simple valid orbitwise criterion
modulo 8, given below, whose proof identifies the missing growth information.

## What is being sampled?

Write $U$ for Chang's odd-to-odd map and reserve $T$ for the project's
shortcut map. At odd input $n_i$ put

$$
a_i=v_2(3n_i+1),\qquad n_{i+1}=U(n_i)=\frac{3n_i+1}{2^{a_i}},
\qquad X_i=[a_i\ge2]=[n_i\equiv1\pmod4].
$$

Brackets indicate truth values. In this paper $X_i=1$ means a burst.
At the end of a burst run, $a_i\ge2$ and $a_{i+1}=1$. The subclass
$n_i\equiv1\pmod8$ is exactly $a_i=2$. In that subclass the two
possible labels of an ending are characterized by

| $n_i\bmod32$ | Valuations starting at $i$ | Length of the following gap |
|---|---|---|
| 9 | $2,1,1$ | At least two |
| 25 | $2,1,a_{i+2}$ with $a_{i+2}\ge2$ | One |

Indeed $U(8u+1)=6u+1$. For odd $u$ this is 7 or 3 modulo 8 according
as $u$ is 1 or 3 modulo 4. One more odd step gives respectively 3 or 1
modulo 4. This proves Lemma 4.1 and (8)–(9) in their intended domains.
Occurrences of the two residues already select the relevant endings.

## Counterexamples to the proposed pointwise test

Equation (16) on p. 9 asks for the fraction of 9s among these labels
to be within $\delta$ of $1/2$ for every odd start above $2^{68}$.
Take $k=44$. The complete Syracuse orbit is

$$
\frac{8\cdot4^k-29}{27}
\longrightarrow \frac{2\cdot4^k-5}{9}
\longrightarrow \frac{4^k-1}{3}
\longrightarrow 1 .
$$

The start exceeds $2^{71}$, the valuations are $2,1,88$, and the
only label is 25. The deviation is $1/2$. There are also arbitrarily
large starts with an empty sample, for instance $(4^k-1)/3$ itself.

### Completing arbitrary valuation lists

The same obstruction persists for arbitrarily large sample sizes.
Fix a finite list $a_0,\ldots,a_{t-1}\ge1$, an integer $b$ and
$d\ge0$. There are arbitrarily large positive odd starts $x\equiv b$
modulo $3^d$ that realize the list and then reach 1 in **one more**
Syracuse step.

To see this, put $A_0=B_0=0$ and set

$$
A_{i+1}=A_i+a_i,\qquad B_{i+1}=3B_i+2^{A_i}.
$$

The prescribed final odd value $y$ obeys
$2^{A_t}y=3^t x+B_t$. Choose $y=(4^k-1)/3$ by solving

$$
4^k\equiv1+3\big(B_t+3^t b\big)2^{-A_t}\pmod{3^{t+d+1}}.
$$

The right side is 1 modulo 3. The powers of 4 exhaust that subgroup,
since $v_3(4^{3^j}-1)=j+1$ by successive cubing. Hence $k$ may be
arbitrarily large. Solving for $x$ now gives an integer in the requested
class. Every formal intermediate value is a dyadic rational. Working
backwards from an odd integer $y$, the relation
$3n_i=2^{a_i}n_{i+1}-1$ makes $3n_i$ an odd integer, so the dyadic
$n_i$ is an odd integer too. For large $k$ all these values exceed 1
and all the valuations are exact. The last valuation is $2k$.

### Every string of labels occurs at landings

Take $b=20,d=3$. For each requested label, in order, concatenate the
following lists and apply the construction.

| Label | Valuation list | Shortcut steps |
|---|---|---|
| 25 | $(2,1)$ | 3 |
| 9 | $(2,1,1,1,3)$ | 8 |

The initial 2 in each list is its only marked position. After a short
list the next valuation is at least 2, including at the final $y$.
In the longer list the third valuation is 1. The extra 3 and the final $2k$
cannot add a label for large $k$.

The list $(2,1)$ takes $n$ to $(9n+7)/8$ and preserves $20\bmod27$.
The remaining $(1,1,3)$ takes $z$ to $(27z+19)/32$, always $20\bmod27$.
Thus every marked position is in the landing section. In shortcut time
the first three steps have residues
$20\to17\to22\to20$. For $n=20+27i$ the corresponding index map is

$$
F(i)=\frac{9i+1}{8}.
$$

Labels 9 and 25 correspond to $i\equiv15$ and $31\pmod{32}$
respectively. The longer list uses one more landing through residues
$20\to17\to26\to26\to13\to20$.

This disproves every tolerance below $1/2$ in the stated finite test.
A tolerance of at least $1/2$ imposes no constraint on nonempty samples.
The one-sided inequality in Remark 5.18 also differs from a two-sided
balance condition. For example, a sample consisting entirely of 9s
satisfies $B_9\ge B_{25}$ with maximal deviation. An asymptotic question
restricted to putative orbits avoiding 1 would require a separate argument.

## What the counting results prove

The fixed-list law is classical. See [Kontorovich and Miller, §5.1,
pp. 13–14, (5.6) and Theorem 5.2](https://arxiv.org/pdf/math/0412003v2#page=13),
crediting Kontorovich and Sinai for starts prime to 6, and
[Tao, Remark 1.10](https://arxiv.org/pdf/1909.03562v6#page=7) and
[Lemma 2.1](https://arxiv.org/pdf/1909.03562v6#page=14).
The [report's exact source filter](../../research_report/sections/conditional_obstructions.tex)
gives the same calculation. The prescribed list occurs exactly when

$$
3^t x+B_t\equiv2^{A_t}\pmod{2^{A_t+1}}.
$$

This is one odd class. Its relative natural density among odd inputs
is $2^{-A_t}=\prod_i2^{-a_i}$. Thus the limiting valuations are
independent with $\Pr(a_i=h)=2^{-h}$ for $h\ge1$. The $X_i$ are fair
bits and each marked label has probability $1/16$ at any fixed time.
The companion's Theorem 10.58 on p. 64 states this valuation law too.

**The finite count in Theorem 4.2.** $U$ does not descend to residues
modulo $2^K$. For example, 5, 37 and 101 are all 5 modulo 32 and
have images 1, 7 and 19. Use the representatives $0<n<2^K$ with $K\ge5$. For
$2\le a\le K-3$ and either $u=3$ or $7$, the condition

$$
3n+1\equiv2^a u\pmod{2^{a+3}}
$$

counts $2^{K-a-3}$ representatives per outcome. At $a=K-2$ the odd
quotient $u$ is below 12 and must satisfy $2^a u\equiv1\pmod3$.
Among $3,7,11$ only 7 qualifies for even $K$ and only 11 for odd $K$.
At higher valuations no quotient qualifies. Consequently

$$
C_3+C_7=2^{K-3}-1,\qquad C_3-C_7=(-1)^{K+1}.
$$

Table 1 has this sign. Theorem 4.2(ii) prints the opposite sign.
The $a=2$ contribution is exactly balanced as claimed.

The five classes in Proposition 5.14 are correct if reachability
means **some lift**. Representatives 37, 9, 117, 25 and 29 witness
the respective classes 5, 9, 21, 25 and 29. Classes 1 and 17 give
valuation 2 with image 1 modulo 4. Class 13 gives valuation 3 with
the same image modulo 4. Equation (10) on p. 6 cannot specify a
permutation modulo 32. Inputs 3 and 35
give 5 and 53. Even the two-step example of §5.3 needs more than
six input bits. Starts 25 and 89 agree modulo 64, both have valuations
$(2,1)$, and give 29 and 101 after two steps, distinct modulo 32.

### A quantitative version for typical starting indices

Choose $j$ uniformly among the odd indices $0\le j<2^B$ and start
at $20+27j$. Fix $0<c<1/2$ and $0<\delta<1/2$. Among the first
$R=\lfloor cB\rfloor$ Syracuse valuations, count labels determined
by triples inside the sample. One may additionally require the
marked input to lie in the landing section. In either version, except
with probability exponentially small in $B$, there are at least
$\lfloor R/6\rfloor/256$ labels and their fraction of 9s differs
from $1/2$ by less than $\delta$.

Indeed the starts are uniform over odd classes modulo $2^B$. The
list law agrees exactly with the independent model on lists with
$A_R<B$. The remaining mass is
$\Pr(\operatorname{Bin}(B-1,1/2)<R)$, exponentially small by the
waiting-time description of geometric variables. In the independent
model, selecting a time $i$ uses only valuations through $a_{i+1}$.
The optional residue check also uses only earlier valuations because
division by 2 is invertible modulo 27. The next bit $X_{i+2}$ is
fresh. Conditioning successively at these selection times makes the
sequence of labels independent fair choices.

For a count bound, in disjoint groups of six valuations require the
first five to be $(1,2,1,2,1)$. This event has probability $1/128$
and forces a selection in the section. Its first three steps
map $n$ to $(27n+23)/16\equiv20\pmod{27}$. A binomial lower-tail
bound gives the claimed count and guarantees infinitely many selections
in the infinite model. For each possible count $m$ above the threshold,
apply the fair-coin bound $2e^{-2m\delta^2}$ to the **first** $m$
labels and sum over $m$. This avoids conditioning on the final count.
The result has the same growing-horizon restriction as the project's
[typical landing analysis](../landing-dynamics-2026-12-12/TYPICAL.md).

## Where the reduction loses information

**Low depths.** The pair and triple counts in Propositions 3.1–3.2
are exact for cyclic samples, with endpoint errors of order $1/T$
for linear samples. At each further depth, fixing the shorter block
frequencies fixes the row and column sums of each two-by-two table
of frequencies of $bwc$, indexed by bits $b,c$ with interior $w$.
One free entry per table gives the counts in Propositions 3.3–3.4,
as dimensions before nonnegativity constraints. This calculation
does not identify the blocks contributing positive discrepancies.

**Equations (6) and (7).** For cyclic words containing both symbols,
their right sides give
the frequency of a strict majority of ones in windows of length three
and four. For triples, correcting the center bit on 101 and 010 gives
$\rho+(N_1-M_1)/T$ in the paper's notation. For four letters the
windows 1111, 1110 and 0111 contribute
$\sum_{L_i\ge3}(L_i-1)=\rho T-m-M_2$. The windows 1101 and 1011
contribute $2N_1-C_T$ with cyclic adjacency. Linear counts change
these formulas by $O(1/T)$.

Proposition 3.5 instead defines $E_4$ by frequency **above the product
law**. For repeated `111000`, all six observed triples have frequency
$1/6>1/8$. All six observed quadruples also have frequency $1/6>1/16$.
Thus the mass on the excess set at either depth is 1, while (6) and
(7) give $1/2$ and $1/3$ and both upper envelopes give $2/3$.
The discrepancy persists for long linear samples. The completion
argument realizes every such binary prefix by taking $a_i=1+X_i$.

**Even perfect block frequencies miss the division totals.** Fix any
finite depth and take a cyclic binary de Bruijn word of order at least
that depth and at least three. Such a word is obtained by traversing
each length-$k$ word once as an edge from its length-$(k-1)$ prefix
to its suffix. The graph is connected and balanced. All shorter blocks
have the fair product frequencies. Compare two valuation lists.

* Set $a_i=1+X_i$ throughout.
* Raise $a_i$ from 2 to 3 at occurrences of 11, at the first position
  of the pair.

Both have the same burst runs and exactly balanced labels, supplied
by 100 and 101. Their mean valuations are $3/2$ and $7/4$, on
opposite sides of $\log_2 3$. Thus $3^t/2^{A_t}$ grows exponentially
in one case and shrinks exponentially in the other. Arbitrarily many
periods of either list can be completed to 1. Cut the word just before
a 1 so the final burst at $y$ supplies the same next bit as the cyclic
continuation if the last position is a gap. For any fixed number of
periods the initial value can be made large enough that the additive
offset does not change the sign of the net growth over those periods.
This directly tests the proposed chain of identities on p. 11.

**The companion paper uses different hypotheses.** In [Definition 2.5,
p. 6](https://arxiv.org/pdf/2603.11066v2#page=6), a burst has
$v_2(n_i+1)\ge2$, so $n_i\equiv3\pmod4$. This is $X_i=0$ here.
[Hypothesis 9.3, p. 42](https://arxiv.org/pdf/2603.11066v2#page=42)
sums discrepancies of residue distributions over all depths.
Equation (3) here uses a finite sum for blocks of $X$. Even the
fixed orbit of 1 has point mass at 1 at every depth, while its
all-ones burst sequence agrees exactly with the product law at
$\rho=1$. The cited
[Proposition 10.31, p. 56](https://arxiv.org/pdf/2603.11066v2#page=56)
counts all lifts of a class. It supplies no bound on successive visits
of an orbit as in Proposition 5.16. Item 10.33 is a remark about
amplification. The bit-growth claim of Lemma 5.15 fails directly.
Starting at $1+2\cdot4^h$ gives $n_i=1+2\cdot3^i4^{h-i}$ through $i=h$,
with all $h$ valuations equal to 2. Bit length decreases by
$(2-\log_2 3)h+O(1)$ at burst density one. Also, Route C on p. 12
has the direction of the dyadic metric reversed. On one odd shortcut
branch $|(3x+1)/2-(3y+1)/2|_2=2|x-y|_2$.

**Numerical check.** Stopping at the first 1 from 27 gives 41 Syracuse
steps, 17 burst inputs, and nine burst endings, at
$41,121,137,233,445,377,425,2429,61$. Hence $(B_9,B_{25})=(4,2)$.
The figures of 18 burst inputs, ten endings and a 5–4 split on
p. 9 disagree with the definitions.

## A valid fixed-modulus question

Continue the Syracuse orbit at its fixed point 1. Collatz is equivalent
to the following assertion for every odd start.

$$
\limsup_{t\to\infty}\frac1t\sum_{i<t}
\big(1+[n_i\equiv1\pmod4]+[n_i\equiv5\pmod8]\big)
>\log_2(16/5).
$$

The summand is $\min(a_i,3)$. A successful orbit eventually gives 2.
On an orbit avoiding 1 every image is coprime to 3, so $n_i\ge5$
for $i\ge1$. Multiplying the ratios
$n_{i+1}/n_i=(3+1/n_i)2^{-a_i}$ gives

$$
\sum_{i=1}^{t-1}a_i\le (t-1)\log_2(16/5)+\log_2 n_1.
$$

This contradicts the displayed condition. The uniform odd mean is
$7/4>\log_2(16/5)$. The unsolved part is to control this lower bound
on the average division count along each actual orbit.

### A one-bit version with a different selection rule

In shortcut time, sample the parity of $T^j(x)$ for $j\ge1$ whenever
one of the preceding two inputs was odd. At $j=1$ use just the input
at time zero. The selection is decided before observing the bit. Under
the independent fair parity law the sampled bits are therefore fair.

**Collatz is equivalent to requiring that the limiting upper fraction
of even samples be at least $1/2$ for every odd start.** A successful
orbit eventually alternates and every late bit is sampled. To prove
the converse, group the shortcut inputs after each odd value up to and
including the next odd value. This group contributes $1+X_i$ samples,
of which $X_i+Y_i$ are even, where $Y_i=[a_i\ge3]$. Indeed only
the first two positions of the group are sampled, or just the first
for a group of length one.

On an orbit avoiding 1, each odd image is at least 7 since $U(5)=1$.
The preceding product bound now gives

$$
\limsup_{t\to\infty} z_t\le\beta=\log_2(22/7)-1<2/3,
\qquad z_t=\frac1t\sum_{i<t}(X_i+Y_i).
$$

The strict inequality follows from $22^3<32\cdot7^3$. Since
$X_i\ge Y_i$, the even fraction through $t$ groups is at most
$z_t/(1+z_t/2)$. A partial last group adds at most two samples.
Thus the limiting upper fraction is at most
$\beta/(1+\beta/2)<1/2$. This proves the equivalence while leaving
the required pointwise estimate open.
