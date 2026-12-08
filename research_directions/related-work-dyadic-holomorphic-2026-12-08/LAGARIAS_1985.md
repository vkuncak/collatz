# Lagarias (1985): theorem scope and the prescribed residual source

Review date: 8 December 2026.

**Outcome.** The most useful connection is exact: the residual Mersenne
input is the *least representative* of its parity cylinder at any first
coefficient crossing. It is therefore precisely the representative left
unsettled by Lagarias's Theorem E. The proof below makes this comparison
without assuming that a coefficient crossing exists. The density and
ergodic results supply background and useful bounds, but do not remove
this source-specific exception.

This is a literature-scope review and a set of elementary comparisons
with the current report. It proves no new residual descent theorem and
does not recover the stronger, unproved late-session claims described
in [CONTINUATION.md](../../CONTINUATION.md). No Lean replay was performed.

## 1. Source and convention audit

The correct title is **The 3x + 1 Problem and Its Generalizations**,
Jeffrey C. Lagarias, *The American Mathematical Monthly* **92**(1)
(1985), 3--23. The existing `lagarias1985` bibliography entry already
has this title and the publisher DOI.

Sources consulted:

- [Publisher record and DOI](https://doi.org/10.1080/00029890.1985.11971528).
- [JSTOR record](https://www.jstor.org/stable/2322189), with DOI
  `10.2307/2322189`.
- [Author's publication list](https://websites.umich.edu/lagarias/papers.html),
  which links the full [SFU presentation](https://www.cecm.sfu.ca/organics/papers/lagarias/index.html).
- [Author-linked HTML text and contents](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/paper.html).
  Its title page is dated 16 January 1996; it is a later presentation,
  not evidence that later annotations were present in 1985.
- [Scan of the original 1985 article](https://web.williams.edu/Mathematics/sjmiller/public_html/372Fa15/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf).
  Printed page $p$ is PDF page $p-2$. The theorem/page references below
  use the original printed pagination.

The HTML was read for structure and attribution. Its mathematical images
are incompletely extracted. Relevant statements were cross-checked against
indexed text of the original scanned pages, particularly printed pp. 8--11
for admissibility and Theorem E. A direct local download of the scan returned
HTTP 403 and the web screenshots returned image placeholders; this review
does not claim a successful visual inspection of those pages. The primary
statements used below are also identifiable in the author-linked sections.

Throughout this review, the map is the **shortcut map**

\[
T(x)=\begin{cases}x/2,&x\equiv0\pmod2,\\(3x+1)/2,&x\equiv1\pmod2.
\end{cases}
\]

It is the map in Lagarias's equation (2.1), printed p. 4, and the report's
`intro:map`. Every $k$ below counts shortcut steps. For a positive integer
$N$, set

\[
s_j=\#\{0\le i<j:T^i(N)\text{ is odd}\},\qquad
\lambda_j=3^{s_j}/2^j,
\]

\[
\omega(N)=\min\{j\ge1:\lambda_j<1\},\qquad
\sigma(N)=\min\{j\ge1:T^j(N)<N\},
\]

with the value $+\infty$ when the relevant set is empty. First descent
$\sigma$, first coefficient crossing $\omega$, and time to reach one
are different quantities. The report's finite parity counts continue the
$1,2$ cycle when needed; this does not change a first-descent assertion
from $N>1$.

### Relevant source statements: compact index

Here $F(k)=d\{N:\sigma(N)\le k\}$,
$\theta=\log 2/\log 3$, and
$\eta=1+\theta\log_2\theta+(1-\theta)\log_2(1-\theta)>0$.

| Original location | Scope and attribution |
| --- | --- |
| A, p. 6 | $F(k)$ exists and tends to one; Terras, independently Everett. |
| B, p. 7; L, p. 17 | Finite parity coding permutes residues; the infinite code is a continuous measure-preserving bijection. |
| C, pp. 8--9 | Admissible words characterize coefficient stopping; Terras. |
| D, pp. 9--10; F, p. 12 | $1-F(k)\le2^{-\eta k}$; the number without finite descent below $X$ is $O(X^{1-\eta})$. |
| E, p. 11 | For effective $k_0$, every member of an admissible length-$k\ge k_0$ cylinder descends at $k$, except possibly its least member. |
| I, pp. 14--15 | For a positive cycle of period $k$, least member $m$, and convergents $p_j/q_j$ of $\log_2 3$, $j\ge4$: $k>\tfrac32\min(q_j,2m/(q_j+q_{j+1}))$; Crandall. |
| K, p. 17 | Shortcut dynamics preserves Haar measure and is strongly mixing; Matthews--Watts. |
| P, p. 19 | Some explicitly constructible periodically linear maps have undecidable power-of-two reachability; Conway. |

This index attributes the surveyed results to their named authors. The
review uses Theorem E's conclusion, not a new proof of its logarithmic-form
input. It does not turn the survey's statements into priority claims for
the present project.

## 2. Exact comparison: the exception in Theorem E is our source

This section is a derivation in the report's notation. Its input from the
paper is only Theorem E in the index above, with admissibility specified
below. The paper's definition is on printed p. 8; its source cylinder is
the progression with least representative in $[0,2^k)$.

Let $w=\epsilon_0\cdots\epsilon_{k-1}$ be a chronological parity word,
and put $s_j=\sum_{i<j}\epsilon_i$. The admissibility condition relevant
to Theorem E is

\[
3^{s_k}<2^k,\qquad 3^{s_j}>2^j\quad(1\le j<k).
\tag{E1}
\]

Thus an admissible word ends at its *first* coefficient crossing. It is
not an arbitrary contracting word and is not an arbitrary actual word.
For $j\ge1$, equality $3^{s_j}=2^j$ is impossible by unique
factorization, so (E1) is equivalent to first crossing at $k$.

The report's finite-cylinder proposition `bgdyadic:cylinders` gives

\[
F_w(x)=\frac{3^{s_k}x+\beta_w}{2^k},\qquad
S(w)=\{a_w+2^k t:t\ge0\},\qquad 0\le a_w<2^k,
\]

\[
a_w\equiv-3^{-s_k}\beta_w\pmod{2^k}.
\tag{E2}
\]

The progression consists of nonnegative integer sources with the actual
prefix $w$. When the source is odd, as it is here, $a_w>0$.

**Proposition (least representative at a residual crossing).** Let
$r\ge1$, $L=2\cdot3^r+1$, and $N_r=2^L-1$. If
$k=\omega(N_r)<\infty$, and $w$ is the actual length-$k$ prefix
from $N_r$, then

\[
k>L+6,\qquad a_w=N_r,\qquad
S(w)=\{N_r+2^k t:t\ge0\}.
\tag{E3}
\]

Consequently, when also $k\ge k_0$, Theorem E supplies
$\sigma(N_r+2^k t)=k$ for every $t\ge1$, while leaving
$\sigma(N_r)=k$ unsettled.

**Proof.** The exact-checkpoint theorem `parity:checkpoint` in
[actual_parity.tex](../../research_report/sections/actual_parity.tex)
proves that no coefficient crossing has occurred through shortcut time
$L+6$. Its two actual initial words are
$1^L010001$ and $1^L010010$, with the branch determined by the parity
of $r$. Therefore a first crossing, if it exists, has $k>L+6$, and
its word satisfies (E1).

Since $0<N_r=2^L-1<2^k$, the unique representative of $N_r\bmod2^k$
in $[0,2^k)$ is $N_r$ itself. Actualness places $N_r$ in the
cylinder (E2), so $a_w=N_r$, proving (E3). Apply Theorem E only when
its additional condition $k\ge k_0$ holds. No assertion about existence
of $k$ or an explicit numerical value of $k_0$ was used. $\square$

The conclusion is not that $N_r$ really is an exception. It identifies
which integer the theorem *permits* to be exceptional. It also prevents
using the infinitely many larger members of the cylinder as a descent
certificate for $N_r$: these members exceed $N_r$, and their
trajectories have not thereby been shown to merge with its trajectory.

### The remaining inequality in exact integer form

For any admissible actual prefix, put
$\Delta_w=2^k-3^{s_k}>0$. Before time $k$, (E1) and the nonnegative
affine offsets preclude descent. At time $k$, direct subtraction gives

\[
T^k(N)-N=\frac{\beta_w-\Delta_w N}{2^k}.
\]

Therefore

\[
\sigma(N)=k
\quad\Longleftrightarrow\quad
\beta_w<\Delta_w N
\qquad(\omega(N)=k).
\tag{E4}
\]

At the prescribed source, the unresolved sign is
$\beta_w-\Delta_w(2^L-1)$. The inequality at the next representative
$N_r+2^k$, even if known, only bounds this quantity by
$\Delta_w2^k$. It does not establish the negative sign required in
(E4). Thus Theorem E's conclusion cannot be transferred down one
residue period without a further argument about the ordered offset.

## 3. Why sharper statistical estimates do not remove this exception

The following calculations use the residual family and the report's
parameterization; they are not an extension of the survey's theorems.

### Sparsity in the input variable

For $X\ge127$, direct inversion of $N_r=2^{2\cdot3^r+1}-1$ gives

\[
\#\{r\ge1:N_r\le X\}
=\left\lfloor
\log_3\left(\frac{\log_2(X+1)-1}{2}\right)
\right\rfloor.
\tag{D1}
\]

In particular this count is $O(\log\log X)$. Any bound allowing
$O(X^{1-\eta})$ exceptions, with $0<\eta<1$, is compatible with
placing every residual source among those exceptions. This is a
comparison of permitted set sizes, not a claim that any residual input
actually fails to descend.

### Exact parameter statistics still leave a moving endpoint

Write $r=2u+\epsilon$, where $\epsilon\in\{0,1\}$. The report's
theorem `parity:isometry` proves that each canonical checkpoint map
$\mathcal H_\epsilon:\mathbb Z_2\to\mathbb Z_2$ is a bijective
isometry. Composing it with the parity code gives a measure-preserving
bijection of parameter space. If $u$ is Haar distributed, the number
$A_{\epsilon,u}(q)$ of odd inputs in its first $q$ tail steps is
therefore exactly binomial with parameters $(q,1/2)$.

An elementary calculation makes the limitation quantitative. Put
$\delta=1/32$. For $t>0$, independence of a *uniform finite parity
sample* gives

\[
\mathbb E e^{t(A_{\epsilon,u}(q)-q/2)}
=\cosh(t/2)^q\le e^{qt^2/8}.
\]

The inequality follows by integrating $\tanh x\le x$. Markov's
inequality with $t=4\delta$ then gives

\[
\mu\{u:A_{\epsilon,u}(q)>17q/32\}
\le e^{-q/512}.
\tag{D2}
\]

The sum of these bounds over $q$ converges. Indeed, the measure of
parameters bad at some $q\ge Q$ is bounded by
$\sum_{q\ge Q}e^{-q/512}$, which tends to zero. Hence Haar-almost
every parameter satisfies this balance bound for all sufficiently
large $q$.

This stronger-looking conclusion still does not prove the report's
target at $q=4L_r$. There are two distinct gaps:

1. All ordinary integer parameters form a countable Haar-null set.
   They can all be outside a Haar-almost-everywhere conclusion.
2. Even if eventual balance were separately proved for every ordinary
   parameter, its unspecified onset $q_0(u)$ need not be at most
   $4L_{2u+\epsilon}$. The desired theorem controls the specified
   finite endpoint, not merely an eventual behavior.

At a fixed $q$, (D2) also leaves up to
$2^q e^{-q/512}>1$ bad residue classes according to this upper bound.
It cannot exclude the class containing one prescribed small parameter.
Nor may one treat the fixed integer $u$ as a fresh independent random
sample when substituting its parameter-dependent horizon.

These observations sharpen the logical explanation already present in
[background_density.tex](../../research_report/sections/background_density.tex),
`bgdensity:descent`, and in `parity:isometry`. They do not improve the
report's pointwise balance or carry exclusions.

### Full source conditioning is a singleton, not a mixing law

For an exact source and a specified finite horizon, the parity word is
determined. Conditioning the uniform word ensemble on every source bit
therefore gives a point mass. Its probability of a proposed bad event is
either zero or one. Haar preservation or mixing of the unconditioned
dynamical system cannot make that conditional probability small.

The report's source-filter analysis already preserves this distinction:
partial source information leaves an ensemble, but complete source
information selects at most one word. An estimate must use arithmetic
to exclude that selected *bad* word. Improving a general ensemble
discrepancy while its possible integer count remains at least one does
not meet that objective.

## 4. The valid connection between cycle estimates and first descent

This is an elementary product identity, derived here to identify the
extra hypothesis needed when importing a cycle argument.

For an actual positive trajectory $x_i=T^i(N)$, let $s$ be the odd
count in the first $k$ steps. Multiplying its step ratios gives

\[
\log\frac{x_k}{N}
=s\log3-k\log2
+\sum_{\substack{i<k\\x_i\ \mathrm{odd}}}
\log\left(1+\frac1{3x_i}\right).
\tag{C1}
\]

For a closed positive cycle with least member $m$, the left side is
zero, $N=m$, and $s\ge1$. Hence

\[
0<k\log2-s\log3
=\sum_{\substack{i<k\\x_i\ \mathrm{odd}}}
\log\left(1+\frac1{3x_i}\right)
<\frac{s}{3m}.
\tag{C2}
\]

This explains why close rational approximations to $\log_2 3$ are
relevant to cycle bounds. For an open segment the endpoint term in
(C1) remains and cannot simply be set to zero.

A useful replacement is available under the *actual no-descent guards*.
If $x_i\ge N$ for $0\le i\le k$ and $k\log2-s\log3>0$, then
(C1) gives

\[
0<k\log2-s\log3<\frac{s}{3N}.
\tag{C3}
\]

An explicit lower bound for this nonzero logarithmic form can contradict
(C3) in a suitable range of $s$ relative to $N$. This is the valid
transfer mechanism. It is already represented by the report's
coefficient-crossing criterion `approx:crossing` and, with a larger
margin requiring no logarithmic-form estimate, by
`parity:robust-multiplier` and `parity:balance`.

Neither (C3) nor a cycle-period bound proves that an actual coefficient
crossing occurs in the required range. In particular, contraction
relative to the checkpoint $H_r$ does not automatically repay the
growth from the original $N_r$. The source, the original target,
and the time convention must remain fixed during this transfer.

## 5. Placement within the current report

| Current report component | Connection established by this review | Still required |
| --- | --- | --- |
| `background_dyadic.tex`, `bgdyadic:cylinders` and `bgdyadic:conjugacy` | The finite and infinite parity coding have explicit antecedents in 1985, B and L. The later Bernstein--Lagarias citation remains appropriate for the displayed inverse and formulation used in the report. | A source-specific ordinary-size or descent statement. |
| `background_density.tex`, `bgdensity:descent` | The report correctly gives a self-contained, deliberately coarse proof of a classical conclusion. | Bounds for the selected residual inputs and their moving horizons. |
| `actual_parity.tex`, `parity:checkpoint` | It places every possible residual first crossing in the least-cylinder-representative case (E3). | Existence and adequate timing of a crossing, or the direct balance premise. |
| `actual_parity.tex`, `parity:isometry` | Exact finite binomial statistics are valid in parameter residue space. | A relation between the ordinary integer parameter and its selected long word. |
| `limits_next_steps.tex`, `limits:source-selection-next` | Source selection, rather than another unconditioned distribution theorem, is the appropriate unresolved interface. | A bad-word exclusion for the prescribed source with every guard retained. |

The report's established sufficient statement remains

\[
A_r(4L_r)\le\left\lfloor\frac{17L_r}{8}\right\rfloor
\quad\Longrightarrow\quad
\sigma(N_r)\le5L_r+6.
\]

The antecedent for all $r$ is not supplied by the reviewed paper.
Likewise, the present first approximation target remains the exact account

\[
2^{6+b+E_i}C_i
=2^{6+b}P_i+(3^{L+2}+c_r)D_i,
\qquad L=2\cdot3^r+1,
\]

with normalized source $z=(3^{L+2}+c_r)/2^{6+b}$, original target
$N_r=2^L-1$, actual-word conditions, and the prescribed carry cell.
Theorems E, K, and L do not furnish a new estimate for this equation's
cofactor, determinant, or separated phase changes. Eliminating $z$
between two copies merely reproduces the already recorded determinant
identity unless another source-specific restriction is proved.

At the current finite carry objective, keep the report's valuation-block
horizon $n=\lfloor17L/8\rfloor$ distinct from the shortcut first-crossing
time $k$ used above. The existing guard-equivalence range is $r\ge4$,
$n\le3L-2$. A proposed exclusion must preserve its source congruence,
deficient total, ordered offsets, and every original-target barrier.

## 6. Remaining transfer boundaries and the next useful step

In Conway's reachability statement, $g(n)/n$ is rational and periodic
modulo a finite modulus; the decision varies $n$ and asks whether a positive
iterate is a power of two. This generalized-map result does not classify the fixed shortcut map
$T$ as undecidable and does not prove independence of Collatz from an
axiom system. No such claim is a premise of this review. Similarly,
the parity code's existence does not make the code of a positive integer
rational, and rationality of a code would still require identifying the
positive cycle reached. The current report correctly keeps these issues
separate.

The productive next lemma would do one of the following for actual
residual words:

- Prove an adequate coefficient crossing exists, then control the ordered
  offset at its least source representative as in (E4), within the
  report's proved crossing range.
- Establish the concrete tail-balance premise directly.
- Exclude the remaining source-selected middle numerator or carry using
  the full residual source account and separated-block arithmetic.
- Construct a valid merger with a smaller positive source, preserving the
  report's certificate guards and coverage scope.

The first proposition in this review supplies a precise diagnostic for
future attempts: a theorem that controls every *other* representative of
the parity cylinder can still leave exactly the intended residual input
untouched. This is a proved limitation of that transfer, not evidence
against residual descent itself.

### Verification record

- Read `AGENTS.md`, `CONTINUATION.md`, and the report sections
  `introduction`, `background_dyadic`, `background_density`,
  `actual_parity`, `limits_next_steps`, and `source_selection_next`.
- Checked the actual branch before editing; confined this agent's repository
  edit to this file.
- Checked original printed theorem locations and the author-linked text;
  recorded the extraction limitation above.
- Derived (E3), (E4), (D1), (D2), and (C1)--(C3) symbolically. No finite
  experiment is used as evidence for their uniform statements.
- Did not alter frozen research sources, the report PDF, code, or existing
  proof-status claims, and did not commit or publish.
