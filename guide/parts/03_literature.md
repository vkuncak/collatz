# Literature: what each technique supplies

## How to use this survey

The literature is organized around proof obligations, rather than around a chronological list of papers. For each method, ask which domain it controls, whether its quantifier is pointwise or statistical, whether its parameters are fixed or growing, and what would transfer its conclusion to the present source. Those four questions prevent most of the misleading shortcuts encountered during this project.

Primary papers, author manuscripts and publisher records were checked for this guide on 9 December 2026. This was a targeted survey, not a claim to have independently verified every proof in the literature. The complete inherited bibliography is retained in the bibliography appendix and in [references.bib](references.bib); additional references are marked there. The report's bibliography includes recent author-posted and AI-assisted research notes. Their presence is a record of provenance, not an endorsement or a substitute for a recovered proof.

On 12 December we added [nine reading notes](../research_directions/related-work-notes-2026-12-12/README.md). The links below lead to proofs, version comparisons and reproducible calculations. In particular, the shrinking phase target, the counterexamples to universal bit balance and the estimates restricted to our landing class are deductions for this project. We distinguish them from the claims in the papers.

Lagarias's [1985 survey](https://doi.org/10.1080/00029890.1985.11971528), [annotated bibliographies](https://websites.umich.edu/lagarias/3x%2B1.html), and [overview](https://arxiv.org/abs/2111.02635) remain useful entry points. The overview uploaded in 2021 describes the state of the subject as of 2010; its upload date should not be read as a date of comprehensive revision. For this project the useful historical sequence is: parity cylinders and stopping times; inverse trees and sufficient sets; rational coding and Diophantine restrictions; density and affine probability; and machine-checkable termination certificates.

## Parity coding, stopping time and the least representative

Terras's [1976 paper](https://doi.org/10.4064/aa-30-3-241-252) and Everett's [1977 paper](https://doi.org/10.1016/0001-8708(77)90087-1) are the classical sources behind finite parity coding and density-one finite stopping time. A finite parity word specifies one residue class modulo a power of two. Counting words therefore counts integers uniformly over complete binary residue systems. Chapter 2 proves the coding identity directly; Chapter 6 explains the density deduction and the restricted range over which a prescribed initial ascent still leaves free binary digits.

These results make a large finite search intelligible. They also explain why a very small exceptional set can be persistent: the least positive representative of a cylinder can be small relative to the affine offset even when all sufficiently large representatives descend.

Lagarias's 1985 Theorem E makes that distinction particularly sharp at a first coefficient crossing. Under its length hypothesis, the possible failure is confined to the least positive representative of the associated cylinder. The [project's detailed audit](../research_directions/related-work-dyadic-holomorphic-2026-12-08/LAGARIAS_1985.md) verifies that the selected Mersenne source is exactly that representative whenever its first crossing exists. The theorem therefore identifies the exceptional location that the project must control. It does not remove it.

This is a recurring transfer issue. A theorem of the form “all sufficiently large integers in each cylinder” can be correct and powerful while leaving one prescribed integer in every changing cylinder unresolved. The threshold, modulus and source must be compared in the same statement.

## Sufficient sets and an induction domain with global relevance

Kenneth Monks's [2006 sufficient-set paper](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf) proves that every nonconstant arithmetic progression of positive integers is sufficient in a merger sense: every positive source has an orbit meeting an orbit from the progression. That is a global bridge, but not a decreasing induction rule inside the progression.

Monks, Monks, Monks and Monks, [Theorem 6.4](https://arxiv.org/pdf/1204.3904v2), prove the stronger specific fact used here: every divergent positive orbit and every nontrivial positive cycle visits

$$
S=\{x>0:x\equiv20\pmod{27}\}.
$$

Chapter 4 states the exact implication and supplies an elementary reconstruction of the relevant modular argument. The subsequent smaller-$S$ merger theorem is a project formulation of strong induction using that coverage result. Its open premise is a reduction for every member of $S$.

The practical distinction is visible already at $x=27k+20$. Its smaller predecessor $18k+13$ is outside $S$. A database of such predecessors does not discharge even one restricted induction obligation unless an additional closure argument brings the source back into the proved domain. The useful literature contribution is the coverage theorem; the new work must provide the well-founded reduction.

**Which visits can a row contain?** [Williams](https://arxiv.org/abs/2607.01718v1) writes an odd state as $x+1=\lambda 2^a3^b$ with $\gcd(\lambda,6)=1$. For fixed $\lambda$ and $k=a+b$, an odd step trades one factor of 2 for one of 3. Include the intermediate even states of the ordinary map. An even visit to $S=20+27\mathbb Z_{\ge0}$ requires $\lambda2^k\equiv2\bmod9$, an odd one requires $\lambda2^k\equiv5\bmod9$, and each type has only one possible position. Thus a row contains at most one visit.

The [row calculation](../research_directions/related-work-notes-2026-12-12/04-williams.md) gives an explicit first return on $i\equiv1\bmod4$ and $i\equiv14\bmod16$ for $x=27i+20$. These cover $5/16$ of all indices. Write $z=\lambda3^k-1$ at the end of the odd run and $s=(z/2)\bmod2$. Then $4F(i)+3=\lambda3^{k+s-3}$. More generally, among uniformly sampled starting indices the limiting fraction with $3^j\mid4F(i)+3$ is at least $(69855/69056)2^{-j}$ for fixed $j\ge1$. Successive visits along one orbit need a separate argument. The [companion note](../research_directions/related-work-notes-2026-12-12/04-crowns.md) checks the prime and waiting-time claims.

## Inverse trees, regular languages and complete certificates

Three sources give complementary tools.

**Stérin, [Binary expression of ancestors in the Collatz graph](https://arxiv.org/pdf/1907.00775v4).** For a fixed integer descendant and exactly $k$ odd steps, with arbitrary even steps, the binary expansions of its ancestors have a finite regular representation. This suggests symbolic operations on inverse words instead of a fixed depth-first enumeration. The number of odd inversions remains a parameter; a regular representation at each fixed budget is not a uniform bound on the budget. The guide uses this as an implementation lead, not as an implemented or terminating global solver.

**Exact counts and first passage.** [Monks et al., Theorem 4.1](https://arxiv.org/pdf/1204.3904v2#page=7) bound the odd inverse moves needed to reach a progression. Wirsching studies ancestor counts at fixed odd and even lengths ([Lagarias, entries 184 and 186](https://arxiv.org/pdf/math/0309224#page=69)). [Daudin and Pierre, Theorem 4](https://arxiv.org/pdf/1801.07678v3) use the discrete logarithm that determines the remaining exponent. [D20](../research_directions/shifted-runs-2026-12-12/COUNTS.md) combines a prescribed starting progression with an exact odd count and **every** sufficiently late first arrival time. The earlier progression theorem already suffices for existence once a whole progression is known. The new refinement controls both clocks. It does not give a lower bound competitive with inverse-tree counts as a function of the size cutoff.

**Applegate and Lagarias, [Lower bounds for the total stopping time of $3x+1$ iterates](https://arxiv.org/pdf/math/0103054).** Complete prefix codes and tree certificates give a rigorous way to account for all branches of a combinatorial construction. Their application establishes infinitely many long stopping trajectories. The transferable design principle is to record a complete cover with checkable leaves. Their theorem does not itself provide smaller-$S$ mergers. A proposed implementation must prove its own leaf semantics and its own coverage.

**Krasikov and Lagarias, [Bounds for the $3x+1$ problem using difference inequalities](https://arxiv.org/pdf/math/0205002).** For a fixed positive target not divisible by three, inverse-tree counting yields at least $X^{0.84}$ ancestors up to $X$, once $X$ is sufficiently large for that target. This is a strong counting theorem. The sufficient-set project instead needs a prescribed moving target to possess an appropriate ancestor below the original source, or a two-arm merger. Uniformity in the target, congruence membership and strict size cannot be supplied by the fixed-target count alone.

**What is counted in the inverse tree?** [Liu](https://arxiv.org/abs/2512.13760v2) claims a lower bound with exponent $0.3227$ for odd starts reaching 1. This is weaker even after allowing for parity. Stripping powers of two from the classical count costs at most $1+\lfloor\log_2 X\rfloor$ inputs per odd part. The [inverse calculation](../research_directions/related-work-notes-2026-12-12/08-liu.md) gives a constant-factor transfer and identifies a failure of uniqueness in Liu's Lemma 3.1. Both exponents 8 and 10 encode the same free digit and give the distinct starts 85 and 341.

Keeping both choices gives something useful at a **specified level**. Start backwards from $1$ through $5$, and then choose each allowed exponent by its positive rank $u$ among the exponents giving an odd predecessor prime to 3. Two choices per six imply $v\le3u+1$. The $\binom{2t}{t}$ rank lists of length $t$ with sum at most $2t$ give distinct starts of exact Syracuse level $t+1$ below or equal to $5(128/3)^t$. For a moving target in $S$, see the uniform consequence of the Krasikov and Lagarias inequalities following D17.

The [sequence-existence supplement](../research_directions/sequence-existence-literature-2026-12-08/README.md) connects these sources to a precise compiler: two fully specified words give exact congruence and interval conditions for a valid merger. Chapter 4 proves its completeness for a fixed pair of words. The remaining research question is how to choose and cover unbounded word families. A finite automaton can compress a search language; it does not automatically certify that every required source belongs to a successful part of that language.

## Dyadic conjugacy, rational cycles and word complexity

Bernstein and Lagarias's [1996 conjugacy paper](https://websites.umich.edu/lagarias/doc/bernstein.pdf) identifies the shortcut dynamics on $\mathbb Z_2$ with binary shifting through the parity map. The inverse series used in this project is classical. The project retains the distinction between rationality of a parity code and rationality of the corresponding state: a rational state need not be assigned an eventually periodic code without the separate periodicity conjecture. Bernstein's [1994 paper](https://cr.yp.to/papers/231.pdf) uses a different clock; the [repository review](../research_directions/related-work-dyadic-holomorphic-2026-12-08/BERNSTEIN_1994_1996.md) records the normalization.

Lagarias's [1990 rational-cycle paper](https://doi.org/10.4064/aa-56-1-33-53) gives the natural setting for completing a finite parity word periodically. The completion is a rational fixed point of the word's affine map. It still has to satisfy the exact source congruence to describe the source being studied. Its numerator-distribution statements carry modulus restrictions; they cannot be transferred unchanged to ternary source conditioning. See the [full project audit](../research_directions/related-work-dyadic-holomorphic-2026-12-08/LAGARIAS_1990.md).

Laarhoven and de Weger's [de Bruijn graph description](https://arxiv.org/pdf/1209.3495) explains the finite modular graphs: the binary coding gives a finite graph rich enough to realize every finite word. A surviving path in every modular quotient consequently need not identify a positive ordinary integer. Chapter 7 makes that completion-versus-realization distinction explicit.

For word restrictions, Morse-Hedlund complexity and Fine-Wilf periodicity are useful structural tools. Their use must specify whether the object is a binary parity word, a valuation word, a fixed morphic image or a finite list of repeating blocks. These are different languages. The [symbolic source review](../research_directions/sequence-existence-literature-2026-12-08/PARITY_AND_SYMBOLIC_METHODS.md) is the project's navigation point for the relevant comparisons.

Dubickas's [On integer sequences generated by linear maps](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/on-integer-sequences-generated-by-linear-maps/C40C0C07FEC20797475BB2899C436C9A) concerns complexity for rounding-generated expanding sequences. Such results require an exact reduction to the stated rounding system. They are not generic Collatz parity bounds. Conversely, the project's stronger rational-orbit factor-complexity statements carry explicit nonperiodicity and source hypotheses. Chapter 7 states those conditions rather than citing “high complexity” as a contradiction by itself.

**The extremal parity word.** At fixed length and number of ones, assign to each circular word the least rational cycle value over its rotations, in the range $3^r<2^N$ for $r$ ones in $N$ steps. [Halbeisen and Hungerbühler (1997), Lemmas 4 and 5](https://doi.org/10.4064/aa-78-3-227-239), give the maximum and the evenly spaced word attaining it up to rotation. This covers [Fernández and Ibáñez, Theorem 7.3](https://arxiv.org/abs/2607.24844v1). The [comparison](../research_directions/related-work-notes-2026-12-12/02-christoffel.md) supplies the ordering step and explains why the exact bound keeps its floors.

For an integer cycle, the gap to the [second maximum](../research_directions/related-work-notes-2026-12-12/02-second.md) alone tells little about the word. Using the logarithm estimate specified in the [separation proof](../research_directions/related-work-notes-2026-12-12/02-cycle-words.md), the Hamming distance $H$ from **every** rotation of the extremizer satisfies $\liminf H/\sqrt N\ge1/\sqrt{\log_2 3}$ along any sequence of positive integer cycles with least periods $N\to\infty$. Repeating one word would invalidate the least-period argument. The [subsequent separation proof](../research_directions/shifted-runs-2026-12-12/MECHANICAL.md) combines this comparison with the finite complexity window to make the quotient $H/\sqrt N$ tend to infinity. D21 explains the additional hypotheses and the separate finite calculation.

## Coefficient crossing and paradoxical segments

Rozier and Terracol's [Paradoxical behavior in Collatz sequences](https://arxiv.org/html/2502.00948v5), published in *Discrete Mathematics* 349 (2026), studies segments starting at $n>2$, of positive length $j$, with coefficient $3^q/2^j<1$ but endpoint at least the start. Their Theorem 3.2 proves that a source $n\ge2$ with infinite first-descent time produces infinitely many such segments starting at numbers $2^kn$.

**Theorem L1 (published conditional bridge; Rozier-Terracol).** If only finitely many such paradoxical segments starting above $2$ exist, counted by starting value and length, then Collatz holds.

**Proof.** A counterexample has a least value greater than $2$ on its forward orbit. Starting there gives infinite first-descent time. The cited theorem then supplies infinitely many paradoxical segments. This contradicts the premise. $\square$

Their finiteness assertion remains a conjecture. This paper is relevant to the project's offset problem, but it does not prove that every source has a first coefficient crossing. Chapter 5 retains the separate existence and size conditions in the project's safe crossing budget.

**Two endpoints in the landing class.** [Niu's preprint](https://arxiv.org/abs/2605.13886) was withdrawn for overlap on 20 May 2026. Use [Terras and Rozier and Terracol](../research_directions/related-work-notes-2026-12-12/05-paradoxes.md) for the underlying results. In our application start at $x\in S$ and accumulate shortcut time $P$ and odd count $K$ across returns. Through the first **32 actual returns**, the first return with $3^K<2^P$ coincides with the first return below $x$ if either occurs. The [proof and external numerical inputs](../research_directions/related-work-notes-2026-12-12/05-returns.md) allow unbounded time between visits. There is no guarantee of a crossing in 32 returns.

A [pointwise equivalent of Collatz](../research_directions/related-work-notes-2026-12-12/05-finiteness.md) allows a different finite bound at every $n\in S$. Only finitely many paradoxical segments with both endpoints in $S$ may pass through that particular $n$, counting different lengths separately. This places the finiteness requirement on the segments through one point at a time.

A recent additional lead is Elias De Jesús's [first-crossing manuscript](https://hexagonmath.org/2611.00459v4), with author-described independent checks and AI-assisted provenance. It proposes constraints from odd-run lengths, least realizers and repetition. It has not undergone journal peer review or formal verification, according to its provenance statement. The guide records it as a lead requiring a complete proof and dependency audit, and imports none of its numerical claims as established project results. A useful audit would compare its realizer inequality with Chapter 5's source-size budget before pursuing another parallel version of the same argument.

## Density, first passage and the cost of conditioning

Tao's [almost-all theorem](https://arxiv.org/html/1909.03562v7) states that for every function $f(n)\to\infty$, the minimum of a Collatz orbit is at most $f(n)$ for a set of starting values of logarithmic density one. The published article is *Forum of Mathematics, Pi* 10 (2022), e12; the corrected version 7 is dated 16 July 2026. Its first-passage and $3$-adic smoothing machinery is relevant to offset distributions. The theorem does not identify every exceptional integer or give a relative estimate inside a growing-modulus sample.

Inselmann's [2024 preprint](https://arxiv.org/html/2402.03276v3) gives quantitative natural-density control of orbit growth and a progression transfer in Lemma 2.13. The latter is particularly close to the project's shifted family $3^ha-1$. Chapter 6 carries out the exponent comparison. It shows that the inherited all-time ambient estimate has incompatible exponents for the proposed $h=\lfloor b/3\rfloor$, time-$2b$ test. This rules out one direct application of that estimate, not all relative-density arguments.

The important project lesson is more general than these two papers. A proof averaging over free parity words, over all residues, over a composition ensemble, or over starting integers is a proof for a specified probability space. Conditioning on a complete source can collapse an apparently rich ensemble to a single word. Chapter 6 gives the exact collapse identity and formulates a relative tail estimate on the intended sample. That estimate is a research objective, not a consequence of ambient density.

A fixed nonconstant arithmetic progression has positive density, so it cannot be entirely contained in a zero-density exceptional set. The dangerous samples here have growing modulus or form a prescribed sparse sequence. This distinction matters when interpreting “almost all” results.

**The dyadic interval.** [Ramzy](https://arxiv.org/abs/2310.13930v1) asks how many starts in $(M,2M]$, $M=2^n$, reach $[1,M]$. The almost-all conclusion follows already from Allouche and Korec. A bound on the minimum by $x^\theta$ for almost all $x$ and any one fixed $\theta<1$ suffices, since $(2M)^\theta<M$ eventually. Inselmann's estimate above even gives descent at shortcut time $n$ for almost all such starts.

The [word counts](../research_directions/related-work-notes-2026-12-12/09-ramzy.md) separate three ways of certifying an odd start. [Ramzy’s 2026 follow-up, Theorem 9.3](https://doi.org/10.5281/zenodo.20811787), addresses the 2023 coefficient conjecture. The test $3^{o_j}<2^{j-1}$ for the odd count in a prefix $j\le n$ guarantees $T^j(x)<M$ by [Ellison’s Theorem 3](https://www.numdam.org/item/STNB_1970-1971____A10_0.pdf#page=6) and a small finite check. Some starts reach the interval without ever passing this test by time $n$. Others have a one-step predecessor in the interval. These last two conditions can overlap. At $n=10$ the path $795\to1193\to1790\to895$ exhibits both. Among the starts failing the coefficient test, all four combinations have order $2^{nH_2(\log_3 2)}/n^{3/2}$, even within $20\bmod27$, where $H_2$ is binary entropy.

**Balance over starts and along an orbit.** For the odd-to-odd map let $a=v_2(3x+1)$. The classical independent geometric law for finite lists of $a$ under odd $2$-adic Haar measure already gives equal weights to the two cases $9,25\bmod32$ in [Chang's question (16)](https://arxiv.org/abs/2603.25753v1). See [Kontorovich and Miller, §5.1](https://arxiv.org/abs/math/0412003) for the corresponding density law on units and Tao's Remark 1.10 for the Haar law.

The universal balance proposed there fails for any tolerance below $1/2$. On complete trajectories ending at 1, **any finite string** of the two labels can occur, with every sampled input in $S$. The [construction](../research_directions/related-work-notes-2026-12-12/06-chang.md) concatenates valuation lists $(2,1)$ for 25 and $(2,1,1,1,3)$ for 9. Choosing the last odd input as $(4^k-1)/3$ with $k$ in a suitable congruence class realizes the whole prefix. It matters that the sample may be arbitrarily long. This says nothing about asymptotic frequencies on a hypothetical infinite escaping orbit.

A valid pointwise criterion uses the mean of $\min(a,3)=1+[x\equiv1\bmod4]+[x\equiv5\bmod8]$, continuing the odd orbit at 1. Collatz is equivalent to requiring its limsup to exceed $\log_2(16/5)$ for every odd start. On a successful orbit the mean tends to 2. On an orbit avoiding 1 every odd image is at least 5 since it is prime to 3. Multiplying the successive ratios $(3+1/x)2^{-a}$ bounds the limsup even for the untruncated mean by $\log_2(16/5)$. An equivalent one-bit question appears in the same note. Sample a shortcut parity if one of the previous two inputs was odd. Must the limiting upper fraction of even samples be at least $1/2$ for every odd start? The proof of equivalence leaves this inequality open.

## Diophantine approximation and finite complexity

The affine identities produce powers of two and three, rational approximants and small differences. Several classical tools can therefore apply, but only after their hypotheses have been matched.

Linear forms in logarithms, including the effective estimates of [Rhin](https://doi.org/10.1007/978-1-4757-4267-1_11) and the $p$-adic work of [Yu](https://www.numdam.org/article/CM_1994__91_3_241_0.pdf), separate nonzero combinations of logarithms of fixed algebraic numbers. One must first expose a nonzero form whose real or local smallness follows from the actual source. A large valuation of an arbitrary changing cofactor is not automatically such an estimate. The project's chronological, periodic-block and cofactor analyses track these distinctions explicitly.

Evertse, Schlickewei and Schmidt's [finite-rank unit-equation theorem](https://annals.math.princeton.edu/2002/155-3/p04) bounds the number of nondegenerate solutions to a linear equation in a multiplicative group of finite rank, in terms of rank and dimension. Nondegeneracy excludes vanishing proper subsums. New prime divisors or an increasing number of terms can change the applicable group or dimension. Chapter 5 records both the usable finite-complexity reduction and the reason a raw long product is insufficient.

Bilu's [Subspace Theorem exposition](https://arxiv.org/pdf/0907.2098) explains how simultaneous small linear forms can force points into finitely many proper subspaces. The project develops a fixed-coordinate interface to that method. “Fixed” is substantive: coordinates, places, dimension and coefficient growth cannot be enlarged after seeing each candidate without paying for the change. A good approximation statement at a moving collection of coordinates is not yet the theorem's input.

The project's Paper 173 material comes from an external research note whose detailed argument was reconstructed in the repository. It is treated here by its recovered finite-complexity and fixed-coordinate statements, with their hypotheses and exact source links. Its presence supplies no unconditional complexity bound for the current actual source. Likewise, the Thue-Morse, Padé and automatic-word investigations provide exclusions for their stated families; they do not establish that an arbitrary counterexample must belong to one of them.

## Automated termination and exact symbolic computation

Yolcu, Aaronson and Heule's [An Automated Approach to the Collatz Conjecture](https://arxiv.org/pdf/2105.14697), published in 2023, gives a mixed-base rewriting system whose termination is equivalent to Collatz and investigates automated proofs for related systems. The equivalence is an exact translation of the difficulty, not a proof that a generic termination prover will succeed. Their work also documents barriers for particular matrix-interpretation classes.

The earlier rewrite analysis tested substring counts up to length five. [R10](../research_directions/shifted-runs-2026-12-12/WINDOW_RANK.md) now excludes every fixed length, even with the valuation tests of R6. The relevant notion from combinatorics on words is $k$-abelian equivalence. Here the additional difficulty is to connect equal profiles by actual Collatz steps.

Chapter 7 places the project's ordinal and rational-generator architecture next to this approach. It distinguishes a total certificate checker, a total approximating search, sound successful outputs, and universal successful coverage. These are separate assertions. The project's formal developments prove useful arithmetic and well-founded recursion facts, but the coverage premise is still open.

For future computation, exact integer or rational arithmetic should remain the certificate layer. SAT, SMT, integer programming, regular-expression algebra or automata can suggest or compress candidates. Their output becomes mathematical evidence only after the source guards, positivity, domain membership, strict target inequality and complementary cases have been checked. A solver's “unsatisfiable” answer also needs its actual bounded encoding and assumptions preserved. This is a research design recommendation based on the project's proof contracts, not a claim that a new solver pipeline has already been implemented.

## Finite computation and cycle restrictions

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

## Real and complex extensions

Chamberland's [cosine interpolation](https://chamberland.math.grinnell.edu/papers/3x_1996.pdf) and the [Letherman-Schleicher-Wood holomorphic construction](https://doi.org/10.1080/10586458.1999.10504402) embed the integer dynamics in entire functions. Schleicher's [survey, Question 8.12 and Remark 8.13](https://www.math.stonybrook.edu/~bishop/classes/math627.S13/DynamicsEntireOverview.pdf), identifies the relevant wandering-domain implication for a specified extension. These statements depend on the selected extension: agreeing at every integer does not determine its derivatives or its other complex orbits.

The project's [holomorphic audit](../research_directions/related-work-dyadic-holomorphic-2026-12-08/HOLOMORPHIC_EXTENSIONS.md) and [explorer](../complex-explorer/README.md) preserve exact formulas, an instructive family of arbitrarily large nonreal points that return to zero, and numerical limitations. Chapter 8 records the conditional proof route. A picture of basins or a large modulus excursion does not certify an integer orbit's permanent escape or convergence.

**A single Fourier observation.** [Soileau](https://arxiv.org/abs/2310.06090v2) moves the coefficient of $z^m$ to $z^{C(m)}$ for the ordinary map $C$, starting at $(1-cz)^{-1}$. Keeping the constant term, the limiting Cesàro value at $z=-1$ is $1+c/(3(1-c))$ under Collatz. For any one fixed $0<c<1$, this value already implies Collatz. An orbit avoiding 1 needs an asymptotic lower fraction of odd inputs at least $1/\log_2(20/3)>1/3$, since its odd steps grow by at most $10/3$. Its sign average therefore falls strictly below the cycle average. Positive weights prevent cancellation. The [proof](../research_directions/related-work-notes-2026-12-12/01-soileau.md) also characterizes the $O(1/N)$ rate by weighted hitting times.

**A circle rotation with positive error.** For the ordinary map, [Asli's preprint](https://arxiv.org/abs/2601.04289v1) uses $\{\log_6(x+1/5)\}$. The increment modulo one is $\log_6 3+\log_6(1+1/(5x+1))$. Each circuit of $1,4,2$ adds $\log_6(4/3)>0$ to the real error sum. This refutes the bound in Theorem 4.3, recast as Conjecture 3.1 in the [journal article](https://doi.org/10.56947/amcs.v34.812). On segments with no repetitions the sum **is** uniformly bounded by orbit sparsity. Along any escaping orbit it converges, hence the phases are equidistributed. This offers no control over the frequencies of the actual parity bits.

The [shortcut version](../research_directions/related-work-notes-2026-12-12/07-rotation.md) gives a computable sufficient set. With $L(x)$ the binary length and $\|\cdot\|$ distance to an integer, take
$$
 A=\left\{x\ge1:\left\|\log_3\frac{4x+1}{5}\right\|\le\frac{12}{L(x)}\right\}.
$$
Every shortcut orbit enters $A$ within $2\lfloor x^{1/4}\rfloor$ steps. The proof uses a rational approximation to the rotation and restarts after a drop below $\sqrt x$. The set has $O(X/\log X)$ members up to $X$. The phase does not certify descent from those members. For earlier logarithmic methods see [Lagarias and Soundararajan](https://arxiv.org/abs/math/0509175) and [Castañeda, §3.1](https://arxiv.org/abs/1910.08497v2).

## Which meaning of sufficiency is needed?

Suppose every trajectory merges with the trajectory of some member of $B$. Convergence on $B$ then suffices. A stronger statement says a divergent trajectory or a nontrivial cycle actually **visits** $B$. It implies another visit on every tail. Monks et al. [distinguish both properties](https://arxiv.org/pdf/1204.3904v2#page=16) and reserve strong sufficiency for the additional backward condition on irrational parity paths.

Theorem 2.1 of Monks et al. already gives density-zero sufficient sets. For instance, starting at $2^{18n}(20+27n)$ and halving $18n$ times reaches the original progression. Even though the selected starting points lie in that progression, the other trajectory may meet only their later iterates. The distinction matters when computing a return.

**Which density?** [Theorems 4.9–4.10 of Yolcu, Aaronson and Heule](https://arxiv.org/pdf/2105.14697v3#page=34) force visits to each class modulo 4 and each of $2,3,4,6\bmod8$ on every nonconverging ordinary trajectory. Each class modulo 8 has density $1/8$. S33 instead gives a single computable target of density zero that every such trajectory must visit infinitely often. The ordinary map retains every shortcut visit. [Tao’s Theorem 1.3](https://arxiv.org/pdf/1909.03562v7#page=3) counts **starts** whose minimum falls below a growing threshold. Many starts can share one landing, and a hypothetical exceptional orbit still has to visit the target.

An explicit reverse path shows why the backward requirement fails for the whole class $20\bmod27$. Start at 19 and double to reach residue 2 following

$$
19\to11\to22\to17\to7\to14\to1\to2\pmod{27}.
$$

At that value $y$, residues 2 or 29 modulo 81 allow the odd predecessor $(2y-1)/3$ in class 1 or 19 modulo 27. At residue 56 double twice first, then take the odd predecessor, reaching 14 modulo 27. Repeat from the appropriate suffix. No value is $20\bmod27$. The starts of the blocks grow strictly. Eventual periodicity with $q>0$ odd inversions in a period of length $p$ would multiply differences by $2^p/3^q$ at each repetition. Integrality forces the original difference to vanish, impossible here.

Terras's stopping-time theorem gives density zero for values that never drop below their starting point. Every tail avoiding 1 has such a minimum. The [comparison with other formal projects](../research_directions/sparse-formalization-2026-12-12/LITERATURE.md) records a sharper count on future minima and a conditional frequency result for a different target. The specific contribution of S32–S33 is a computable nested test on actual landings. D14–D16 explain subsequent modifications and sharper counts. No priority claim follows from this comparison.

## A practical reading order

For the primary research direction, read Monks et al. first, then the exact compiler in Chapter 4, then Stérin and complete tree certificates. Compare the early-clock obstruction of Theorem S26 with the later comparison in Theorems S27–S29. Theorem S30 gives a constructive proof of cycle sufficiency.

For the secondary analytic direction, begin with the finite parity argument and the exact sample in Chapter 6. Read Inselmann's transfer lemma and Tao's first-passage framework with that sample's modulus and size written alongside every estimate. Theorems D12–D13 supply the relative estimate via the Subspace Theorem. The earlier ambient obstruction remains relevant to other transfers.

For the older endpoint program, read the first-crossing identity, source-cylinder theorem and all remaining hypotheses in Chapter 5 before optimizing a lattice or invoking a Diophantine theorem. The next useful input has to connect actual-source behavior to the missing small-height witness or otherwise prove original-target descent.

Across all three directions, the literature supports strong local tools. The unresolved step is to organize those tools into a reduction that cannot indefinitely avoid success while retaining the actual integer and its original obligation.

## Two clocks for meetings with a smaller source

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

## Which part of a winning path was already known?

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

## Ordinal size and running time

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
