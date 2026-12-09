# Global strategy and the long-ascent project: assessment

Date: 9 December 2026. Scope: comparison of the compiled report with the later sequence-existence supplement, independent assessment of the induction domain, and elementary criteria for the next proof and density milestones. No universal merger cover or new relative-density theorem is claimed here.

## Recommendation

The main proof search should retain the smaller-source merger objective on a proved sufficient set, but organize it as a **complete, source-preserving reduction of the unresolved classes**. The immediate mathematical objective is a transition across an expanding-run exit which handles every retained residue alternative and preserves the original size obligation. Exact two-arm arithmetic, finite ancestor-language searches, and complete residue covers are tools for finding and verifying that transition.

The most useful independent analytic project remains relative descent for a prescribed long ascent. Its current formulation, however, is not a routine application of an almost-all theorem. The report already proves that one natural ambient-density approach cannot have the exponents it needs. A concrete next target is a parity-count tail estimate on the actual progression, or an averaged exponential-moment bound on its affine pushforwards. Section 5 gives a sufficient estimate with numerical constants and a complete elementary implication to descent by time `2b`.

There is substantial infrastructure and several useful exclusions. There is not yet evidence that a short final contradiction is available. In particular, more bounded successes and longer lists of expanding finite trajectories do not address the remaining universal quantifier.

## 1. What the report already establishes, and what is later

The compiled report already contains:

- The sufficient-set bridge for `S={27k+20:k>=0}`, including an independent reconstruction using a residue potential.
- Exact smaller-S merger conditions, canonical dyadic normalization, genuine two-arm examples, and families with unbounded word lengths.
- Repeated expanding returns and actual descending refinements of their exits. The refinements cover selected subprogressions, not every exit class.
- Exact countdowns for a fixed expanding block, a positive theorem for switching between blocks with a common affine fixed point, and counterexamples to several finite-feature ranking templates.
- Rational-height and factor-complexity criteria, including a conditional finite-prefix criterion for Mersenne descent.
- The long-ascent free-digit threshold, precise ambient transfer thresholds, and the obstruction to combining those thresholds with a uniform-in-time good growth set.

The later sequence-existence supplement adds a complete compiler for each **fixed pair of words**, source-preserving repeated-block coordinates, and a researched proposal to combine regular ancestor languages with complete covers. It does not implement a new ancestor automaton or prove the existence of a word pair for every remaining source. The two-arm idea itself is older: the report already has

\[
x=128+1296t,\quad y=20+216t,\quad T^4(x)=T^3(y),\qquad t\ge0,
\]

with words `0000` and `001`. The new compiler systematically finds all solutions for a specified word pair rather than introducing that mechanism for the first time.

Sources: [global bridge](../sufficient-set-mergers-2026-12-08/global/SUFFICIENT_SET_GLOBAL_BRIDGE.md), [dyadic normalization](../sufficient-set-mergers-2026-12-08/arithmetic/DYADIC_LIFTS_AND_RUN_FAMILY.md), [report rewriting section](../../research_report/sections/rewriting_barriers.tex), [report rational tails](../../research_report/sections/rational_tails.tex), [report residual exits](../../research_report/sections/residual_exits.tex), [latest supplement](../sequence-existence-literature-2026-12-08/README.md).

## 2. The induction domain: flexible, but the ordering cannot be dropped

Monks, Monks, Monks and Monks, Theorem 6.4, proves that every divergent positive orbit and every nontrivial positive cycle meets `20 mod27`. Therefore proving convergence of every member of S settles the conjecture. It does not prove that every convergent orbit visits S, or that a smaller integer outside S is already available to an induction performed only inside S.

A valid sufficient target is: every x in S other than the checked base 20 has a merger with some y in S satisfying `0<y<x`. Strong induction on the members of S then proves convergence. The full universal target is equivalent to Collatz, since if Collatz holds every x>20 in S merges with 20 at 1. Its value is the precise certificate contract and the way existing arithmetic can exploit it; restating the universal target alone is not a reduction in difficulty.

The automatic predecessor

\[
x=27k+20,\qquad u=18k+13<x,\qquad T(u)=x
\]

does not close that induction. Its residue is outside S, and the repository proves that its canonical dyadic representative in S is larger than x. This is a useful negative control for every proposed search.

### A sound generalization

Let R be any set for which convergence of all members implies Collatz, let K be an independently proved convergent set, and assign a rank rho into a well-order to members of R. Suppose each x in R either belongs to K, merges with an element of K, or merges with y in R satisfying `rho(y)<rho(x)`. Well-founded induction gives convergence of R, then sufficiency gives Collatz. The proof needs actual mergers and a genuinely established rank; defining rho using an as-yet-unproved total stopping time is circular.

This permits several legitimate improvements to the current target:

1. An outside-S target is acceptable if it is independently known to converge.
2. An outside-S target is acceptable if it has a proved merger with an S-member z<x. The size comparison must survive this extra transfer.
3. A finite union R of progressions can replace S, with reductions closed inside R and every newly introduced class accounted for.
4. A well-founded rank may replace ordinary numeric size. This can permit larger numerical targets, but the rank must decrease at every designated progress transition, including transitions which reset a local counter.

There is a useful nuance about narrowing R. Kenneth M. Monks (2006), Theorem 1.1, proves merge sufficiency of every nonconstant positive arithmetic progression. A self-contained convergence proof for even one complete nonempty CRT progression would therefore prove Collatz. Covering that progression by smaller targets **elsewhere in S** is different: it leaves the convergence of those target obligations to establish. A narrower progression gives fewer sources but more restrictive target membership; ordinary progression sufficiency supplies no favorable target-size bound.

The recent recursive-sufficiency terminology makes the same distinction explicit. Ansari, Definition 1.3 and Theorem 2.1, requires smaller mergers for integers outside a proposed sieve to justify finite-interval induction. Mere merge sufficiency is not that ordering property.

Primary sources: [Monks et al., Theorem 6.4 and Proposition 6.5](https://arxiv.org/pdf/1204.3904); [Monks 2006, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf); [Ansari, Definition 1.3, Theorem 2.1 and Remark 2.1](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf). The numerical induction lemma above is elementary; the external results supply sufficiency, not the missing decreasing certificates.

## 3. Exploit a least-S-counterexample assumption explicitly

This section derives useful constraints from the report's normalization theorem. They are valid conditional constraints, not an existence or impossibility theorem for the remaining trajectories.

For positive u coprime to 3, write u=`2^v o`, o odd, and let j(o) be the unique integer in `{0,...,17}` such that `2^{j(o)}o=20 mod27`. Put

\[
\pi(u)=2^{j(o)}o.
\]

The report proves that pi(u) is the least S-member on u's entire dyadic ray, that it merges with u, and that `pi(u)<=2^17 o`. This is stronger than merely multiplying the unnormalized u by its least nonnegative power of two.

### Derived lemma: canonical survivor guard

Suppose x is the least nonconvergent member of S. Then

\[
\pi(x)=x,\qquad v_2(x)<18.
\]

For every forward iterate z of x,

\[
\boxed{\pi(z)\ge x,\qquad \operatorname{oddpart}(z)\ge x/2^{17}.}
\tag{1}
\]

The same inequality holds for any positive merger source u coprime to 3.

**Proof.** All forward iterates of x are coprime to 3: even division preserves this property, and an odd shortcut step has residue 2 modulo 3. If pi(z)<x, pi(z) is a smaller S-member and therefore converges by minimality; because pi(z) merges with x, x would converge. This proves the first inequality. The bound `pi(z)<=2^17 oddpart(z)` gives the second. For x itself the report's identity

\[
\pi(x)=x/2^{18\lfloor v_2(x)/18\rfloor}
\]

shows that minimality forces `v_2(x)<18` and pi(x)=x. The merger-source version is identical. QED.

This is a worthwhile improvement to a raw all-source residue search: retain the original x and discard any state whose whole domain violates (1). It also records the absence of every already certified smaller merger. The repeated-run source classes by themselves allow arbitrary finite continuations; a hypothetical least counterexample must additionally avoid all such certified reductions.

### Derived lemma: drift sufficient for a contradiction, with additive terms retained

Write `n_j=T^j(x)` and let O_t count the odd inputs among `n_0,...,n_{t-1}`. The exact product identity is

\[
\log_2(n_t/x)=\kappa O_t-t+
 \sum_{0\le j<t\, :\,n_j\text{ odd}}
 \log_2\left(1+\frac1{3n_j}\right),\qquad \kappa=\log_2 3.
\]

Under the least-counterexample assumption, (1) implies `n_j>=x/2^17`. Since `ln(1+u)<=u`,

\[
\log_2(n_t/x)\le\kappa O_t-t+
 \frac{2^{17}t}{3x\ln2}.
\tag{2}
\]

Consequently

\[
\boxed{t-\kappa O_t>17+\frac{2^{17}t}{3x\ln2}}
\tag{3}
\]

would force `n_t<x/2^17`, hence pi(n_t)<x, a contradiction. A sharper, residue-dependent version replaces 17 on the right with

\[
j(\operatorname{oddpart}(n_t))-v_2(n_t),
\]

because `log_2(pi(n_t)/x)=log_2(n_t/x)+j(oddpart(n_t))-v_2(n_t)`.

Thus an eventual strict negative-drift certificate for all surviving paths would have a concrete use. What remains unproved is that every surviving path must acquire the deficit in (3). Multiplication by the residue weights `2^{j(o)}` contributes only a bounded 17-bit correction on odd states; it cannot itself change the asymptotic odd/even drift. The normalization is a useful barrier and stopping predicate, not a monotone potential.

## 4. Graphs, ranks, and symbolic sequences: use the actual limitations

The existing residue-potential reconstruction already establishes S's coverage. A new graph should carry additional surviving-source information rather than reprove the same modulo-27 fact. In particular, the raw graph avoiding residue 20 has an odd loop at 26. Its exclusion uses positive-integer realizability: an infinite odd run would require divisibility of n+1 by every power of two. A graph cycle alone is not an ordinary positive orbit.

A rational edge potential bounding odd density below `log(2)/log(3)` yields exponential coefficient decay. The additive term still needs control; the latest literature note does this by applying the potential to every suffix, obtaining an eventual bound. Nontrivial cycles then require an additional argument or a finite check in that bounded range. For the smaller-S objective, preserve (1), the original x, or another genuine well-founded order. Ordinary S-hitting can happen repeatedly above x.

The report already rules out a broad tempting shortcut. No rank depending only on a fixed finite list of polynomial 2-adic valuations, a fixed dyadic residue, and bit length can strictly decrease on every nonterminal Collatz step, even with arbitrary ordinal values. The positive common-fixed-point switching theorem proves only exhaustion of that expanding-block dictionary. At a switch to a different center, resets can be unbounded, and identical complete valuation vectors can occur before and after an expanding segment. Increasing the ordinal codomain does not repair these feature collisions.

The productive ranking target is therefore the **guarded merger resolver**, which retains the original source, actual accumulated words, target expression, and exact congruence and inequality conditions. A valid resolver needs complete initial coverage, no unresolved dead ends, sound terminal certificates, well-founded progress, and termination of the weak-only transition subsystem. A rank for an incomplete search algorithm does not imply coverage.

A finite complete prefix cover is one possible certificate, but it is stronger than necessary: it also covers compatible infinite-adic branches. Another legitimate endpoint is to prove that every infinite unresolved branch fails to represent an ordinary positive integer. Fixed expanding repetition is a successful example, by its exact valuation countdown. The report's rational-tail and complexity results might serve this role **if a new lemma forces actual unresolved tails into their restricted class**. At present there is no such forcing lemma. A finite graph with branching need not force eventually periodic words, and a long structured prefix does not force a structured infinite tail.

For a concrete first search, the regular ancestor-language method is useful at a small fixed odd-step budget, retaining arbitrary even runs. Stérin's Theorem 1 is exact for a fixed endpoint and fixed odd count. The published expression has `2^k 3^{k(k-1)/2}` branches; it should not be expanded indiscriminately when the necessary k grows with h. The stress-family odd-budget lower bound makes this a real issue, not just an implementation preference. A successful small pilot should return exact words and whole-class extensions through the fixed-word compiler, plus every complementary class.

Relevant sources: [rewriting barriers](../../research_report/sections/rewriting_barriers.tex), [rational-tail criteria](../../research_report/sections/rational_tails.tex), [drift and complete covers](../sequence-existence-literature-2026-12-08/DRIFT_AND_CERTIFICATE_METHODS.md), [inverse-language assessment](../sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md), [Stérin, Theorem 1](https://arxiv.org/pdf/1907.00775v4).

## 5. Long ascent: the precise open estimate and a sufficient next lemma

Let

\[
\mathcal A_{b,h}=\{n\in[2^b,2^{b+1}):n\equiv-1\pmod{2^h}\}.
\]

There are exactly `N=2^{b-h}` members. Write

\[
n_a=2^h a-1,\quad N<a\le2N,\qquad
m_a=T^h(n_a)=3^h a-1.
\]

The first h steps are odd. Up to time b, the remaining free digits give the exact distribution `h+Bin(t-h,1/2)` for the odd count at every `h<=t<=b`. The report proves the threshold

\[
\alpha_0=2/\log_2 3-1\simeq0.2618595.
\]

Below it, all but an exponentially small relative fraction descend by b; above it, only an exponentially small fraction descend by b. This does not give independence after b.

The proposed theorem is

\[
h=\lfloor b/3\rfloor,\qquad
\frac{\#\{n\in\mathcal A_{b,h}:\min_{1\le t\le2b}T^t(n)\ge n\}}
 {2^{b-h}}\longrightarrow0.
\tag{4}
\]

It is still open here. Even a proof of (4) can leave every pure Mersenne example in the exceptional set and would not prove Collatz pointwise.

### Why the direct ambient route is unavailable

For this sample, the growth estimate at `q=2b-h` after the forced ascent would suffice if its error exponent satisfies

\[
0<\epsilon<\epsilon_0=
\frac{12-7\kappa}{2(2+\kappa)}\simeq0.1262583.
\]

A direct count of an ambient exceptional set of size `O(X^{1-D})` in this one progression requires

\[
D>\frac{\kappa}{2+\kappa}\simeq0.4421141.
\]

The report's application of Inselmann's simultaneous progression transfer requires the stronger `D>2 kappa/(2+kappa)`, approximately 0.8842282. The underlying Lemma 2.13 permits `eta<D/(2-D)` and returns exponent `D(1+eta)-2eta`; merely knowing that some positive D exists is insufficient.

More decisively, the report proves that any good set satisfying the uniform growth upper bound at every time through `floor(log_2 m)` must have

\[
D\le\frac{2\epsilon}{\kappa}.
\]

For the needed epsilon range this is below 0.1593203, incompatible even with the single-translate count. The obstruction comes from a positive family of prescribed initial odd runs which violates the uniform growth envelope. Thus extracting stronger unspecified constants from that same all-time ambient statement cannot complete this argument. The obstruction does not refute (4), or a deadline-only/sample-specific estimate.

Primary transfer source: [Inselmann v3, Definition 2.6 and Lemma 2.13](https://arxiv.org/html/2402.03276v3#S2). The exponent comparisons and no-go statement are proved in [LONG_ASCENT_TRANSFER.md](../sufficient-set-mergers-2026-12-08/ascent/LONG_ASCENT_TRANSFER.md), Propositions 2–3. No full independent audit of Inselmann's main theorem is claimed in this assessment.

### Derived sufficient parity-tail criterion

Put `q=2b-h`, and let R_a count the odd inputs among the first q shortcut steps starting at m_a. Define

\[
\eta_* = \frac2\kappa-\frac76
       \simeq 0.0951928404762483,
\qquad
E_b=\frac{2b}{3\kappa\,2^b\ln2}.
\]

**Lemma.** Failure to descend below n_a by time 2b implies

\[
\boxed{R_a-q/2\ge\eta_* b-E_b.}
\tag{5}
\]

Consequently, for any fixed `0<delta<eta_*`, the sample-specific estimate

\[
\#\{a:N<a\le2N,\ R_a-q/2\ge\delta b\}=o(N)
\tag{6}
\]

would prove (4).

**Proof.** On failure to descend, every iterate `n_j=T^j(n_a)` through time 2b is at least n_a. The same exact product identity as above gives

\[
0\le\log_2(T^{2b}(n_a)/n_a)
 \le \kappa(h+R_a)-2b+\frac{2b}{3n_a\ln2}.
\]

Use `n_a>=2^b` and rearrange:

\[
R_a-q/2\ge
\left(\frac2\kappa-1\right)b-\frac h2-E_b
=\eta_*b+\frac{b/3-h}{2}-E_b
\ge\eta_*b-E_b.
\]

Since `E_b=o(1)`, every failure belongs to the exceptional set in (6) for all sufficiently large b. This proves the implication. QED.

This formulation avoids losing the affine additive correction at a time much larger than b: the no-descent assumption itself bounds each correction. It is a proved implication, not a proof of the tail estimate (6).

### An explicit stronger exponential-moment milestone

For any fixed positive lambda, suppose an actual sample estimate gives

\[
\frac1N\sum_{a=N+1}^{2N}
 \exp\{\lambda(R_a-q/2)\}\le C\exp(cb)
\quad\text{with }c<\lambda\eta_*.
\tag{7}
\]

By (5) and Markov's inequality, the failure fraction is at most

\[
C\exp\{-(\lambda\eta_*-c)b+\lambda E_b\}.
\tag{8}
\]

For example, the **unproved** estimate (7) with `lambda=0.2` and `c=0.01` would yield exponential decay with rate approximately 0.0090385681 in b. Independent fair parity bits would give exponent `(5/3)log(cosh(0.1))`, approximately 0.00831948, so these constants leave a small amount of room above that heuristic benchmark. Independence outside the known free-digit window is not assumed in the lemma or asserted here.

Equation (6), or a weaker bound tailored only to survivors, is the next useful theorem. Equation (7) is a concrete stronger target for a transfer or discrepancy argument; it is not evidence that this estimate is easy or already available.

### What an earlier cut can and cannot accomplish

Choose `t0=b-ell>=h`. For each actual prefix word w of length t0 compatible with the forced ascent, its inputs form a dyadic cylinder

\[
n=a_w+2^{t_0}r,
\]

with exactly `2^ell` consecutive parameters before conditioning. Its image is

\[
T^{t_0}(n)=c_w+3^{o_w}r,
\tag{9}
\]

where o_w is its odd count and c_w is an exact integer. Requiring no earlier descent imposes linear inequalities in r at every prefix time; their intersection is an exact interval, possibly empty. Thus the survivors can be pushed forward as weighted, truncated arithmetic progressions without losing the original n or the conditioning.

This is a valid framework for a new estimate: bound the average parity-count tail or exponential moment over the resulting collection of intervals, retaining the prefix weights and exact `(c_w,3^{o_w})` data. Already descended cylinders need no future bound. It could be useful to choose the cut adaptively and exploit correlations among the affine translates rather than compare the entire collection with an ambient exceptional set.

But an odd-stride interval of `2^ell` parameters supplies only ell more uniformly enumerable parity bits. Those free bits again end at time b. Cutting earlier, by itself, does not create extra randomness or prove (6). A successful lemma must exploit the distribution of the affine constants and strides across cylinders, or prove a genuinely stronger relative progression estimate after that window.

## 6. Ordered next steps and stop/go criteria

1. **Primary mathematical checkpoint:** carry the canonical survivor guard (1), original x, exact source progression, and both merger words into a complete residual cover. Seek one source-preserving transition uniform in the repetition parameter across the first exit. It must close the entire retained class or move every alternative to an explicitly smaller well-founded obligation. Checking a few least representatives is calibration only.
2. **Bounded enabling experiment:** use an exact ancestor search at a small odd budget and compile each witness to its full progression domain. Publish the complete complement. Continue scaling only if the results expose a parameterized transition or a meaningful simplification of that complement. Do not treat the published full regular-expression construction as computationally viable at rapidly growing odd budgets.
3. **Analytic checkpoint in parallel:** prove a relative parity-tail estimate such as (6), or first establish a nontrivial weighted pushforward estimate for (9) beyond the free-digit window. Keep `h=b/3`, deadline `2b` as a precise benchmark. An ambient natural/logarithmic density theorem or a count with the wrong modulus dependence does not pass this checkpoint.
4. **Conditional secondary tools:** reopen a complexity or ranking subproject only when it supplies the missing forcing/coverage lemma. A source-dependent residual graph whose remaining infinite paths are all inadmissible positive-integer trajectories would be valuable. Another fixed-block countdown, a new feature-only ordinal encoding already covered by the obstruction, or another selected low-complexity tail does not supply that lemma.

A complete cover at fixed h is a theorem for all sources in its specified classes. A finite induction in h or a complete treatment of infinite unresolved branches is stronger. Either remains distinct from a global proof unless the reduced targets themselves are closed within a sufficient induction domain or already known to converge. The mathematical progress criterion should be a reduced universal obligation with a proved transport rule, not a larger fixed-depth success percentage.
