# The project record: families, experiments, and verification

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
