# Assessment of the post-report results

Date: 9 December 2026. Prepared from the complete proof notes in the three post-report components, not only their README summaries. This is an assessment and a small new derivation; it does not claim a proof of Collatz or new exhaustive coverage.

## 1. What the supplementary results actually establish

The most consequential new result is the exact fixed-source coverage theorem for the recursive constructor. It turns an attractive supply of families into a precise statement about what the constructor can and cannot settle. The second valuable development is the source-preserving normalization of the expanding-return family. The fixed-word compiler and the literature-based ancestor-language specification are useful tools for exploiting that structure. The six calibration families are reproducibility controls, not evidence of a uniform covering theorem.

| Component | Established result | Quantifier that is still missing | Assessment |
|---|---|---|---|
| `research_directions/recursive-sufficient-set-2026-12-08/arithmetic/RECURSIVE_PREFIX_FAMILIES.md` | An explicit valid smaller-S ancestor family at every ternary depth, and such families intersect every finite expanding binary prefix. Some give a smaller ancestor before the long forward ascent ends. | Every individual source is covered by some family. | Valuable family construction; “every depth” and “every ascent length” are not source-complete coverage. |
| `research_directions/recursive-sufficient-set-2026-12-08/global/EXACT_SOURCE_COVERAGE.md` | For a fixed source, the eligible search collapses to one deepest test. All passing depths produce the same complete word and target. The exact annulus `v3(x-20)=17` fails the entire eligible EE-seeded constructor. | A different constructor or a forward/two-arm rule for the leftover sources. | The strongest strategic information: it stops redundant deepening of the existing constructor. |
| `research_directions/annulus-forward-mergers-2026-12-08/TWO_ARM_ANNULUS_CALIBRATION.md` | Six exact smaller-S forward-return certificates at h=15,16,53, each extended to a whole arithmetic progression. | A rule for an unbounded set of h, or an exhaustive cover even for one fixed h. | Real certificates, but all six target arms are empty. They do not yet demonstrate the intended genuine two-arm mechanism. |
| `research_directions/sequence-existence-literature-2026-12-08/GENERALIZED_CERTIFICATES.md` | Exact solution sets for a fixed pair of parity words; endpoint integrality is equivalent to all guards for a fixed shortcut word; exact CRT intersections and size truncation. | Existence of a successful word pair for every source. | A complete algebraic compiler for specified words, not a termination or covering theorem. |
| Same note, repeated-block coordinates | An exact parameterization retaining the original x, actual word guards, exact annulus, and increasing ternary precision at the exit. | How that precision forces a smaller merger on the prescribed orbit. | The most useful positive structural lead in these supplements. |
| `research_directions/sequence-existence-literature-2026-12-08/INVERSE_AND_SUFFICIENT_SETS.md` | A specification for an exact fixed-input, fixed-odd-budget ancestor-language test, including arbitrary even runs; an exact odd-budget/forward-delay obstruction; exact graph-potential conditions. | A sufficient budget/meeting rule uniform in x, or a sound residual graph with a decreasing rank. | Strong supporting methods and clear limits; neither engine nor new coverage was implemented. |

### The exact coverage obstruction deserves prominence in the report

For x>20 in S, put M=v3(x-20). The eligible recursive search succeeds if and only if the explicit valuation/unit/size test at terminal depth N=M passes. Passing earlier depths only reproduce the same full inverse word. At M=17, the arithmetic skips that annulus completely: U_17 is divisible by 3, and the eligible EE-seeded construction gives no certificate for any source in the annulus. This is an infinite failure theorem for that construction, not a failure of a finite search and not a counterexample to Collatz. Shorter runs outside the sufficient size budget and genuinely different inverse constructions are not excluded.

The finite-base pure-ancestor obstruction is also decisive. If all sources outside a finite convergent base had strictly smaller S ancestors, induction would put the infinite set S into the finite union of the finite forward orbits of those base points. Consequently a global proof with a finite base must use forward movement/two-arm mergers somewhere, or introduce an independently proved infinite base family. It remains entirely useful to employ direct ancestors on selected subsets.

### What the six forward-return families cover

Their extra binary refinements after the prescribed prefix have lengths 23,31,14,20,72,135. Thus each family covers precisely one fraction 2^(-e) of its original fixed-h/unit cylinder, with e one of those six numbers. The coefficients contract, so each recorded word extends to a full progression. Nevertheless these are six sparse refinements at three h values, not a quantitative trend, a return-time theorem, or a partition of the complements. A first return for the least source is only a return by that time for the other sources in its progression.

## 2. Is Stérin's ancestor language the next proof direction?

It should be a supporting exact search tool, with a bounded pilot, rather than the central proof hypothesis.

Stérin's Theorem 1 describes the ancestors of a fixed z with exactly k odd steps and any number of even steps. Intersecting the resulting regular language with y=20 mod27 and 0<y<x gives an exact fixed-(x,z,k) existence test. This removes an arbitrary total-arm-length cutoff, which is a genuine improvement over a naive bounded inverse tree.

It does not choose z, prove that any k works, or give an automaton uniform in the varying parameterized endpoints. The published expression has 2^k 3^(k(k-1)/2) branches; at k=25 this is 2^25 3^300. This is a warning about that explicit construction, not a lower bound for every possible implementation.

For the stressed word `(111100)^h0000011`, a merger at or after the exit satisfies the repository's necessary condition

\[
2^\sigma(3/2)^k>\frac{3^{4h+2}}{2^{6h+7}}.
\]

Thus bounded k and bounded extra forward delay cannot cover unbounded h. Allowing unbounded even runs on the target arm does not remove this obstruction. At h=53 the immediate meeting already needs k>=25. Conversely, the condition says nothing against a merger at an earlier fixed clock. The recursive-family results already show why that distinction matters.

**Recommended use:** test a few small budgets at deliberately chosen early clocks or after enough actual forward delay, recover exact witnesses, compile their full progression domains, and retain every complementary class. Stop expanding a language when its resource growth only buys isolated certificates with increasing binary refinement. Promote it to the main route only when a reusable word construction or a well-founded residual transition appears.

Primary source: [Stérin, arXiv:1907.00775v4, Theorem 1](https://arxiv.org/pdf/1907.00775v4). The exact odd-budget gate and the limits of its application are proved in the repository note cited above.

## 3. New elementary deduction: uniform inverse guards from a rational center

**Novelty label:** The following lemmas are derived for this assessment from the repository's affine formulas. They are not results attributed to the literature and are not assertions that a successful word exists.

Write E(z)=2z and O(z)=(2z-1)/3. An inverse word J of length d and odd-inverse count k has the form

\[
J(z)=\frac{2^d z-C}{3^k},\qquad C\ge0.
\tag{1}
\]

Appending E doubles C; appending O replaces C by 2C+3^k, before incrementing k. For an integer input z, terminal integrality implies integrality at every intermediate inverse step. One can peel off the final operation: multiplication by 2 cannot cancel a denominator that is a power of 3, and an integral O output likewise forces the previous state integral. Induction proves the assertion. Starting from positive integer z, every integral O step has input at least 2 and positive output, and E preserves positivity. Consequently terminal integrality supplies an actual positive ancestor, with no additional hidden parity assumptions.

If z and a rational center a agree modulo 3^m, with denominator of a coprime to 3, then

\[
J(z)-J(a)=2^d3^{-k}(z-a).
\]

For k+3<=m, the final condition J(z)=20 mod27 is therefore equivalent to J(a)=20 mod27. The latter condition includes 3-adic integrality. Since J(z) has only a power of 3 in its denominator, it then is an ordinary integer and the preceding argument gives the actual arm. This is a uniform guard lemma, not a size lemma.

### 3.1 The common post-exit center and the original size bound

The inherited coordinates are

\[
x=\frac{81\,2^{6h}r-65}{17},\qquad
z_h=\frac{3^{4h+6}r+2135}{2176},\qquad 3\nmid r,
\tag{2}
\]

with all the inherited integrality, actual-prefix, and exact-annulus guards on r retained. Put m=4h+6 and a=2135/2176. If k+3<=m, the uniform S guard for J is exactly

\[
H:=2135\,2^d-2176C
\equiv20\cdot2176\cdot3^k\pmod{3^{k+3}}.
\tag{3}
\]

Under this guard let eta=H/3^k, which is an integer. Direct subtraction gives the exact size test

\[
2176(x-J(z_h))=
\left(81\,2^{6h+7}-2^d3^{4h+6-k}\right)r-8320-\eta.
\tag{4}
\]

In particular eta need not be positive; dropping or changing its sign is invalid. The ratio of the leading coefficients is

\[
\rho=2^{d-6h-7}3^{4h+2-k}.
\tag{5}
\]

For rho<1 it is enough to check (4) at the least admissible r in each retained class. A simple stronger condition is rho<=1/2 and h>=1: the coefficient of r is at least 81*2^(6h+6), while

\[
\eta\le 2135\,2^d/3^k
\le\frac{2135}{3^{4h+2}}2^{6h+6}
<3\,2^{6h+6}.
\]

Thus (4) is positive for every r>=1. One sufficient word-family target is k=4h+3, d<=6h+7, together with (3). It has rho<=1/3 and uses exactly the available common-center precision. **No such family has been constructed.** A fixed word cannot satisfy this target for unbounded h; its odd budget necessarily grows.

### 3.2 Earlier meeting: one fixed word could suffice for all sufficiently long prefixes

Let F(x)=(81x+65)/64, a_*=-65/17, and fix c>=1. On the exact annulus, v3(x-a_*)=4. Therefore

\[
F^c(x)-a_*=(81/64)^c(x-a_*),\qquad
v_3(F^c(x)-a_*)=4c+4.
\tag{6}
\]

Assume the first c blocks are actual. If an inverse word J has k<=4c+1 and J(a_*)=20 mod27, it gives an actual S ancestor of F^c(x) uniformly over this source class. The guard is

\[
-65\,2^d-17C
\equiv20\cdot17\cdot3^k\pmod{3^{k+3}}.
\tag{7}
\]

Its coefficient relative to x is rho=2^(d-6c)3^(4c-k). The particular conditions k=4c+1 and d<=6c imply rho<=1/3. Since J(a_*)<0,

\[
J(F^c(x))=\rho(x+65/17)+J(a_*)
<\tfrac13(x+65/17)<x
\]

for every positive x in S. Hence **one such word at one fixed c would cover every stressed h>=max(c,15), both units and every lift**, by meeting before the exit. This is a sharply formulated search target; its existence is unproved.

### 3.3 Retain the other thirteen known ternary digits

The constant centers above throw away source information. The annulus anchor 20 supplies stronger centers:

\[
a_c=F^c(20),\qquad b_h=G(F^h(20)),\qquad G(v)=(9v+160)/128.
\]

Since x-20=3^17u with 3 not dividing u,

\[
v_3(F^c(x)-a_c)=4c+17,\qquad
v_3(z_h-b_h)=4h+19.
\tag{8}
\]

The same lemma therefore gives uniform S guards through k<=4c+14 at an early clock and k<=4h+16 after the exit. These centers have denominators coprime to 3. They need not be integer actual trajectory values; only the original source and meeting point are asserted actual.

For an early-clock word, write

\[
J(F^c(x))=\rho(x-20)+J(a_c),\qquad
\rho=2^{d-6c}3^{4c-k}.
\tag{9}
\]

If J(a_c)=20 mod27 and k<=4c+14, integrality and S membership hold uniformly. For rho<1, the exact sufficient size check is

\[
\rho(x_{\min}-20)+J(a_c)<x_{\min},
\tag{10}
\]

where one may conservatively use x_min=20+3^17, or the least actual admissible source. The left-minus-right difference then decreases with x. Positivity follows from the actual inverse-arm argument, not from treating a_c as an ordinary positive source.

These refined centers are preferable inputs for the next source-complete search. They depend on c or h, so a uniform automaton or a reusable macro does not follow automatically. Splitting the two units, or further exact ternary refinements, can retain still more precision. The coarse-center nonfinding below does not test those stronger possibilities.

## 4. Small exact probes and their limited implications

No broad ancestor-language search was run. A finite inverse-state exploration from a_*=-65/17 was carried through length 30. Writing the current center as s/17, E sends s to 2s, and O sends it to (2s-17)/3 when integral. A state divisible by 3 can be discarded: thereafter only E is possible and S cannot be reached. At a fixed length, states with the same (s,k) can be merged because both final value and coefficient 2^d/3^k agree.

At length 30 there are 8,912 retained states. Across lengths 1 through 30 there are 1,999 terminal-S state records. For each such record choose the smallest available early clock c=max(1,ceil((k-1)/4)); larger clocks only increase rho. None has rho<1. In particular the stronger k=4c+1,d<=6c target fails for c=1,...,5. Equality rho=1 is attained by `(EEOOOO)^c`, the reverse original cycle; it returns the center and the source exactly. The first non-cycle ratio is 16/3, at d=10,k=5,c=1, word `OEOOOEEEEO`, center -443/17.

This is a bounded nonfinding for the coarser center and precision range. It is not an impossibility theorem for early mergers, refined centers, finer source partitions, later forward movement, or nonperiodic word families.

### A second pilot retained the full annulus anchor

To avoid stopping at a coarsening that discarded thirteen ternary digits, the same exact exploration was repeated at the five refined centers a_c=F^c(20), c=1,...,5, through inverse length 30, with k<=4c+14. For each c, both least positive sources satisfying the actual F^c binary cylinder and the exact unit classes x=20+3^17 u mod3^18, u=1,2, were prepared by CRT. Any contracting terminal-S word would then have had its exact affine size check performed at those two bases; monotonicity would extend success to both entire classes.

| c | Refined center a_c | Retained states at length 30 | Terminal-S records over lengths 1--30 | Records with rho<1 |
|---:|---|---:|---:|---:|
| 1 | 1685/64 | 8,846 | 1,991 | 0 |
| 2 | 140645/4096 | 8,905 | 1,983 | 0 |
| 3 | 11658485/262144 | 8,907 | 2,002 | 0 |
| 4 | 961376645/16777216 | 8,911 | 1,998 | 0 |
| 5 | 78962027285/1073741824 | 8,912 | 1,999 | 0 |

No record passed the strict-contraction criterion, so no intercept test was reached. In principle rho=1 with J(a_c)<20 would also give a uniform strict reduction. The equality records in this probe all have J(a_c)=20 and give the original reverse word, so they return x unchanged. This is an exact absence result for the specified word lengths, clocks, uniform guard range, and one-word scope. It does not test an exhaustive partition into additional ternary classes, c>5, longer inverse words, later forward movement, or a decreasing transition between residual families. It makes the refined-center criterion concrete and testable without pretending that it has already supplied a merger.

### Reusable center macros do not supply a free improvement

There are 16 admissible seven-letter inverse prefixes from 2135/2176; their terminal numerators over denominator 17 are

`-67, -65, -45, -33, -28, -11, 1, 18, 71, 105, 224, 349, 621, 689, 706, 2135`.

At this point all centers lie in the 2-adic integers. Exact finite iteration of the natural rational shortcut map shows that only -65/17, 1/17, and 71/17 among these terminal centers are periodic. Their primitive cycles have (length,odd count)=(6,4),(7,2),(31,18), respectively; the other centers are strictly preperiodic. An inverse path from a nonperiodic center cannot enter a closed cycle, because the deterministic forward map from a cycle never leaves it. A closed inverse macro available from one of the periodic centers is a repetition of its forward cycle in reverse.

The two positive cycles have inverse multiplier greater than one and cannot by themselves compensate the growing forward multiplier. The negative cycle has exactly the original 4/6 odd density. In particular `OOEEEEE(EEOOOO)^h` merely reconstructs x. A fixed prefix, repetitions of this cycle, and a fixed suffix reduce to a finite early-clock problem. This identifies the limitation of the most obvious macro proposal; it does not exclude nonperiodic inverse words, or source-dependent refinements beyond the common center.

### Reproduction code for the bounded probe

The following is the original internal-lane reproduction code, embedded here rather than added to a frozen component. It reproduces the finite early-center statistics using exact integers and fractions. The lead independently reproduced these counts using fixed-denominator integer numerators in [bounded_center_probe.py](bounded_center_probe.py); its machine-readable output is [bounded_center_probe.json](bounded_center_probe.json).

```python
from fractions import Fraction

states = {(-65, 0): ""}
terminal_records = []
counts = []
for d in range(1, 31):
    nxt = {}
    for (s, k), word in states.items():
        nxt.setdefault((2*s, k), word + "E")
        if (2*s-17) % 3 == 0:
            t = (2*s-17) // 3
            if t % 3:
                nxt.setdefault((t, k+1), word + "O")
    states = nxt
    counts.append(len(states))
    for (s, k), word in states.items():
        if (s-20*17) % 27 == 0:
            c = max(1, (k+2)//4)
            rho = Fraction(2**d * 3**(4*c), 2**(6*c) * 3**k)
            terminal_records.append((rho, d, k, c, s, word))

assert counts[-1] == 8912
assert len(terminal_records) == 1999
assert not any(row[0] < 1 for row in terminal_records)
print(sorted(terminal_records)[:10])

# The sixteen seven-letter center prefixes and their finite rational orbits.
prefixes = {(Fraction(2135, 2176), 0): ""}
for _ in range(7):
    nxt = {}
    for (z, k), word in prefixes.items():
        nxt.setdefault((2*z, k), word + "E")
        v = (2*z-1)/3
        if v.denominator % 3:
            nxt.setdefault((v, k+1), word + "O")
    prefixes = nxt
assert len(prefixes) == 16
for (z, k), word in sorted(prefixes.items()):
    assert z.denominator == 17
    seen, vals, n = {}, [], z.numerator
    while n not in seen and len(vals) < 10000:
        seen[n] = len(vals)
        vals.append(n)
        n = n//2 if n % 2 == 0 else (3*n+17)//2
    assert n in seen
    cycle = vals[seen[n]:]
    print(word, z, k, "preperiod", seen[n],
          "cycle", cycle, "odd", sum(v % 2 for v in cycle))

# Refined centers: retain all seventeen source ternary digits.
for c in range(1, 6):
    center = Fraction(20)
    for _ in range(c):
        center = (81*center+65)/64
    ternary_mod, binary_mod = 3**18, 64**c
    binary_residue = (-65*pow(17, -1, binary_mod)) % binary_mod
    bases = []
    for unit in (1, 2):
        a = 20+3**17*unit
        x = a + ternary_mod * (
            (binary_residue-a)*pow(ternary_mod, -1, binary_mod)
            % binary_mod)
        bases.append(x)
    states = {(center, 0): ""}
    terminal_count = contracting_count = success_count = 0
    for d in range(1, 31):
        nxt = {}
        for (z, k), word in states.items():
            nxt.setdefault((2*z, k), word+"E")
            v = (2*z-1)/3
            if (v.denominator % 3 and v.numerator % 3
                    and k < 4*c+14):
                nxt.setdefault((v, k+1), word+"O")
        states = nxt
        for (s, k), word in states.items():
            if (s.numerator*pow(s.denominator, -1, 27)-20) % 27:
                continue
            terminal_count += 1
            rho = Fraction(2**d*3**(4*c), 2**(6*c)*3**k)
            if rho >= 1:
                continue
            contracting_count += 1
            ys = [rho*(x-20)+s for x in bases]
            assert all(y.denominator == 1 for y in ys)
            if all(0 < y < x for x, y in zip(bases, ys)):
                success_count += 1
    print(c, center, len(states), terminal_count,
          contracting_count, success_count)
    assert contracting_count == success_count == 0
```

## 5. Recommended direction and next theorem

**Priority 1: a source-complete smaller-S forward/two-arm rule.** Keep the published sufficient set as the global induction domain. Use the exact compiler, the original x, and the full binary/ternary constraints to attack a whole residual family. The annulus plus long `(111100)` ascents is a useful stringent milestone, but solving only that stress family would still leave the rest of S to cover.

A concrete first theorem to seek is: there is a fixed early clock c and a finite set of inverse words, with an exhaustive explicit source partition, such that every x with `v3(x-20)=17` and actual initial `(111100)^c` has a smaller S ancestor of F^c(x). A single word satisfying (8)--(10) would be stronger and simpler. A finite cover must preserve every complementary ternary class and any binary refinement. This would immediately handle all longer stressed prefixes with h>=max(c,15), instead of adding isolated h values.

If that finite early cover fails, the next acceptable result is an explicit unbounded-h word construction or a proved decreasing transition on the exact residual parameters. A numerical coverage percentage at one depth is not a substitute. Search bounds should be expanded only when the previous stage reveals a repeatable structural relation.

**Priority 2: a proof-producing residual graph or parameter rank.** Valid certificates may remove cells from a sound source-preserving abstraction. Then seek exact potentials on the remaining recurrent components, with the original size bound or another well-founded order retained. A pure residue graph forgets whether an S return is smaller. A heavy abstract cycle is an obstruction to that abstraction, not evidence of an actual positive counterexample. Positive-integer realization must be checked explicitly, as in the modulo-27 exclusion of the all-odd loop.

**Supporting tool: small ancestor-language pilots.** Use Stérin to establish fixed-budget completeness where that completeness answers a useful question, preferably at early clocks or after explicitly justified forward delay. Avoid expanding the k=25 expression as the next major engineering project without structural compression. No language representation alone proves that one budget eventually succeeds.

**Pause:** further EE-seeded depth escalation on the excluded annulus, more selected families advertised as coverage, more fixed-position endpoint-lattice optimization, or larger calibration tables without a rule for the complement. Reopen a paused approach when there is an additional implication that addresses its identified obstruction.

### Success and stop criteria

| Project | Success warranting continuation | Stop or redesign trigger |
|---|---|---|
| Early/parameterized merger search | One whole-family theorem, an exhaustive finite cover, or a residual transition with a proved decreasing rank | New words only select ever narrower cylinders; no invariant or complement rule emerges |
| Ancestor language | Exact emptiness/nonemptiness resolves a meaningful complete budget, and witnesses reveal a reusable domain pattern | Construction cost grows with k while only individual input successes accumulate |
| Residual graph | Every removed cell has a full certificate; all remaining actual tails satisfy an exact potential plus additive-term/cycle argument | The graph loses the original order or depends on deleting an unproved expanding branch |
| Common-center macros | A finite nontrivial escape or finer source-dependent word family with verified size | Repeating the original reverse cycle, or reinterpreting the length-30 nonfinding as a global impossibility |

## 6. Literature dependencies to retain accurately

The global relevance comes from [Monks et al., Theorem 6.4](https://arxiv.org/pdf/1204.3904v2): every divergent positive orbit and every nontrivial positive cycle meets S. Ordinary progression sufficiency and back-tracing reachability do not provide the strictly smaller S target.

The finite-cover methodology is compatible with [Applegate--Lagarias, complete prefix-code certificates](https://arxiv.org/pdf/math/0103054), but their covering/counting conclusions must not be substituted for the repository's order-sensitive target. Exact residual termination certificates also have methodological precedent in [Yolcu--Aaronson--Heule](https://arxiv.org/pdf/2105.14697v3), not an imported proof for this residual system.

The source-completeness boundary is reinforced by [Laarhoven--de Weger](https://arxiv.org/pdf/1209.3495): finite parity coding and 2-adic realization do not imply one ordinary positive integer realizes an infinite expanding path. Here every finite repeated prefix has positive representatives, while infinite repetition would force x=-65/17. That negative rational is useful arithmetic structure, not a possible positive counterexample.

The recommended research program therefore needs a new existence or well-foundedness implication. The post-report work has made that implication much more precise; it has not supplied it yet.
