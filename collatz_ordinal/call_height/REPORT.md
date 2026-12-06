# Exact call heights: where omega squared is necessary, and where natural ranks suffice

## 1. Main conclusions

The unchanged formal call-dependency abstraction has intrinsic height exactly \(\omega^2\). Its minimal ordinal ranks are

\[
\rho(R_r(n))=\omega r,
\qquad
\rho(D_{r+1}(N,y))=\omega r+y.
\tag{1}
\]

Here every positive setup reset is permitted, independently of the original input. That unbounded branching is essential to the result.

If only the setup rule is restricted to \(1\le y\le n^2\), the same carrier and every other edge scheme have an exact **natural** rank:

\[
H(R_0(n))=0,
\]

\[
H(R_r(n))=n^{2^r}+2r-1\quad(r\ge1),
\qquad
H(D_{r+1}(N,y))=y^{2^r}+2r\quad(r\ge0).
\tag{2}
\]

The restricted graph's height is exactly \(\omega\). Every rank in (2) is attained by an explicit finite dependency path, so these formulas are intrinsic heights, not merely convenient upper bounds.

The actual maximal odd/even phase used by the recursive selector satisfies \(y<n^2\) for every active odd input \(n\ge3\). Thus the unrestricted \(\omega^2\) lower bound is not a necessity theorem for that actual selector, let alone for Collatz itself. The quadratic graph supplies a natural upper rank for its call dependencies while preserving arbitrary source gaps.

The full and quadratic graph results, including pointwise minimality and identification with internal well-founded ranks, have passed the separate cycle-eight Lean replay and representation audit. The elementary inclusion of actual Collatz phases and the refinement of concrete interpreter behavior have a different verification scope, detailed in Section 10.

## 2. The precise unchanged formal relation

The source is `../formal_cycle6/CollatzTypedCalls.lean`. Resolver states are \(R_r(n)\), with \(r\in\mathbb N\) and \(n\ge1\). Drain states are \(D_ℓ(N,y)\), with \(ℓ,N,y\ge1\). The four parent-to-child schemes are

\[
\begin{array}{rcll}
R_{r+1}(n)&\longrightarrow&R_r(n)&\text{inheritance},\\
R_ℓ(n)&\longrightarrow&D_ℓ(n,y),\quad y\ge1&\text{setup},\\
D_{r+1}(N,y)&\longrightarrow&R_r(y)&\text{source},\\
D_ℓ(N,y)&\longrightarrow&D_ℓ(N,z),\quad1\le z<y&\text{continuation}.
\end{array}
\tag{3}
\]

The formal relation's arguments are child first and parent second; (3) displays the execution-dependency direction for readability.

**There is no requirement that \(y\ge N\) or \(z\ge N\) in this formal abstraction.** The anchor is retained in the state, but it does not restrict the reset or continuation values. The carrier even includes states that would not be reached by the concrete selector. Resolver level zero has no outgoing dependency edges; its independently finite base-selector computation is treated as an atomic leaf in this graph.

Returns to a parent are not dependency edges. These graphs analyze recursive and loop-continuation obligations, not a stream of physical interpreter stack events.

For a well-founded relation, the intrinsic rank is defined by

\[
\rho(v)=\sup\{\rho(w)+1:v\longrightarrow w\},
\tag{4}
\]

with the empty supremum equal to zero. Its height is \(\sup_v(\rho(v)+1)\).

## 3. Exact rank of the unrestricted-reset graph

We prove (1) by induction on the level, and within a drain level by induction on its positive current.

Level-zero resolvers are leaves, so their rank is zero. Suppose the level-\(r\) resolver rank is \(\omega r\). A drain \(D_{r+1}(N,1)\) has only its source child \(R_r(1)\), so its rank is \(\omega r+1\).

At current \(y>1\), the source contributes \(\omega r+1\), while the continuation at \(y-1\) contributes

\[
(\omega r+y-1)+1=\omega r+y.
\]

All smaller continuation currents contribute no more. Thus

\[
\rho(D_{r+1}(N,y))=\omega r+y.
\]

The resolver \(R_{r+1}(n)\) has its inheritance child and a setup child for **every** positive \(y\). Therefore

\[
\rho(R_{r+1}(n))
=\sup\bigl(\{\omega r+1\}\cup\{\omega r+y+1:y\ge1\}\bigr)
=\omega r+\omega=\omega(r+1).
\]

This proves the exact successor equations, rather than only strict decrease.

### Pointwise minimality

Every ordinal-valued strict ranking must assign at least zero to the leaves. The source edge and unit continuation chain then force at least \(\omega r+y\) at each drain, once the previous resolver lower bound is known. The unbounded collection of setup children forces at least their successor supremum \(\omega(r+1)\) at the next resolver. Hence every strict ranking is pointwise at least (1).

The explicit values in (1) strictly orient every edge, so these lower bounds are attained. Every ordinal below \(\omega^2\) occurs: \(\omega r\) occurs at a resolver, and \(\omega r+k\), \(k\ge1\), occurs at a drain of level \(r+1\) and current \(k\). Consequently the exact height and least ordinal target are both \(\omega^2\). No natural-valued strict rank exists for this full abstraction.

The executable cofinal-witness function constructs a setup child above any proposed smaller ordinal threshold. For example, a fixed resolver \(R_2(159)\) has children of ranks \(\omega+y\) for arbitrarily large \(y\). Such children are permitted by (3), regardless of whether they resemble an actual phase from input 159.

## 4. An anchor-clipped graph is a different relation

The executable controller only continues draining while the checkpoint remains at least its original target. If one forms a separate abstraction enforcing \(y\ge N\) and \(N\le z<y\), its exact rank is

\[
\rho_{\mathrm{clip}}(R_r(n))=\omega r,
\qquad
\rho_{\mathrm{clip}}(D_{r+1}(N,y))=\omega r+(y-N+1).
\tag{5}
\]

The same unbounded setup cofinality preserves the global height \(\omega^2\), but the finite drain coefficient changes. At \(D_1(159,159)\), for instance, (3) has rank 159 because continuations down to one are allowed; the clipped graph has rank one because only its source child remains.

Equation (5) is not a correction to the unchanged formal relation. It describes another graph. The cycle-eight formal theorem uses (3), with (1), and does not silently introduce anchor restrictions. This comparison is useful for interpreting the models, but the clipped variant is not among the cycle-eight kernel-audited statements.

## 5. A general exact theorem for increasing setup caps

Now retain the full positive-current carrier and every inheritance, source, and continuation edge in (3), but replace setup by

\[
R_ℓ(n)\longrightarrow D_ℓ(n,y),
\qquad1\le y\le g(n),
\tag{6}
\]

where \(g:\mathbb N_{>0}\to\mathbb N_{>0}\) is strictly increasing. Such a function satisfies \(g(n)\ge n\). Its iterate \(g^r\) is also strictly increasing and at least the identity.

The exact natural rank is

\[
H_g(R_0(n))=0,
\qquad
H_g(R_r(n))=g^r(n)+2r-1\quad(r\ge1),
\tag{7}
\]

\[
H_g(D_{r+1}(N,y))=g^r(y)+2r\quad(r\ge0).
\tag{8}
\]

The level-zero resolver exception in (7) is essential; substituting \(r=0\) into its positive-level formula would incorrectly give \(n-1\) instead of zero. Formula (8) already includes \(D_1(N,y)=y\).

### Successor recurrence proof

At drain level one, the source rank is zero and the positive-current countdown gives rank \(y\). Setup at its maximum \(y=g(n)\), followed by the drain path, gives \(H_g(R_1(n))=g(n)+1\).

For \(r\ge1\), the source successor of \(D_{r+1}(N,y)\) has rank

\[
H_g(R_r(y))+1=g^r(y)+2r.
\]

For any continuation current \(z<y\), strict integer monotonicity gives \(g^r(z)+1\le g^r(y)\). Its successor rank is consequently at most the source successor. The source attains the maximum, proving (8).

At \(R_{r+1}(n)\), setup is maximal at \(g(n)\), yielding successor rank

\[
g^r(g(n))+2r+1=g^{r+1}(n)+2r+1.
\]

This dominates the inheritance successor \(g^r(n)+2r\), because \(g(n)\ge n\). Thus (7) holds at the next level. Every rank is an ordinary finite integer.

### An explicit path attaining every rank

There is a more concrete lower-bound proof. Starting at \(R_r(n)\), choose the maximum permitted reset, then immediately take the source edge to the next lower resolver. Repeat until reaching

\[
D_1(\text{retained anchor},g^r(n)).
\]

Count down by one to current one, then take the source edge to a level-zero leaf. The path has

\[
2(r-1)+1+(g^r(n)-1)+1=g^r(n)+2r-1
\]

edges. Starting at a drain of level at least two adds its immediate source edge and gives (8). A level-one drain simply counts down and reaches its leaf in \(y\) edges.

Every edge on these paths decreases (7)–(8) by exactly one. Every edge anywhere in the graph decreases the rank by at least one. Hence the displayed length is the attained longest dependency path, proving exactness and pointwise minimality among all ordinal-valued strict rankings.

Because level-one drains have every finite positive rank, the graph's exact global height is \(\omega\), for every such cap. The amount of growth in \(g^r\) affects finite heights, but does not change this ordinal height.

## 6. Quadratic setup and explicit examples

Take \(g(n)=n^2\). Then \(g^r(n)=n^{2^r}\), so (7)–(8) specialize to (2). Only setup edges have been restricted. In particular, the carrier still includes a drain with anchor two and current 100, and its source and continuation edges still exist. The rank theorem does not quietly remove such states merely because setup from resolver input two cannot reach them.

Some exact resolver ranks are:

| State | Exact intrinsic rank | Earlier valid upper rank \((2n)^{2^r}\) |
|---|---:|---:|
| \(R_1(2)\) | 5 | 16 |
| \(R_2(2)\) | 19 | 256 |
| \(R_3(2)\) | 261 | 65,536 |
| \(R_2(3)\) | 84 | 1,296 |
| \(R_3(1)\) | 6 | 256 |

The earlier upper rank remains valid. The new formula determines the exact height and supplies a maximizing path. These heights count dependency edges on one longest path; they are not total arithmetic operation counts, total call-tree sizes, or shortcut Collatz stopping times.

The symbolic arithmetic implementation in `../bounded_call_ranks/` keeps large powers unevaluated when checking dependency schemas. The finite successor oracle in this directory independently computes maximum-child ranks for small states, without using the claimed closed formula. Its results agree for the quadratic cap and for the other increasing caps \(g(n)=n\), \(n+1\), and \(2n\).

## 7. Why the quadratic cap includes actual maximal phases

For an active odd input \(n\ge3\), let

\[
n+1=2^h a,
\qquad h\ge1,\quad a\text{ positive odd}.
\]

After its maximal odd run, the checkpoint is \(3^ha-1\), which is even. The following maximal even run has at least one step, so its endpoint satisfies

\[
y\le\frac{3^ha-1}{2}
<\frac{(2^ha)^2}{2}
=\frac{(n+1)^2}{2}
\le n^2.
\tag{9}
\]

The strict inequality uses \(3^h<4^ha\); the last inequality holds for every integer \(n\ge3\). This proves the actual maximal-phase endpoint is strictly below \(n^2\).

The same estimate holds at every checkpoint after at least one even step. This includes a setup clipped at its first visit below the original target: for n=3 the full phase ends at one while the clipped checkpoint is two. Internal odd steps increase their input, so such a first crossing can occur only in the even run. Both full and clipped setup checkpoints therefore satisfy the quadratic cap.

The recursive selector performs only such a phase at an active setup. Its source calls lower the tier, and its continuing drain checkpoints decrease. Therefore its logical call dependencies satisfy the quadratic setup bound and form a subrelation of the graph ranked by (2). The companion proof and executable arithmetic checks are in `../bounded_call_ranks/RESULTS.md`.

This statement does not bound every intermediate value inside every accepted source certificate by \(n^2\). Level-zero sources are atomic nodes in the call graph; their independently finite arithmetic work has a separate justification. Nor does (9) assert that successive maximal phases globally decrease the original input.

## 8. Concrete dependencies, finite branching, and ordinal scope

For a fixed call state in the recursive hierarchy implemented in `../repeated_transfer/closure.py`, the actual controller chooses finitely many immediate source and continuation dependencies. Its independently established well-foundedness implies a natural intrinsic rank at that node: the maximum of finitely many child ranks plus one is again finite. The explicit capped rank (2) provides a direct upper bound without needing an unknown Collatz stopping-time function.

The logical dependency semantics nevertheless have unbounded finite heights. The previously proved odd-ladder families with \(h\ge59\) require more than \(h\) actual level-one source calls, and therefore at least \(h\) continuing-drain edges, before their retained original target is crossed. Thus, when all inputs are included and loop continuations are represented by the stated logical edges, this hierarchy's concrete dependency relation has global height \(\omega\). This is not a claim about the physical stack depth of an iterative implementation, and it does not give each concrete node's exact height. Later direct family recognizers can bypass those hierarchy calls; their parsing steps have their own natural bounds.

The distinction is therefore:

| Relation | Setup freedom | Exact height or proved bound |
|---|---|---|
| Unchanged full formal relation | every positive reset at each fixed input | exact \(\omega^2\) |
| Separate anchor-clipped abstraction | every reset at least the retained anchor | exact \(\omega^2\), with a different finite drain term |
| Same full carrier, setup bounded by \(n^2\) | finitely many resets per fixed input | exact \(\omega\), with formulas (2) |
| Actual logical \(S_r\) dependencies | the computed phase endpoint and actual source choices | natural rank per node; global \(\omega\) for the specified continuation semantics |

The formal \(\omega^2\) lower bound belongs to the infinite-reset abstraction. It is not a proof-theoretic lower bound for Collatz, a necessity theorem for the actual selector, or evidence that increasing ordinal size will settle coverage.

## 9. Why finite numerical truncations do not prove the transfinite result

As a diagnostic, impose a uniform setup cap \(1\le y\le M\). For inputs in the finite carrier \(1,\ldots,M\), direct successor recursion gives

\[
H_M(R_r(n))=r(M+1),
\qquad
H_M(D_{r+1}(N,y))=r(M+1)+y.
\]

At a fixed level \(r\ge2\), increasing \(M\) yields unbounded natural resolver ranks, whose supremum is \(\omega\). The unrestricted resolver rank is \(\omega r\), not merely \(\omega\). Thus finite cap experiments alone do not recover the exact transfinite successor structure. The unbounded cofinality argument in Section 3 is essential.

The tests retain this numerical truncation as a negative control. They do not infer an ordinal from a plotted growth rate or from increasingly long finite paths.

## 10. Formal and executable verification scope

The cycle-eight pinned replay receipt at `../formal_cycle8/verification_receipt.json` reports a passing audit of 65 public roots: 58 theorems and seven definitions. It records internal representation exclusions, preservation of prior source hashes, and the three standard Lean kernel axioms `Classical.choice`, `Quot.sound`, and `propext`, under the explicit ambient `ConLeche.SetTheory V` hypothesis and the pinned upstream bootstrap assumptions.

The audited results include the exact full ranks (1), their pointwise minimality, equality with the internal well-founded rank, and exact height \(\omega^2\). They also include the separately defined quadratic-setup relation, the improved finite formulas (2), their strict decrease and pointwise minimality, and exact height \(\omega\).

The receipt explicitly does **not** formalize the anchor-clipped comparison, the general strictly increasing-cap theorem, the actual phase inclusion (9), a refinement of every Python interpreter transition to either relation, or a rank on interpreter return events. Those distinctions are retained here. The actual-phase argument and generic-cap theorem have mathematical proofs and executable checks; they are not being silently promoted to kernel-audited refinements.

Six local test groups check the exact drain recurrences; constructive resolver cofinality; the anchor-model distinction; the generic capped formulas against an independent finite successor oracle; attained maximal paths; and uniform-cap negative controls. `experiments.py` writes exact examples to `results.json`.

## 11. What this establishes about the research plan

The ordinal accounting is now calibrated to a precise graph: \(\omega^2\) is both sufficient and necessary for the unchanged unbounded-reset abstraction, while an actual arithmetic setup bound yields exact natural heights in the corresponding bounded abstraction. This replaces a general appeal to large ordinals with concrete minimality and inclusion statements.

The coverage obligation is separate. Every selector tier is independently total because it can return a coverage gap. A sharper or minimal rank proves that this proof-construction process finishes; it does not turn a gap into a descent certificate. Universal first descent, or an independently justified family of selectors covering every positive input, remains to be established.
