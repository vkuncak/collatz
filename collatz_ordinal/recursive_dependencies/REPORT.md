# Recursive dependencies, exact source guards, and hierarchy separation

## 1. Result and scope

The four obligations for controlled repeated transfer can be met together: retain one original target, preserve every source guard, permit arbitrary increases inside certified phases, and use an independently well-founded recursive dependency. The resulting procedures are **total partial selectors**: each returns either a checked first-descent certificate or an explicit coverage gap. Their totality does not assume that every Collatz orbit descends.

This directory supplies a symbolic guard compiler, a recursive source grammar with an input-derived natural parameter, an ordinal model of the recursive call relation, and independent checks of the classes separating every finite level of the frozen selector hierarchy. The actual hierarchy is implemented in `../repeated_transfer/closure.py`; the direct arithmetic family constructors are in `../recursive_families/families.py`.

The new separation is specific and useful: for every finite level of that frozen hierarchy there is an explicit nonempty dyadic class of inputs that the next level certifies and that level does not. Thus no fixed finite level of this particular hierarchy has universal coverage. Define the acceptance set

\[
A_r=\{n>1:S_r(n)\text{ returns certified}\}.
\]

Every \(S_r\) is a total function; \(A_r\) records successful certification, rather than its function domain. Separately, the union of these acceptance sets equals the pointwise first-descent domain. These two statements are compatible and do not settle universal first descent.

All claims below concern the shortcut map

\[
C(n)=\begin{cases}n/2&n\text{ even},\\(3n+1)/2&n\text{ odd},\end{cases}
\]

with actual executions stopped at 1. Affine identities may use the unrestricted extension at 1; an actual earlier arrival at 1 already closes any original target greater than 1.

## 2. Exact symbolic pullback of a guarded source

Let a parity prefix \(P\) of length \(k\), containing \(s\) odd steps, have affine action

\[
F_P(a)=\frac{Aa+b}{2^k},\qquad A=3^s.
\]

A source certificate may apply only on the class

\[
G(m,r,u)=\{x\ge u:x\equiv r\pmod {2^m}\}.
\]

The exact positive preimage through the indicated parity prefix is

\[
a\equiv A^{-1}(2^kr-b)\pmod {2^{k+m}},
\qquad
a\ge\max\left(1,\left\lceil\frac{2^ku-b}{A}\right\rceil\right).
\tag{1}
\]

The inverse exists because \(A\) is odd. The congruence implies that \(Aa+b\) is divisible by \(2^k\); the standard unique parity-cylinder identity then implies that \(P\) is the actual parity prefix. Dividing the congruence by \(2^k\) proves the required endpoint residue. The displayed lower bound is exactly the endpoint lower bound because \(A>0\). These implications are reversible, proving exactness rather than only a sufficient condition.

Two dyadic guards have empty intersection if their residues disagree modulo the smaller modulus. Otherwise their intersection uses the finer residue and the maximum of their lower bounds. Applying (1) to each source through the **entire accumulated prefix** therefore preserves every source requirement in the original variable.

The implementation is `guards.pullback` and `guards.intersect`. The compiler accepts a checked source certificate, or an explicitly consumed nonempty prefix of its word. A clipped use retains the full source guard: consuming fewer steps does not authorize weakening its hypotheses.

### Closing against the original target

Suppose the complete accumulated word has affine action

\[
F(a)=\frac{A'a+b'}{2^K}.
\]

The compiler requires \(\Delta=2^K-A'>0\) and appends the exact integer threshold

\[
a\ge\left\lfloor\frac{b'}{\Delta}\right\rfloor+1.
\tag{2}
\]

This proves \(F(a)<a\), where \(a\) is still the original input. It does not substitute an intermediate checkpoint for the target. When a specific original input is intended, `required_input` verifies that all pulled-back guards and (2) still contain it.

For example, the contracting word `11101001` has threshold 27. Its parity cylinder is 7 modulo 256, whose first admitted point after that threshold is 263. The compiler can legitimately produce this refined infinite class, but rejects `required_input=7`. This prevents a successful refinement from being misreported as a proof for an excluded small input.

For the seed-159 proof, the compiler obtains a depth-21 class. It also certifies the same proof for \(159+2^{81}\), an 82-bit input, at depth 21. A conservative point lift whose least representative must equal that large input requires depth at least 82. Symbolic pullback can therefore retain a much larger class than point anchoring without losing any source lower bound.

This compiler preserves a fixed sound proof path. It does not claim that the deterministic selector makes the same priority choices at every input in the compiled class; such a provenance claim needs its own selector analysis.

## 3. A recursive source grammar with an input-derived parameter

Write

\[
y=1+4^t b,\qquad t\ge0,\quad b>0\text{ odd}.
\tag{3}
\]

Here \(t=v_2(y-1)/2\); an odd valuation is outside this particular grammar. The parameter is determined by the input, rather than supplied as a maximum permitted orbit length.

If \(t>0\), then \(y\equiv1\pmod4\) and \(y\ge5\). The known source word `10` applies and gives

\[
\frac{3y+1}{4}=1+4^{t-1}(3b).
\]

The recursive call has parameter \(t-1\), and the odd unit becomes \(3b\). At parameter zero, \(y=1+b\) is even and the source word `0` completes the proof. Consequently the grammar produces

\[
L_t=(10)^t0,
\qquad
F_{L_t}(y)=\frac{1+3^tb}{2}<y.
\tag{4}
\]

The exact guard is the cylinder

\[
y\equiv1+4^t\pmod {2\cdot4^t},\qquad y\ge2,
\]

with least representative \(1+4^t\). The formula includes \(t=0\), whose residue is 0 modulo 2 and least representative is 2. `ladder_certificate` constructs this grammar inductively from independently checked `10` and `0` sources, and verifies that repeated symbolic pullback gives precisely this guard. `replay_ladder` obtains its decreasing parameter directly from the input and checks the recursive transitions.

### A general seed-lifting closure theorem

Let \(P\) be any fixed parity prefix with positive affine endpoint \(y(a)\). Suppose a checked seed \(a_0\ge2\) satisfies (3) at parameter \(t_0\), and \(P L_{t_0}\) gives a contracting affine map with endpoint below \(a_0\). Then, for every \(t\ge t_0\), the guarded word \(P L_t\) descends below the original input on its cylinder restricted to \(a\ge a_0\).

To prove this, extend the tail endpoint as a rational affine expression:

\[
z_t(a)=\frac{1+(3/4)^t(y(a)-1)}2.
\]

For \(a\ge a_0\), positivity of the prefix slope gives \(y(a)\ge y(a_0)>1\), so \(z_t(a)\le z_{t_0}(a)\). The slope of \(z_{t_0}\) is below one; hence \(z_{t_0}(a_0)<a_0\) implies \(z_{t_0}(a)<a\) for every \(a\ge a_0\). Formula (1) separately proves all parity and source guards. Each resulting cylinder contains arbitrarily large positive integers. The classes for distinct \(t\) are disjoint because their prefix endpoints have different exact valuations of \(y-1\).

`MonotoneLadderFamily` implements this closure and recognizes the parameter from the prefix endpoint, with no search over candidate parameters. It independently reproduces the seed-159 and seed-1819 families:

| Seed | Fixed prefix | Entry | Base tail | Endpoint |
|---|---|---:|---|---:|
| 159 | `11111011111000` | 577 | `(10)^3 0` | 122 |
| 1819 | `110111111111110100111111011100101010110100101101100001` | 5057 | `(10)^3 0` | 1067 |

These unbounded families establish a recursive grammar closure. For a fixed prefix, they do not by themselves establish that arbitrarily many tail calls are needed before the original target is crossed: later calls could merely extend an already successful proof. The next family establishes necessary unbounded work under first-crossing clipping.

## 4. Unbounded necessary repeated transfer

For \(h\ge2\), define

\[
U_h=1^h0(10)^{2h}.
\]

Every compatible positive input has the form \(n=2^ha-1\) with positive odd \(a\). The actual initial phase has \(h\) odd steps and one even step; its endpoint is

\[
y_0=\frac{3^ha-1}{2}.
\]

The following `10` pairs ensure that the even run really is one step. After the first \(h\) tail pairs,

\[
y_h-n=
\frac{(9^h-2\cdot8^h)a+4^{h+1}-3^{h+1}}{2\cdot4^h}>0
\qquad(h\ge6).
\tag{5}
\]

Indeed \((9/8)^6>2\), so both terms in the numerator are positive for every \(h\ge6\). Earlier tail checkpoints are larger, and the intermediate odd step of each pair increases the checkpoint. The initial odd phase and its final even endpoint are also above the original input. Thus none of the first \(h\) tail source calls can close the original target.

The entire word nevertheless descends. Its endpoint is

\[
1+\frac12(27/32)^h(n+1)-\frac32(9/16)^h
<\frac{n+3}{2}\le n,
\]

because \(n\ge2^h-1\ge3\). Hence at most \(2h\) tail calls suffice. For \(h\ge59\), the frozen base selector rejects the class and offers exactly `10` at the tail checkpoints until crossing. Its level-one repeated-transfer proof consequently requires more than \(h\) and at most \(2h\) source calls. This is necessary unbounded work at a single fixed hierarchy level, with clipping at the original target throughout.

## 5. Independent termination of recursive proof construction

Let \(S_0\) be the frozen cycle-three selector with its bounded-search fallback disabled. For \(r\ge1\), the resolver \(S_r(n)\) first inherits a successful result from \(S_{r-1}(n)\). Otherwise it computes one actual phase and clips that finite word at the first value below the original target \(N=n\). If the phase has not closed the target, it enters a drain state at checkpoint \(y\ge N\).

A drain calls \(S_{r-1}(y)\). A coverage gap remains an explicit gap. An accepted source is replayed only along its finite guarded word, clipped at the first value below \(N\). If the target remains open, the new checkpoint satisfies

\[
N\le z<y.
\]

The recursive dependency ranks are

\[
R(r,n)=\omega(2r+1)+n,
\qquad
D(r,N,y)=\omega(2r)+y.
\tag{6}
\]

The following four call edges strictly decrease (6):

| Call dependency | Reason |
|---|---|
| \(R(r,n)\to R(r-1,n)\) | lower hierarchy stage |
| \(R(r,n)\to D(r,n,y)\) | lower stage, regardless of growth in \(y\) |
| \(D(r,N,y)\to R(r-1,y)\) | lower stage |
| \(D(r,N,y)\to D(r,N,z)\), \(N\le z<y\) | lower finite coefficient |

The source and phase calculations are independently finite. The resolver can therefore tolerate arbitrary finite increases and valuation resets within those calculations. Every active dependency has rank below \(\omega^2\). Equivalently, totality follows by ordinary induction on the tier and, within a drain, induction on its checkpoint. This is a rank for proof-construction dependencies, not a one-step Collatz rank.

Interpreter returns are not decreasing call edges. `dependency.check_dependency` explicitly rejects a return from a child resolver to its parent's drain. The executable hierarchy uses a stack and may move back to a larger displayed parent rank on return; this does not create a recursive descent obligation or invalidate the call-tree argument.

## 6. Relative completeness and its precise limitation

**Theorem.** If \(n>1\) has a first-descent witness of \(T\ge1\) shortcut steps, then \(S_T(n)\) certifies it.

Proof is by strong induction on \(T\), simultaneously using monotone inheritance of successful selector results. Even starts are already handled by \(S_0\). If inheritance succeeds there is nothing further to prove. Otherwise the initial actual phase consumes at least one step. If that finite phase reaches or passes the known first-crossing position, clipping closes the target immediately.

If the phase ends earlier, its checkpoint \(y\ge n\) lies on the same deterministic orbit and has a first-descent witness of at most the remaining \(T-1\) steps: the known eventual value below \(n\) is also below \(y\). Induction supplies a source at tier \(T-1\). If the source word spans the known crossing, clipping closes the target even if the source would later rise again. If the source word ends earlier, its endpoint is a smaller checkpoint still at least \(n\), with a strictly shorter remaining segment of the known witness. The same induction applies again. The independently established totality of the drain rules out an unfinished recursive construction, and the known witness rules out a lower-tier coverage gap along this finite segment. Thus the resolver succeeds.

Soundness gives the converse pointwise inclusion. Therefore

\[
\bigcup_{r\ge0}A_r
=\{n>1:\exists T\ge1,\ C^T(n)<n\}.
\tag{7}
\]

Equation (7) is the **pointwise first-descent domain**, not automatically the set of inputs whose full orbit reaches 1. A first descent for one input can end at a smaller input whose later behavior is not supplied by that single proof. Universal first descent for all inputs would, by strong induction on the input, imply Collatz termination. That universal coverage statement is not established here. Searching tiers until a certificate appears is also not independently total on all positive inputs merely because each individual tier is total.

## 7. Strict separation of every finite tier

For \(t\ge0\) and \(h\ge\max(59,t)\), set

\[
W_{t,h}=(110)^t1^h0(10)^{2h}.
\tag{8}
\]

Every positive input in its unique parity cylinder belongs to

\[
A_{t+1}\setminus A_t.
\tag{9}
\]

This is a theorem about the precise frozen base grammar and the repeated-transfer hierarchy. Adding new patterns to the base can invalidate the stated minimum tiers. It is not a lower bound on all conceivable proof methods or all ordinal rankings.

### Original-target descent for the whole class

The block \(P=110\) has action \(F_P(x)=(9x+5)/8\), or \(F_P(x)+5=(9/8)(x+5)\). Hence after \(P^t\) the checkpoint is \((9/8)^t(n+5)-5\). Composing the remaining word gives

\[
z=\alpha(n+5)+1-
\left[2(3/2)^h+\frac32\right](3/4)^{2h},
\qquad
\alpha=\frac12(9/8)^t(27/32)^h<\frac12.
\tag{10}
\]

The inequality follows from

\[
(9/8)^t(27/32)^h=(243/256)^t(27/32)^{h-t}<1.
\]

Compatible inputs have \(n\ge7\): for \(t=0\) they begin with at least 59 odd steps; for \(t>0\) they begin with `1101`, giving \(n\equiv11\pmod {16}\). Thus \(z<(n+7)/2\le n\). The source compiler independently constructs the full guarded certificate in `compile_nested_ladder`, and agrees with the direct family constructor.

### Why the frozen base rejects these classes

This check includes direct candidates and the frozen selector's one-phase transfer into direct candidates; it cannot be replaced by testing only one advertised base family.

All actual initial phases in the leading \(P^t\) have two odd steps and one even step, with next child prefix either `1101` or a long run of ones. The long final odd phase also has exactly one even step. The direct old odd-run families require a longer even run. The interrupted odd/even/odd family and the two pullback patterns mismatch either the next child's initial `11` or, for the long odd phase, the single-zero alternating tail. A one-even alternative there has expanding composite slope and cannot be an accepted descent certificate.

The old pumped-seed candidate has parameter determined by \(v_2(n+5)=3t+2\) when \(t>0\). Its fixed seed tail begins with five ones followed by zero, whereas the tail in (8) has at least 59 initial ones. For \(t=0\), \(v_2(n+5)=2\) provides no positive pumped parameter. The finite seed-27 suffix bank has odd-start words of length at most 58 ending in `00`; the first 58 bits of (8) have no `00`, so none applies. The one-bit even suffix is excluded at these odd checkpoints.

After one initial \(P\), the child is another class of the same form, so its direct candidates also fail. After the long odd phase, the child begins with at least \(2h\) alternating `10` pairs. Its only direct candidate is the standard source `10`; the composite \(1^h0\,10\) still expands for \(h\ge59\). Thus the base selector's one-phase mechanism fails as well.

### Rejection and success induction

Each leading \(P\) phase expands: its endpoint is above its start, and its two odd intermediate steps are also above its start. The same holds for the \(1^h0\) phase. No initial phase can cross any earlier original target.

For rejection, use induction on the tier. Inheritance at tier \(r\le t\) fails by the induction hypothesis, and the first phase calls \(S_{r-1}\) on the child class \(W_{t-1,h}\). Since \(r-1\le t-1\), that child is still a gap. This proves failure at all tiers up through \(t\).

For success, retain the stronger induction invariant that the returned successful word is a prefix of (8) and first crosses its own target at a `10` pair endpoint. The case \(t=0\) is the level-one proof from Section 4. For \(t>0\), the first phase calls \(S_t\) on the child class, which succeeds by induction. If its endpoint is already below the parent's original target, clipping closes the parent. Otherwise the endpoint has at least one displayed `10` pair remaining: the full endpoint (10) lies below the parent. It is consequently 1 modulo 4, and the inherited base source is exactly `10`. Repeating this source closes the parent by (10), preserving the prefix invariant. This proves (9).

Every finite parity cylinder has positive representatives, so (9) gives an actual separating class for every \(t\). No fixed finite tier is universally covering. The theorem does not imply that a positive input is outside every tier; in fact the displayed separating classes have explicit first descent and hence lie in the union (7).

## 8. Verification and remaining boundary

Seven test groups check exact pullbacks against direct iteration for all 31 binary words of lengths zero through four, four endpoint guards, and inputs 1 through 80; source lower-bound preservation; original-target and clipping failures; recursive ladders through parameter 20; seed lifts; typed call dependencies; and independent nested-family certificates including \(t=h=60\). These are meaningful finite regression checks for the implementations. The quantified results above rest on the displayed proofs, not extrapolation from the tests.

`experiments.py` writes exact witness data to `results.json`, including original-target negative controls, guard precision, growing required work, and nested separation classes. The hierarchy's own tests additionally check finite-witness relative completeness and deep stack execution. These Python implementations and mathematical arguments are not claims of a fully kernel-checked internal ordinal development.

The remaining global question is now sharper. Arbitrary resets and recursive proof construction have a well-founded dependency; source guards and the original target are maintained; all finite levels are explicitly incomplete; and the union is relatively complete for first descent. What is still missing is an independently established coverage theorem for all positive inputs, or an independently total input-dependent bound on the hierarchy level that suffices. Unboundedly increasing the tier without such a theorem merely searches for the original first-descent property.
