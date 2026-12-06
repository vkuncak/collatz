# Cycle 6: an internal rank graph below omega squared for typed calls

## Completed result

The hierarchy's call-dependency order is now formalized inside the Jech
set universe. The development constructs an internal carrier of typed
invocations, an internal total rank graph into omega squared, and an
internal dependency graph containing all four structural call schemes.
It proves that dependency graph well-founded.

The ranks are

\[
\boxed{
\begin{aligned}
\rho(R(r,n))&=\omega(2r+1)+n,\\
\rho(D(r,N,y))&=\omega(2r)+y.
\end{aligned}}
\]

Every level and numerical field is an internal natural. Resolve calls
permit r=0; drain calls require r>0. Numerical inputs and retained
anchors are positive. All ranks are strictly below the internal ordinal
omega squared.

The order is an independently well-founded structural order. It assumes
no Collatz termination or certificate-coverage premise. It is a rank on
**call dependencies**, including recursive continuations, rather than
on every return event or every small interpreter step.

Both new modules compile. All 40 new public declarations have been
axiom-audited and representation-audited, and the full replay passed.

## 1. Internal invocation representation

The actual set-coded invocations are nested ordered pairs:

\[
\begin{aligned}
R(r,n)&=\langle 1,\langle r,\langle n,n\rangle\rangle\rangle,\\
D(r,N,y)&=\langle 0,\langle r,\langle N,y\rangle\rangle\rangle.
\end{aligned}
\]

The kind bit distinguishes resolve and drain. A resolve invocation's
anchor and current field coincide. A drain carries the original anchor N
separately from its current checkpoint y.

`callEnvelope` is the internal product

\[
2\times\bigl(\omega\times(\omega_{>0}\times\omega_{>0})\bigr).
\]

`CallSpec` specifies the two legal shapes. `callCarrier` is the internal
separation subset containing exactly the states satisfying that
specification. In particular, drain level zero is excluded.

The new membership theorems exhibit each legal resolve or drain invocation
as a member of the carrier. Rank evaluation uses the previously checked
internal ordered-pair projections. No host-language natural, finite-index
type, or list is used for the mathematical call states.

The carrier deliberately allows every positive pair of anchor and current
values. It does not require N<=y for a drain state. This makes the model
a structural overapproximation: the actual interpreter stops a transfer
when y<N, while the larger internal model remains well-founded even if
such unused states and edges are retained.

## 2. The ordinal bound

The generic block rank is

\[
B(s,x)=\omega s+x
\qquad(s,x\in\omega).
\]

`omegaBlockRank_below_next` proves

\[
\omega s+x<\omega(s+1).
\]

The proof uses x<omega and strict monotonicity of ordinal addition in its
right argument, followed by the ordinal multiplication successor law.
Since s+1 is still finite,

\[
\omega(s+1)<\omega\cdot\omega.
\]

Consequently `omegaBlockRank_mem_target` places every block rank in
`callRankTarget`, defined as the internal product omega*omega.
`callRankTarget_eq_omega_squared` identifies that target with internal
`ordinalPower omega two`.

The comparison theorem `omegaBlockRank_stage_lt` proves

\[
a<b\quad\Longrightarrow\quad
\omega a+x<\omega b+y
\]

for all finite x,y. Their sizes are unrestricted. The lower stage
coefficient therefore absorbs an arbitrarily large finite reset.

When the stage is fixed, `omegaBlockRank_current_lt` gives

\[
x<y\quad\Longrightarrow\quad
\omega s+x<\omega s+y.
\]

These are ordinal comparisons expressed as internal membership. The
finite stage coefficients 2r and 2r+1 are formed with internal finite
ordinal arithmetic.

## 3. All four dependency schemes

The dependency relation is oriented child first and parent second.
Its four alternatives are explicit predicates on the internal call
codes:

| Parent invocation | Child invocation | Why the rank decreases |
|---|---|---|
| R(r+1,n) | R(r,n) | The resolve stage falls from 2r+3 to 2r+1 |
| R(r,N), r>0 | D(r,N,y) | The stage falls from 2r+1 to 2r, for arbitrary positive y |
| D(r+1,N,y) | R(r,y) | The stage falls from 2r+2 to 2r+1 |
| D(r,N,y), r>0 | D(r,N,z), 0<z<y | The stage is fixed and the current natural decreases |

The raw strict inequalities are separately checked as
`inherit_call_rank_decreases`, `setup_call_rank_decreases`,
`source_call_rank_decreases`, and
`continuation_call_rank_decreases`.

The setup inequality places no bound on the reset y in terms of N. The
continuation scheme keeps the same anchor N on both sides. The lower-level
source resolve call uses its own input y as its local anchor, while the
outer drain's retained anchor remains stored in the parent invocation.

`callDependency_in_carrier` proves that both endpoints of every dependency
are correctly typed. `callDependency_rank_decreases` proves strict rank
decrease for every case of the full relation.

No arithmetic reachability assertion appears in this structural relation.
Any concrete refinement must separately establish that its source
certificates are sound and its unfinished continuations strictly lower
the current checkpoint. The order remains well-founded when these
additional conditions restrict its edge set.

## 4. Actual internal graphs and well-foundedness

`callRankGraph` is the bounded internal graph of the rank assignment on
`callCarrier`. Its main typing theorem is

```lean
theorem callRankGraph_isFunctionFrom :
  IsFunctionFrom callRankGraph callCarrier callRankTarget
```

The value theorem identifies graph evaluation with the explicit ordinal
rank above. This is a total graph on the entire typed carrier, not an
assumption that a suitable rank exists.

`callDependencyGraph` is an internal subset of the product of the carrier
with itself. `kpair_mem_callDependencyGraph` proves that membership of a
child-parent pair is equivalent to the four-case dependency predicate.

`callDependency_graph_rank_decreases` gives the graph-level inequality

\[
\langle u,v\rangle\in E
\quad\Longrightarrow\quad
\operatorname{value}(\rho,u)\in\operatorname{value}(\rho,v).
\]

The previously checked `internalRanking_wellFounded` theorem then yields
`callDependency_wellFounded`. The equivalent internal graph statement is

```lean
theorem callDependencyGraph_wellFounded :
  IsWellFoundedOn
    (fun child parent => kpair child parent ∈ˢ callDependencyGraph)
    callCarrier
```

This is the upstream set-theoretic well-foundedness predicate: every
nonempty internal subset of the carrier has a minimal member for the
dependency relation. It supports the corresponding internal induction
principle.

## 5. What this establishes for the hierarchy

The mathematical ordinal argument behind the hierarchy's independent
recursive dependencies is now kernel checked. It covers unbounded finite
hierarchy levels and arbitrarily large finite setup resets within one
fixed ordinal target, omega squared.

It is not yet a formal proof that every Python interpreter transition
implements this internal model. That refinement would need an encoding
of actual machine configurations and proof that every recursive
dependency has one of the four listed forms. Local phase calculations,
finite certificate replays, cache handling, and return transitions would
also need an implementation semantics if full executable totality were
to be claimed in Lean.

Returning from a child to a suspended parent can increase the displayed
rank. The theorem does not assign a decreasing rank to returns. Its
intended use is a well-founded recursive definition whose dependencies
decrease, with local computations independently terminating.

The theorem is separate from arithmetic coverage. A total partial
selector may return a gap. Nothing in this call-order proof shows that
gaps are absent or that every starting value has a descending certificate.

## 6. Verification and files

The complete replay script finished with exit code zero.

| Check | Result |
|---|---|
| Pinned upstream commit | `d1e620e5f5ba43c73579f1689542a2fde6886944` |
| Toolchain | Lean 4.36.0 and matching Lake |
| Normal upstream `lake build` | Passed |
| Prior modules rebuilt into this cycle | Five |
| New mathematical modules | Two; both passed with warnings as errors |
| Public declarations axiom-audited | 40: 27 theorems and 13 definitions |
| Representation audit | All 40 new public declarations passed |
| Kernel axioms reported | `propext`, `Classical.choice`, `Quot.sound` |
| Prior recorded source/log hashes | All 65 preserved across cycles 1–5 |

The representation audit excludes `Nat`, `Int`, `Rat`, `List`, `Fin`,
`Quotient`, and `ConLeche.SetTheory.vnat`, while retaining the upstream
auditor's documented bootstrap boundaries. The mathematical objects are
internal sets and ordinals. No mathlib import, new mathematical axiom,
proof placeholder, or host-natural substitute was introduced.

The explicit `[ConLeche.SetTheory V]` hypothesis and inherited universe
and Infinity bootstrap remain in force. The audit records dependency
evidence, not a first-order conservativity theorem.

The replay builds prior dependencies into the cycle-6 directory. It
does not modify earlier source, compiled objects, logs, or receipts. The
new receipt rechecks every hash recorded by the five preceding proof
receipts and records those receipts' hashes.

| File | Purpose |
|---|---|
| `CollatzCallRanks.lean` | Internal omega-squared bound and all four raw rank decreases |
| `CollatzTypedCalls.lean` | Typed invocation carrier, total rank graph, dependency graph, and well-foundedness |
| `CollatzCycle6Audit.lean` | All public declarations' axiom and representation checks |
| `build.sh`, `receipt.py` | Complete replay and evidence checks |
| `verification_receipt.json` | Exact scope, versions, hashes, and preservation of earlier audits |
| Build and audit logs | Executed verification evidence |

Replay with the prior source directories present:

```bash
bash build.sh /absolute/path/to/jech-formal /absolute/path/to/lake /absolute/path/to/collatz_ordinal
```

The manifest includes the sources and verification evidence, excluding
compiled objects, the upstream checkout, and the toolchain.

## Ordinal interpretation and remaining limits

Omega squared is a checked common rank target for this auxiliary call
language. This is not an optimality theorem, an exact intrinsic-height
calculation, or a lower bound on the ordinals required by every possible
Collatz proof. The relation is a structural overapproximation that permits
arbitrary finite resets, rather than the arithmetic orbit relation itself.

There is therefore no conflict with the earlier unconditional result
that the stopped Collatz relation on its terminating basin has intrinsic
height omega. Those theorems concern different relations. This cycle
checks the order used to organize the partial selector's recursive calls;
it does not enlarge the proved basin or settle universal termination.
