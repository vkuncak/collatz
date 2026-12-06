# Cycle 8: exact call heights, with and without a quantitative reset bound

## Completed result

The same internal call carrier now has two completely checked intrinsic
rank calculations:

| Dependency relation | Exact intrinsic rank | Exact height |
|---|---|---|
| Unchanged Cycle 6 relation, permitting every positive setup reset | `R(r,n) = omega*r`; `D(r+1,N,y) = omega*r+y` | `omega^2` |
| New subrelation adding only `y<=N*N` to setup | `R(0,n)=0`; `R(r+1,n)=n^(2^(r+1))+2*r+1`; `D(r+1,N,y)=y^(2^r)+2*r` | `omega` |

These are equalities with the pinned Chapter 2 `wellFoundedRank` and
`wellFoundedHeight`, not merely convenient decreasing measures. Both
displayed maps are proved pointwise minimal among every ordinal-valued
strict ranking of their respective relations. The unbounded relation
has no strict ranking into the internal naturals, or into any ordinal
below `omega^2`. The bounded relation has an explicit rank graph into
the internal `omega`.

**The ordinal distinction is caused by the setup abstraction.** The
unbounded relation erases all quantitative information linking a reset
to its input. Retaining the simple bound `y<=N*N` changes its exact
intrinsic height from `omega^2` to `omega`. Neither result establishes
a proof-theoretic lower bound for Collatz or the necessity of large
ordinals for the concrete algorithm.

All five new modules compiled and passed their full pinned replay and
audits. The contribution contains **65 public declarations: 58 theorems
and 7 definitions**. All 65 roots passed the representation audit; the
only reported kernel axioms are `propext`, `Classical.choice`, and
`Quot.sound`, under the explicit ambient hypothesis
`[ConLeche.SetTheory V]`. All 98 recorded hashes from formal cycles 1–7
were preserved.

## 1. The precise carrier and edge rules

The carrier is exactly the existing Cycle 6 `callCarrier`:

- `R(r,n)` has an internal finite level `r>=0` and positive `n`.
- `D(r,N,y)` has a positive finite level `r`, a positive anchor `N`,
  and a positive current value `y`.

The anchor is stored in each drain state. The full Cycle 6 relation
does **not** impose `N<=y` or `N<=z` on a continuation. This is a
deliberate overapproximation that must be kept distinct from an
anchor-clipped model.

An edge below is written parent to child; the Lean predicate takes the
child argument first.

| Rule | Edge | Conditions |
|---|---|---|
| Inheritance | `R(r+1,n) -> R(r,n)` | `r>=0`, `n>0` |
| Setup | `R(r,N) -> D(r,N,y)` | `r>0`, `N>0`, `y>0` |
| Source | `D(r+1,N,y) -> R(r,y)` | `r>=0`, `N>0`, `y>0` |
| Continuation | `D(r,N,y) -> D(r,N,z)` | `r>0`, `N>0`, `0<z<y` |

`BoundedCallDependency` copies these same typed schemes and adds
`y<=N*N` to the setup row only. Its inclusion in the original
`CallDependency` is proved. The original definition and all Cycle 6
files are unchanged.

These are relations on recursive call dependencies. An interpreter's
return to its caller is not one of their edges, and the ranks are not
claimed to decrease on every small-step machine event.

## 2. Sharp rank of the unbounded relation

The sharp map is

\[
\rho_\infty(R(r,n))=\omega r,
\qquad
\rho_\infty(D(r+1,N,y))=\omega r+y.
\tag{1}
\]

In the Lean implementation, the predecessor of a positive finite level
is `sUnion level`. The already-proved identity
`sUnion (vsucc r)=r` supplies the successor notation in (1). No external
integer subtraction or host `Nat` is used.

`CollatzSharpCallRanks.lean` defines `sharpCallRank`, proves (1), proves
that every value is below the internal `omega*omega`, and constructs
the actual internal function graph

\[
\operatorname{sharpCallRankGraph}:\operatorname{callCarrier}\longrightarrow\omega^2.
\]

Every edge decreases strictly:

- Inheritance lowers the coefficient of `omega`.
- A setup child has rank `omega*r+y < omega*(r+1)`, for every finite
  positive reset value `y`.
- A source child has rank `omega*r < omega*r+y` because `y>0`.
- A continuation lowers the finite current coordinate.

This improves the earlier sufficient rank using coefficients `2*r`
and `2*r+1`. The target remains `omega^2`, but the new values are exact.

## 3. Why the sharp rank is intrinsic

The key theorem `sharpCallRank_least_bound` proves that (1) is the least
ordinal strictly exceeding every child value at each state. Its proof
exposes where the limit ordinal enters.

### Drains

At `D(r+1,N,1)`, the source `R(r,1)` has rank `omega*r`. Its successor
is `omega*r+1`, the claimed drain rank.

At a larger finite current `y=j+1`, the continuation to
`D(r+1,N,j)` exists and has rank `omega*r+j`. Its successor is
`omega*r+y`. Thus a maximum predecessor rank determines every drain
rank. Other children are already known to have smaller ranks.

### Resolves

`R(0,n)` has rank zero. For `R(r+1,N)`, setup permits all children
`D(r+1,N,y)` with positive finite `y`. Their ranks are cofinal in
`omega*r+omega`, so

\[
\sup_{y>0}\bigl(\rho_\infty(D(r+1,N,y))+1\bigr)
=\omega r+\omega=\omega(r+1).
\]

Any ordinal bounding all child ranks strictly must therefore contain
the proposed resolve rank. The Lean proof uses the internal limit
equation for ordinal addition and the successor reset `y=j+1` for
each internal finite index `j`.

### Minimality and identification

`sharpCallRank_pointwise_minimal` proves by well-founded induction that
every ordinal-valued map `F` strictly decreasing along the full relation
satisfies

\[
\rho_\infty(s)\le F(s)
\quad\text{for every state }s.
\]

No fixed ordinal codomain is assumed in that pointwise theorem. A
separate general theorem, `wellFoundedRank_bounded_by_ranking`, proves
the usual intrinsic rank is bounded by every strict ordinal ranking.
Combining the two inequalities gives

\[
\operatorname{wellFoundedRank}(\operatorname{CallDependency})(s)
=\rho_\infty(s).
\]

The equality of the complete internal function graphs and the full
`IsRankFunction` successor-supremum specification are then established.
The proof uses the independently checked well-foundedness from Cycle 6;
it does not assume that any Collatz input eventually descends.

## 4. Exact height and the least possible ordinal target

Every ordinal below `omega^2` has the form `omega*r+y` with internal
finite `r,y`. If `y=0`, it is the rank of `R(r,1)`. If `y>0`, it is
the rank of `D(r+1,1,y)`. Consequently

\[
\operatorname{ran}(\operatorname{sharpCallRankGraph})=\omega^2.
\]

The pinned definition of intrinsic height is this ordinal rank range.
The module additionally proves the equivalent successor-supremum
statement

\[
\sup_s(\rho_\infty(s)+1)=\omega^2.
\]

Theorem `callDependency_minimal_ordinal_target` states that, for any
ordinal `alpha` and any internal function graph from `callCarrier` to
`alpha` strictly decreasing on the full relation,

\[
\omega^2\le\alpha.
\]

`callDependency_no_smaller_ordinal_target` and
`callDependency_no_natural_ranking` record the impossibility results
explicitly. Thus `omega^2` is the least possible **ordinal codomain for
this entire unbounded abstract relation**.

There is no contradiction with finite individual executions. Already
`R(1,N)` can choose arbitrary positive `y`, yielding finite countdowns
of unbounded length. The infinite collection of possible reset children
forces rank `omega` at that resolve state. This argument depends on
including every such reset as an abstract edge.

## 5. A squared-input setup bound gives an exact natural rank

For the new relation with setup guard `y<=N*N`, define

\[
\begin{aligned}
\rho_2(R(0,n))&=0,\\
\rho_2(R(r+1,n))&=n^{2^{r+1}}+2r+1,\\
\rho_2(D(r+1,N,y))&=y^{2^r}+2r.
\end{aligned}
\tag{2}
\]

For a positive resolve level `r`, the equivalent ordinary arithmetic
form is `n^(2^r)+2*r-1`. The Lean definitions use the successor version
(2), which requires no subtraction.

`CollatzBoundedCallRanks.lean` checks the finite arithmetic needed by
(2), including strict increase of a positive finite power in its
positive base and

\[
(n^2)^{2^r}=n^{2^{r+1}}.
\]

All values belong to the internal `omega`. The setup comparison is
particularly direct:

\[
\begin{aligned}
\rho_2(D(r+1,N,y))
&=y^{2^r}+2r\\
&\le(N^2)^{2^r}+2r\\
&=N^{2^{r+1}}+2r\\
&<\rho_2(R(r+1,N)).
\end{aligned}
\]

Source and continuation edges decrease. For a positive source level,
the source child is exactly one below its drain parent. At source level
zero, `R(0,y)=0<D(1,N,y)=y`. A continuation strictly decreases the
positive base of a positive finite power. Inheritance can be bounded
through the source and setup comparisons at current value `n`, because
`n<=n*n` for positive internal `n`.

This constructs an internal total rank graph

\[
\operatorname{boundedCallRankGraph}:\operatorname{callCarrier}\longrightarrow\omega
\]

and proves `BoundedCallDependency` well-founded. The function is given
by finite arithmetic on the level and current value; it is not defined
using the runtime or an unproved orbit event.

## 6. Exactness and height of the bounded relation

The bounded natural map also satisfies the least-child-bound property.
Every nonzero value is attained as the successor of an actual child
value:

- At `R(r+1,N)`, the permitted maximum setup reset `y=N*N` has rank
  exactly one less than the parent.
- At `D(r+1,N,y)` with `r>0`, the source `R(r,y)` has rank exactly
  one less than the parent.
- At `D(1,N,1)`, the source rank is zero. At `D(1,N,y)` with `y>1`,
  the unit countdown continuation has rank exactly `y-1`.

`CollatzBoundedCallHeight.lean` uses these facts and the already-checked
strict decrease to prove pointwise minimality and identify (2) with
the actual Chapter 2 intrinsic rank. The public exact-value theorems
state all three lines of (2) for `wellFoundedRank` itself.

Every finite rank is attained: zero at `R(0,1)`, and each positive
finite `k` at `D(1,1,k)`. Hence

\[
\boxed{\operatorname{wellFoundedHeight}(\operatorname{BoundedCallDependency})=\omega.}
\]

The ranks can be extremely large finite integers as the level grows.
Their magnitude does not change their ordinal type. This exact
calculation belongs to the bounded structural relation; removing edges
to model a deterministic implementation may lower individual intrinsic
ranks further.

## 7. Scope for Collatz and the ordinal research plan

The two formal theorems isolate a material modeling choice. The full
reset abstraction requires `omega^2`, while an explicit finite reset
bound admits an exact natural rank. Thus the earlier `omega^2` call
target cannot itself establish a need for transfinite intrinsic ranks
in the concrete hierarchy.

The separate arithmetic work proves that actual maximal odd/even
phases satisfy an input-squared endpoint bound on the relevant positive
inputs. That Collatz-specific endpoint theorem is not formalized in
these five modules. Nor is the concrete Python interpreter proved to
refine `BoundedCallDependency`. The formally established conditional
bridge is precise: **any call relation whose edges satisfy these typed
schemes and the setup bound inherits the displayed natural ranking**.

This result does not address whether the partial selector succeeds on
all positive inputs. An independently terminating selector can return
a coverage gap. Both rank calculations are compatible with that
behavior, and neither supplies the missing universal coverage proof.

The anchor-clipped arbitrary-reset model is also distinct. Restricting
drain states and continuations to `N<=y` and `N<=z<y` changes the finite
drain part to `y-N+1`; arbitrary setup values still give height
`omega^2`. That comparison is a mathematical scope observation, not a
theorem in this formal package. The package proves the exact formulas
only for the two explicitly defined relations above.

No theorem claims a rank on return events, an exact rank of the
concrete deterministic interpreter, an ordinal proof-theoretic lower
bound, or universal Collatz termination.

## 8. Verification and reproducibility

The pinned upstream checkout is
<https://github.com/vkuncak/jech-formal> at revision
`d1e620e5f5ba43c73579f1689542a2fde6886944`. The full replay uses Lean
4.36.0, no Mathlib, no new axioms, no omitted proof terms, and warnings
as errors. It rebuilds these seven earlier dependencies into the new
directory:

- `CollatzFirstDescent`, `CollatzArithmetic`, `CollatzCalibration`;
- `CollatzBasinRank`, `CollatzCheckpoints`;
- `CollatzCallRanks`, `CollatzTypedCalls`.

It then compiles the five new modules in order:

1. `CollatzSharpCallRanks.lean`;
2. `CollatzCallRankMinimality.lean`;
3. `CollatzCallHeight.lean`;
4. `CollatzBoundedCallRanks.lean`;
5. `CollatzBoundedCallHeight.lean`.

`CollatzCycle8Audit.lean` prints the kernel axioms and performs the
representation audit for every one of the 65 public declarations. The
audit excludes `Nat`, `Int`, `Rat`, `List`, `Fin`, `Quotient`, and
`ConLeche.SetTheory.vnat`, following the upstream auditor's documented
bootstrap cuts. This is an audit of the stated internal representation
discipline, not a separate consistency or conservativity proof of the
foundations.

Reproduce from the project parent with:

```sh
bash collatz_ordinal/formal_cycle8/build.sh
```

The script checks the upstream revision, runs its normal build, compiles
all dependencies and new modules into `formal_cycle8`, runs the complete
audit, and checks all prior receipts. The new verification receipt
contains 22 source/build/audit hashes and the seven earlier source
hashes. All 98 hashes recorded by the previous seven receipts match.

`deliverable_files.json` lists the complete contribution: source,
scripts, report, receipt, version records, and build/audit logs. The
toolchain, upstream checkout, and generated `.olean` objects are
excluded. No earlier audited source or receipt was modified.
