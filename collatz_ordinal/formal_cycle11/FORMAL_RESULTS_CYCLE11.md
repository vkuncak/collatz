# Cycle 11: actual phase clipping retains the original target and natural rank

## 1. Completed result

The internal maximal phase from cycle 10 can now be clipped at its
**least positive crossing of a retained target**. The target N may be
any positive internal natural at most the odd phase input n; it need
not equal n. If the complete phase contains no crossing below N, the
construction retains its full endpoint.

Let h and e be the actual maximal odd and even run lengths, L=h+e the
complete length, y the complete endpoint, k the selected clipped length,
and z=C^k(n) the selected endpoint. The new theorems prove:

- k is positive and k<=L; z is positive and actually reached in k steps.
- No earlier iterate lies below N.
- The selected point lies in the even run: k=h+j for some 1<=j<=e.
- The complete maximal-phase parity guards remain available even when
  the returned prefix is shorter.
- No iterate before the selected endpoint is terminal one, for n>1.
- The endpoint bounds are y<=z<=C^(h+1)(n)<n², for positive odd n>1.
- z<N if and only if y<N. Clipping changes the selected witness, not
  whether the given full phase crosses the retained target.

For the original-target specialization N=n, the clipped setup edge
belongs to the cycle-8 bounded call graph and strictly decreases its
natural rank. A four-scheme call interface with these clipped resets
is internally well founded.

This completes a mathematical clipping bridge, not a concrete Python
refinement. It does not prove that every phase descends, that every
selector returns a certificate, or that Collatz terminates universally.

## 2. Actual behavior inside the odd and even runs

`CollatzPhaseMonotonicity.lean` imports the audited actual-phase
construction from cycle 10. All iteration indices and values are
internal sets in the supplied universe V.

For every positive odd x, `odd_shortcut_increases` proves x<C(x).
Induction along a guarded odd prefix therefore proves

\[
n\le C^i(n)\qquad(0\le i\le h).
\]

If N<=n, no such point can lie below N. In particular a crossing
cannot occur during the odd run or at its even endpoint C^h(n).

For a guarded even prefix, positive even values have strictly smaller
positive halves. A second finite induction proves that every positive
checkpoint is at most the first halving. Another induction proves that
the full even endpoint is at most each earlier even checkpoint. Both
proofs use actual shortcut iterates and their parity guards.

The internal ordinal-addition interval theorem decomposes any time
at most h+e into a time before h or a time h+j with j<=e. The former
case cannot cross N; j=0 cannot cross either. Hence every crossing has
the required positive even-run position. This supplies the inequalities
between the complete endpoint, any crossing, and the first even value.

The same phase guards prove that one is not visited before the full
phase endpoint when n>1. In the odd prefix, values remain at least n;
in the even prefix, intermediate values are even and therefore differ
from one. This ensures the selected finite prefix is compatible with
the stopped-execution convention.

## 3. Constructing the least eligible crossing

`CollatzClippedPhase.lean` defines the bounded internal set

\[
X(n,N)=\{k\le L(n):k>0\text{ and }C^k(n)<N\}.
\]

Its Lean name is `phaseCrossingTimes`. The set is a separation of the
internal successor of L(n), so all its members are finite internal
ordinals. If it is nonempty, the well-order of internal omega supplies
its least element. The total internal-valued definition
`clippedPhaseLength n target` selects this proved least witness with
classical choice, or returns L(n) if there is no least witness.
Under the positive odd input hypotheses, nonemptiness is equivalent
to existence of the least witness, so the fallback means precisely
that the crossing set is empty.

`clippedPhaseEndpoint n target` is the actual shortcut iterate at the
selected length. Its positivity follows from closure of the positive
carrier under shortcut. Leastness proves that no earlier positive time
crosses N. Time zero also cannot cross because N<=n.

No unbounded orbit search or Collatz convergence assumption occurs.
This remains a noncomputable mathematical selection in Lean: the
executable bit-length formula for the first halving that crosses N is
not extracted or refined to these definitions in this package.

## 4. Full guards and the squared-input bound

`clippedPhase_full_guards_retained` returns the complete cycle-10
`MaximalPhaseSpec` together with the selected even-run position. The
full h and e, their maximality, and the full endpoint do not become
shortened or reinterpreted as a result of clipping.

The first even checkpoint v=half(C^h(n)) satisfies the actual identity
2v+1=3^h*a, where n+1=2^h*a. Cycle 10 derives that identity from actual
execution, and cycle 9's finite arithmetic gives v<n². The new
`clippedPhaseEndpoint_lt_square` combines this with z<=v:

```lean
theorem clippedPhaseEndpoint_lt_square {n target : V}
    (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one)
    (ht : Positive target) (htn : target ⊆ˢ n) :
    clippedPhaseEndpoint n target ∈ˢ ordinalMul n n
```

The original target is an explicit argument. It is never replaced by
an intermediate phase value. The special case N=n matches clipping a
resolver's initial phase at the first descent below its own input.

The success equivalence follows because y<=z. Conversely, if y<N,
the full positive phase length itself belongs to X(n,N), so the least
crossing is selected and z<N. The selected endpoint need not be odd;
it can occur strictly inside the maximal even run.

## 5. The clipped setup interface

`clippedPhaseGraph` is an actual internal function graph on the
positive odd inputs greater than one, with value z=clippedPhaseEndpoint(n,n).

`clippedPhase_setup_isBoundedCallDependency` proves

\[
R(r+1,n)\longrightarrow D(r+1,n,z)
\]

in the child-to-parent convention of the dependency relation. The
strict bound z<n² supplies its required weak setup bound. The retained
anchor is n. The natural rank from cycle 8 therefore strictly decreases.

`ClippedPhaseCallDependency` keeps the four familiar schemes:
inheritance, original-target clipped setup, lower-level source lookup,
and strictly decreasing continuation current. Its setup is now fixed
to the mathematically constructed clipped endpoint. The new theorems
prove it is a subrelation of `BoundedCallDependency`, that every edge
decreases `boundedCallRank`, and that it is internally well founded.

Source and continuation choices still overapproximate a concrete
selector. This is not a refinement of its source provenance, returned
certificates, or interpreter return events, and no exact intrinsic
height for the narrower clipped interface is asserted here.

## 6. Replay and audit

From the repository root, run:

```sh
bash collatz_ordinal/formal_cycle11/build.sh \
  /path/to/jech-formal /path/to/lake /path/to/repository/collatz_ordinal
```

The script requires Jech revision
`d1e620e5f5ba43c73579f1689542a2fde6886944`, rebuilds the upstream project,
rebuilds sixteen earlier dependency modules into the new cycle-11
directory, compiles the two new modules with warnings as errors, and
executes both the axiom and representation audits. Earlier source,
logs, and receipts are not overwritten.

The completed Lean 4.36.0 replay passed **39 public declarations:
34 theorems and five definitions**. All 39 public roots are included
in both audits. The only reported kernel axioms are `propext`,
`Classical.choice`, and `Quot.sound`, under the explicit ambient
`[SetTheory V]` hypothesis and the documented upstream bootstrap.

The representation exclusions are `Nat`, `Int`, `Rat`, `List`, `Fin`,
`Quotient`, and `ConLeche.SetTheory.vnat`. This enforces the inherited
internal-representation discipline subject to the auditor's documented
bootstrap cuts; it is not a separate consistency or conservativity proof.

The receipt records 25 new source/build/audit hashes and preserves all
**163 recorded hashes across formal cycles 1–10**. The sources contain
no proof holes, new axioms, unsafe or partial declarations, or Mathlib
imports. The manifest excludes compiled objects, the external toolchain,
and the upstream checkout.

## 7. Remaining work

Separate obligations include refinement of the executable valuation and
bit-length clipping formula, serialized residue/endpoint precision,
concrete certificate and interpreter semantics, and the new even-connector
grammar and its coverage proofs. Universal first descent and universal
selector coverage remain unproved.
