# Independent review of the compressed certificate ranking

Reviewed `integration_cycle2/compressed.py`, its tests and `RESULTS.md`,
and the imported state-validation, renewal, arithmetic-certificate, and
mixed-base rewrite implementations. This review covers the optimized version
with **B(a)=S(a,k(a))**.

## Assessment

The natural-valued ranking theorem is sound for the stated machine and
the stated fixed-selector assumptions. I found no blocking mathematical
or implementation defect in that scope.

For legal canonical words, each administrative rewrite preserves the
decoded integer and lowers A by one. An even dynamic rewrite leaves A
unchanged; an odd trailing rewrite adds bit_length(n)-1. Therefore the
stopped, bounded suffix-cost recurrence proves that every permitted
within-block rewrite lowers W=A+S by exactly one. This argument permits
administrative and dynamic rewrites to interleave.

At renewal, the current word is retained and the old remaining count is
zero. Hence, exactly—not merely by an estimate—

    W_new-W_old=S(m,k(m))=B(m).

The checked old certificate ensures 2<=m<a. Consequently

    F(a)-F(m)=sum_{m<=j<a}(B(j)+1)>=B(m)+1,

and N=F+W strictly decreases. Residual administrative work cancels even
when renewal happens before normalization. The optimized theorem needs
no representation-independent entry estimate. The earlier conservative
estimate was nevertheless correct: for interior length L, prefix bit
lengths before position j are at most 2j+1, so A<=L^2; every digit at
least doubles a positive prefix, giving L<=floor(log2(a)).

## Terminal convention and totality

The suffix-cost loop stops at one even if certificate steps remain. Every
legal word decoding to one is LR, so its administrative potential is zero.
The runner stops there and never renews a terminal state. A terminal state's
natural rank need not itself equal zero; only transition decrease is needed.

No global orbit-termination assumption enters S: its loop has the supplied
finite step bound. F evaluates a finite interval of calls to the selector.
Thus independent totality requires the selector to be a **fixed total
function returning either a valid covering certificate or None** at every
integer in that interval, not just at visited covered inputs. This is
explicitly assumed in the report. A callback that diverges, changes its
answers, or returns invalid certificates is outside the theorem's scope.
None is correctly reported as a coverage gap, never as arrival at one.

## Scope

The conclusion concerns this certificate-annotated partial machine, with
strictly decreasing natural anchors, for each fixed total selector. It does
not supply a uniform natural rank for arbitrary alternative annotations,
a rank for unrestricted unannotated Collatz rewriting, an all-strings
transfer, a proof-theoretic bound for Collatz, or a theorem eliminating every
future ordinal approach. The report states these principal restrictions.

Recommended wording for the research consequence: future ordinal work
must **address coverage or justify progress through unresolved obligations**;
merely re-ranking already certified bounded work does not supply coverage.
The theorem does not force one particular architecture for that future proof.

## Executed checks

- All five supplied test methods passed after the optimization.
- All 19,531 legal words of interior length at most six satisfied the
  representation estimate above.
- 29,684 rewrite/remaining-count comparisons, over words of length at most
  five and remaining counts one through four, satisfied exact unit decrease.
- The optimized runner passed 1,562 runs from every mixed word of length at
  most four under both schedules: 32,584 strict natural-rank comparisons and
  4,356 renewals, including 1,867 renewals carrying residual administrative
  work. Outcomes were 594 arrivals at one and 968 explicit coverage gaps.
- A cache/type-validation issue identified during review was corrected by
  using `typed=True`; its added Boolean-argument regression check passed.

These finite checks support the implementation review; the general ranking
argument is the symbolic reasoning above. This review does not extend the
Lean formalization's audited claims. Prior audited sources, logs, and receipt
hashes were left unchanged.

## Supplement: critical review of the revised ordinal research plan

I re-inspected the statements of `ordinaryBasinHeight_eq_omega`,
`basin_rank_eq_hittingTimeGraph`, `basin_height_subset_omega`, and
`checkpoint_transfer_from_ordinal`.

### What the height theorem establishes

In the inherited set-theory universe, the **stopped ordinary relation on
its terminating basin** has canonical rank equal to least hitting time,
and exact height omega. The result uses no universal Collatz hypothesis.
It shows that the intrinsic rank of this specified deterministic relation
does not itself contain transfinite ranks. An expanded branching relation
can have a larger rank because it describes a different process.

This does **not** prove that the basin is all positive integers, supply an
independently computable global decreasing measure, show that larger ordinal
proofs are unnecessary, or bound Collatz's proof-theoretic strength. A
finite-valued canonical rank described using termination need not provide a
usable independent definition or a weak-theory proof of uniform termination.
The ordinary map without the stopping convention is excluded: its cycle
through one prevents well-foundedness.

The independently total natural ranking in `integration_cycle2` is a
different result: it makes the ordinal bookkeeping dispensable for that
particular certificate-annotated partial machine with a fixed selector.
It does not upgrade the basin-rank theorem to global Collatz coverage.

Suggested report wording:

> We have proved that the canonical rank of the stopped ordinary Collatz
> relation on its terminating basin is the least hitting time and that the
> basin has height omega. This calibrates the specified relation; it does
> not prove that the basin exhausts the positive integers. Larger ordinals
> may still be useful for an independently justified construction covering
> unresolved inputs or organizing auxiliary obligations. Their relevance
> must come from that construction, not from the intrinsic rank of already
> terminating Collatz trajectories.

### Exact checkpoint obligations and circularity

The checked transfer theorem assumes an actual ordinal a and a total
internal function graph rho from an internal checkpoint set K into a.
It additionally assumes:

1. For **every positive start**, a finite trajectory reaches one or K.
   Reaching K at zero steps is allowed.
2. For **every checkpoint**, a finite trajectory reaches one or a
   **positive-length** finite trajectory reaches a checkpoint with strictly
   smaller rho-value.

These are existential finite witnesses, not necessarily a uniform bound,
a computable selection procedure, or termination of an implemented search.
The graph-totality premise is mathematical totality; the theorem does not
itself provide an executable rank evaluator from finite input descriptions.
That evaluator remains an additional project design and verification goal.
The abstract theorem also does not require K to consist of positive
integers; that restriction should be supplied by an intended arithmetic
instantiation rather than attributed to its current statement.

To avoid circularity, the application must prove the graph's totality and
both quantified finite-reachability premises without appealing to the same
global termination conclusion. An unbounded search for a next checkpoint
does not establish the second premise unless its individual termination is
separately justified. Well-founded recursion can legitimately establish such
totality when its smaller recursive dependencies are independently verified.

Two useful regression checks expose repackaged assumptions. Taking K={1}
makes coverage the Collatz assertion itself. Taking K to be the already
terminating basin and rho its hitting-time rank leaves coverage equivalent
to the same assertion, since reaching the basin implies reaching one.
Thus the newly proved basin rank cannot discharge the missing coverage
premise merely by substitution.

Suggested report wording:

> The formal checkpoint theorem is a conditional bridge. A proposed
> application must supply a total internal ordinal-valued graph, finite
> coverage for every positive start, and finite progress from every
> checkpoint to one or to a lower-valued checkpoint. No global Collatz
> instance of these premises has been established. The next research step
> is to prove those obligations for unresolved inputs, while keeping the
> rank definition and each finite-progress argument independent of the
> conclusion they are intended to establish.
