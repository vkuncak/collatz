# Independent review of the shared approximation benchmark

**PASS for the finite claims reviewed, 7 December 2026.** No correction to
the shared benchmark is required. The separate control audit completed
11,490 assertions; this comparison completed **6,930 assertions** over all
79 prefix records, six predeclared central cells and ten labelled controls.

## Reviewed versions

The reviewed directory is
`/workspace/scratch/bfca78c554f6/collatz-approximation-round/research_directions/approximation-benchmark/`.

| File | SHA-256 |
| --- | --- |
| `build_benchmark.py` | `c23ed5eb417a8aece94fe98f9dd6445aa5b2c338d6693fdda7aca0a9806ff3c5` |
| `benchmark_records.json` | `c96f9af357b3938215eb5e0339125a88ae8aa3f8d88e2bcc765208e7908e4afe` |
| `benchmark_receipt.json` | `346f61c245b9917c820ddfb091d193cc33e208a0796ef3b72b48e6e2dbf7b855` |

The shared receipt contains 5,599 assertions. These hashes were checked
both before and after the independent comparison. The independent driver
and receipt are `compare_benchmark.py` and
`benchmark_comparison_receipt.json` in this review directory.

```sh
python compare_benchmark.py --benchmark /workspace/scratch/bfca78c554f6/collatz-approximation-round/research_directions/approximation-benchmark
```

No shared checker is imported or executed by the comparison. The entire
shared driver was read, while independent code recomputes the JSON claims.

## Reconstruction: complete minimum certificate versus bounds

For modulus M=2^k and residue r, write
B=floor(sqrt((M−1)/2)). A primitive solution p/q with odd q, q>0 and
max(|p|,q)≤B satisfies p=rq−Mh for an integer h. Its reduced fraction h/q
obeys

\[
\left|\frac rM-\frac hq\right|=
\frac{|p|}{Mq}<\frac1{2q^2}.
\]

The continued-fraction convergent criterion therefore gives an independent
complete search for candidates in this window. For k≤16 the result was
also compared with enumeration of all odd denominators, choosing the
centered numerator residue. This is a different implementation from the
shared driver's truncated Euclidean reconstruction.

Uniqueness itself is elementary: two distinct primitive candidates of
height at most B have nonzero determinant divisible by M, while its
absolute value is at most 2B²<M. Consequently an existing candidate in
the window has the global minimum height. An empty window gives only
the lower bound B+1; a valid explicit rational gives the upper bound.

| Reconstruction coordinate | Certified minima | Bounds only |
| --- | ---: | ---: |
| Numerical source | 38 | 37 |
| Finite parity address | 32 | 43 |

There are 75 actual-prefix records. The named formal nearword has an
actual 16-step initial segment, so four of its five cuts are invalid and
receive no reconstruction claim. All reported upper witnesses satisfy
their complete congruence. No finite reconstruction is labelled as the
infinite address. The field `denominator_three_witness` tests denominators
1 or 3 specifically; it is not a factorization test or a test for arbitrary
powers of three.

## Actualness, coordinate transport and frozen controls

Every prefix endpoint, weighted numerator, terminal odd bit, tree index,
anchor, completion and precision was recomputed. The source and original
target of every residual record were compared with the independently
derived frozen controls. Each phase error identity, reduced denominator,
unfactored cofactor and adjacent primitive determinant agrees exactly.

All ten r=4 certificate margins and losses agree with the pinned short
certificates, including exclusion at p=19 with the suffix and p=32 without
it. The r=5 checkpoint 660 has total 1327, 1328 source bits and J=0, and
still satisfies N≤x<z. The formal checkpoint 17 has total 52 and an even
integer endpoint, so omitting the terminal oddness bit would produce a
false positive. The terminal nearword has denominator 2^587 and only 52
matched source bits out of 640 required.

The six central cells are selected exactly by the declared rule: first,
lower median and last odd nonmultiple of three in the central third at
p=16, suffix depth nine. Their original-target guards, exact backward
suffixes and middle interval inequalities were recomputed. The upper
middle cumulatives were constructed backwards from the terminal total,
independently of the shared closed formula. None is asserted to contain
an actual source-compatible joining word.

## Distinctness and cycle interpretation

All ten labelled controls agree. The four shadow controls have one
completion each; the five reset controls have two. The center-1 positive
cycle has 16 nonzero-defect visits, 17 distinct chronological completions,
one integer state and one labelled state edge. This is consistent and
specifically prevents replacing a distinct-edge hypothesis by a visit
count. The separate center-minus-1 anchor control in `CONTROL_AUDIT.md`
has one completion and is outside positive-center hypotheses.

The shared receipt correctly limits its conclusions to finite controls.
It supplies no uniform source-selection theorem, infinite distinctness
claim, unproved factorization, or global descent result.
