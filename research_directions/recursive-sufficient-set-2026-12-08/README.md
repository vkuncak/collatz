# Recursive sufficient-set families and exact remaining inputs

Date: 8 December 2026. This continuation starts from the verified
[PR #42](https://github.com/vkuncak/collatz/pull/42) report head
`77fb8e8bf4b5afd451cbbc730577e7c3199c565e`.
The current 484-page report belongs to that preceding checkpoint;
the new results here have separate ordinary proofs and verification.

## A smaller ancestor despite a long initial ascent

The [arithmetic theorem](arithmetic/RECURSIVE_PREFIX_FAMILIES.md)
constructs selected smaller-source families in every neighborhood
`x=20 modulo 3^N`, for every `N>=3`. All sources and their smaller
ancestors belong to `S={x>0:x=20 modulo 27}`. The inverse prefix
has `k=N−3` odd inversions and length `D<=2+13k`. Its endpoint is

\[
P_N(20+3^N s)=27(U_N+2^D s)-1.
\]

If `r>=max(3,2D−3k)` and

\[
U_N+2^D s=3^{r-2}w,\qquad 2^r w\equiv7\pmod9,
\]

then `P_N O^r` gives an actual smaller ancestor
`y=3*2^r*w−1`, with `T^(D+r)(y)=x`. Positivity, all inverse
guards, same-set membership and strict size are proved separately.
Choosing `r=4+23k` gives length at most `6+36k` on its selected
progression. This is not a length bound for a certificate of every
source in the neighborhood.

Every selected ternary class intersects any prescribed finite binary
parity word by CRT. In particular, for `N>=13`, it enters the earlier
common remainder with prefix `(111100)^h0000011`. For `h>=15`, those
sources stay above their own start through time `6h+7` yet have a
smaller-S ancestor meeting at the original input. The direct ancestor
word can be fixed while h grows; the sources vary with h. Moving the
meeting point to `F^h(x)` adds `6h` steps to the ancestor's arm.

## What varying N does and does not cover

The [separate global analysis](global/EXACT_SOURCE_COVERAGE.md) makes the individual-source question
exact. For `x>20` in S, let `M=v_3(x−20)`. The entire constructor,
allowing every N and every eligible r, reduces to one test at the
deepest prefix `N=M`. Earlier successful prefixes give the same
complete inverse word after consecutive odd inversions are combined.
Different N classes must not be counted as disjoint.

The construction misses the entire exact annulus

\[
v_3(x-20)=17.
\]

That annulus intersects `(111100)^h0000011` at every h, so an
explicit common remainder survives even the full all-N constructor.
This is a limitation of this specified recursion. It does not exclude
other prefixes, forward reductions, two-arm mergers or eventual descent.

There is also a structural reason to retain general mergers. A complete
scheme using only smaller direct ancestors and finitely many convergent
base inputs would put all of S into those bases' finite forward orbits,
which is impossible. Direct-ancestor families can therefore contribute
to the intended proof, while a complete finite-base system must also
use forward paths or genuine two-arm mergers.

The [next source task](NEXT_SOURCE_STEP.md) therefore asks for a rule
on these particular remaining sources with a genuine forward part or
a well-founded reduction of the obligations. Existence of a reducible
subclass in every neighborhood does not prove that every input reduces.
Universal smaller-S merger coverage and Collatz remain open.

## Provenance and verification

The [provenance record](PROVENANCE.md) separates the earlier candidate,
its new full proof, co-developer reconstruction controls and independent
review of the global source analysis. The [review record](REVIEW.md)
and aggregate receipt retain the exact verification counts and scope.
Ordinary proofs establish the uniform statements; finite controls test
identities, guards, whole progressions and negative examples.

Run the completed component from the repository root with:

```sh
python research_directions/recursive-sufficient-set-2026-12-08/validate.py
```

No historical research suite or Lean replay, current-report inclusion,
external peer review or complete Collatz proof is asserted by this
mathematical component.
