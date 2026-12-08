# Cycle 12 checkpoint: direct post-connector tails and unbounded bridge lengths

Date: 6 December 2026. This checkpoint broadens the independently total
connector grammar, proves new whole classes outside the cycle-11 public
selector, and makes an infinite residual obstruction explicit. The new
coverage and counting results have paper proofs, independent reviews,
and exact executable evidence. No new Lean declarations are claimed.

## 1. An empty second expanding list, with a necessary terminal guard

After the first maximal even connector, the parser may now enter an
alternating tail directly. It still requires a nonempty first expanding
list, permits at most two tails, caps the connector length by the
original input bit length B, and keeps the entire cycle-11 public
selector as fallback.

The complete bound remains K<39B. If v begins the second stage,
the previous proof used v<u_2 before its tail. An empty expanding list
gives v=u_2; the strict tail inequality u_2^3<x_2^4 still proves
v^3<x_2^4, preserving the endpoint and length calculation.

A new guard is essential: a bare tail must start at v>1.
Otherwise formal copies of 10 could repeat the unstopped cycle at 1
arbitrarily often and invalidate the full-word bound. If the connector
prefix is v=(A n+c)/d, the exact original-input condition is

\[
n\ge\left\lfloor\frac{d-c}{A}\right\rfloor+1.
\]

This is combined with the full affine descent cutoff, nonterminal-input
bound, and connector-cap bound. The parser returns immediate connector
success at 1 before trying to measure a new tail.

A regression exposes the issue: input 13,256,071 follows P_3 T_1 0^24
to 1 in 30 steps. Appending a formal T_1000 is excluded at that input
by the new lower bound 13,256,072. The parser retains the valid short
connector proof. A family ending at a maximal connector still needs
its extra odd-endpoint guard bit.

## 2. General direct-tail classes and their exact frozen tiers

Let A=P_5 T_1 0, and consider

\[
\left(\prod_{i=1}^{m}P_{a_i}\right)A T_q,
\qquad a_i\ge2,\quad q\ge1,
\]

with contracting full affine slope and the exact original-target cutoff.
The connector endpoint exceeds the original input, so the new v>1
guard holds automatically. Its next odd run has length one.

A fresh catalog audit proves exact frozen minimum tier

\[
M=m+1.
\]

The decisive marker is A followed by one tail pair:

\[
11111010010.
\]

It occurs in none of the 58 frozen suffix-bank words and in no pumped
seed word; the latter exclusion has a complete periodic/boundary
argument. Every odd bank word ends in 00 and contracts. A bank prefix
of a named word would have to end at its unique 00 block, but the full
prefix through that block expands. The opposite prefix direction is
excluded by the marker. At the bridge child beginning 10010, the only
compatible pure odd/even bank source is 100, whose parent composite
still expands. All remaining base families and both pullbacks are
audited separately. This replaces the older requirement of at least
four final pairs; q>=1 is valid whenever the full word contracts.

For m>=3, tier M>=4 excludes the S_3 fallback. The earlier raw
adaptive parser fails at the even first-tail endpoint, and the
cycle-11 raw parser fails at the odd-run-one connector endpoint.
Thus every member is outside the entire previous public selector.

The compact class P_2^3 A T_3 has

\[
n\equiv7{,}571{,}451\pmod{2^{24}},\qquad n\ge17,
\]

and exact endpoint map

\[
C^{24}(n)=\frac{3^{15}n+40{,}690{,}711}{2^{24}}<n.
\]

Its least member reaches 6,475,573. Every positive member of this
residue class exceeds the cutoff. The greedy parser retains a fourth
maximal tail pair at the least member and reaches 4,856,680 in 26
steps; both certificates are valid. No global minimum-new-input
claim is made.

The uniform subfamily P_2^t A T_(t+2), t>=3, has exact tier t+1,
length 5t+13, and multiplier (6561/8192)(27/32)^t<1.
It supplies arbitrarily high required frozen tiers in the new domain.

## 3. Exact density of the named strict gain

Let S=sum a_i. For m>=1 and S>=2m the number of preliminary lists is

\[
\binom{S-m-1}{m-1}.
\]

The canonical tail is the least q>=1 satisfying

\[
3^{S+6+q}<2^{S+m+9+2q}.
\]

It has the independent finite bound q<=2S+2. Distinct preliminary
lists give disjoint canonical cylinders; longer tails within one list
are nested. Exact-cutoff classes may differ at finitely many small
inputs, which the proof handles separately.

For S>L, the first L bits lie in the preliminary expanding list and
avoid 00. Their cylinder union has density at most
(3/4)^floor(L/2), proving natural-density existence and controlling
the infinite union of cutoff exceptions. A generating-function moment
J_3=1/576 and the inequality 5q>S+6 give an exact infinite-tail bound.

The strict new subset m>=3 has natural density

\[
9.27940813569053382473075217894136205\ldots\times10^{-8}.
\]

The rational enclosure through S=256 has width approximately
1.664e-67. This is a proved subset density, hence a lower bound for
the lower natural density of the full public gain. No full-selector
density or empirical trajectory frequency is asserted.

The P_2-only subfamily has density approximately
6.73181977403992529e-8. Its simpler q=t+2 subunion has density
1/(31*2^23). Both are included in the broad density and must not be
added to it.

## 4. Unbounded admitted connector lengths at fixed tiers

A separate theorem strengthens analysis of classes already accepted
by cycle 11; it is not counted as a cycle-12 public gain.

Put H=2b+3, with b>=1, and A_(H,b)=P_H T_1 0^b. For

\[
P_2^t A_{2b+3,b}P_2^uP_hT_{2h},
\qquad h\ge t+u+b+2,
\]

the bridge multiplier is (9/8)^(b+2)>1. The shifted n+5 calculation
proves uniform final contraction and more than h necessary final
tail pairs. The complete class has exact frozen tier t+u+2,
independent of b. The actual final tail implies n>3^(2h), hence
the required connector cap b<=B holds for all admitted members.

The bank audit handles every possible endpoint inside the one
contiguous multi-zero block. Each corresponding composite prefix
still expands. The four final pairs exclude the opposite prefix
direction; pumped words have separated multi-zero blocks.

This gives unbounded connector lengths and necessary tail work even
at a fixed hierarchy tier. For t+u>=2, the uniform union's density is

\[
\frac{383}{31\cdot255^3\cdot2^{19}}.
\]

It contains the earlier b=1 uniform family and lies in the already
admitted cycle-11 domain. It must not be added to the new direct-tail
gain.

## 5. A precise infinite residual obstruction

The earlier reset family is

\[
n_j=(2^{6j+2}-13)/9.
\]

For j congruent to 6 modulo 32, its first connector has length one
and ends at Y=(3^(6j)-1)/16, with Y congruent to 13 modulo 16.
The newly permitted direct tail has exactly one pair and ends at

\[
X=\frac{3^{6j+1}+13}{64}\equiv2\pmod4.
\]

Both X and X/2 exceed n_j. Its next maximal connector therefore has
length one, yet even that extra connector would not close the original
target. The current grammar rejects after the second insufficient tail.

This is an infinite raw grammar obstruction, not a proof of an
infinite public-selector gap and not evidence of divergence. It
identifies multiple guarded connectors as the next structural task.

## 6. Verification and handoff

The combined replay passes **31 new Python groups**: twelve parser and
compressed-program groups, ten independent arithmetic groups, and nine
density groups, plus three experiment jobs. The parser suite includes
344 generated family/lift checks. Independent review also replayed the
31 groups and checked the frozen bank and symbolic pumped boundaries.

All recorded cycle-11 Python dependencies are preserved. A separate
hash check preserves all 188 recorded artifacts from formal cycles
1–11. There are no new Lean declarations or a new Lean build in cycle 12.
The last full formal replay remains cycle 11.

Cumulative recorded totals: **246 Python groups; 464 audited Lean
declarations, comprising 378 theorems and 86 definitions**.

The next-step [multi-connector length lemma](NEXT_CYCLE13_NOTES.md)
has an independently reviewed paper derivation. It supplies a finite
budget for any supplied number of tails, including terminal connectors.
It has no implemented parser or new coverage/tier theorem in this
checkpoint. Concrete clipping/compiler refinement and universal
coverage remain open.

Evidence:

- [Parser and complete bound](collatz_ordinal/connector_tails/REPORT.md)
- [Arithmetic and exact frozen tiers](collatz_ordinal/connector_tail_arithmetic/RESULTS.md)
- [Exact densities](collatz_ordinal/connector_tail_density/DENSITY.md)
- [Independent review](collatz_ordinal/cycle12_review/INDEPENDENT_REVIEW.md)
- [Combined replay receipt](verification_cycle12/python_receipt.json)
