# Next research task: a guarded even connector

Status: an independently reviewed algebraic length lemma and a proposed
grammar. No cycle-11 parser, tier theorem, or new coverage claim has
been implemented or verified. Preserve all completed cycle-10 sources.

## Proposed language

Keep the original input n and let B=bit_length(n). Permit at most two
expanding-phase/alternating-tail bursts, as before. After a first tail
that ends even, allow its maximal even run 0^b, with the explicit guard
1<=b<=B. Accept if this connector itself descends below n; otherwise
allow the second burst at its odd endpoint. The zero-connector case
retains the existing two-burst language.

This guard includes the previously excluded even-j reset connectors:
for even j>=2, the first-tail endpoint is (3^(6j)-1)/8, its following
even run has b=v_2(j), and the original input has B=6j-1. The value
after that connector still exceeds the original input. Thus admitting
the connector removes the immediate syntax blocker but does not prove
that those reset inputs become successful.

## Reviewed complete-word length estimate

Let ell count all expanding-phase bits, Q all tail pairs, and b the
connector length. Set A=9/8 and D=4/3. Positive affine offsets and
final descent imply

\[
A^\ell<D^{3Q}2^{3b}.
\]

The exact integer inequalities A^5>D^2 and A^6>2 follow from
3^12>2^19. Squaring the slope bound therefore gives

\[
A^{2\ell}<D^{6Q}2^{6b}<A^{15Q+36b},
\qquad2\ell<15Q+36b.
\]

If x_1 is the first tail endpoint and v=x_1/2^b starts the second
burst, its final endpoint x_2<n satisfies v^3<x_2^4. Consequently

\[
3^{3Q}<x_1^3x_2^3<2^{3b}n^7.
\]

Raising to the fourth power gives 19Q<12b+28B. Since the full length
is K=ell+2Q+b,

\[
K<19Q/2+19b<14B+25b\le39B.
\]

If the connector itself closes the target, 3^Q<x_1<2^b n gives
19Q<12b+12B, hence K<6B+25b<=31B. Thus a 39B budget covers both
successful branches. The ordinary no-connector branches already have
the stronger 6B or 14B bounds.

The arithmetic and rewriting agents independently checked these
inequalities. A complete greedy parser and every exact endpoint guard
still need to be specified, implemented, and reviewed.

## Candidate coverage family, not an established theorem

The prefix P_5 T_1 0 has affine action

\[
(729n+697)/512>n.
\]

It forces a failed first tail ending even and a nonempty connector.
Placing preliminary P_2 phases before it and a sufficiently contracting
P_h T_q tail after it is a candidate source of whole new classes. The
full exact cutoff can prove final descent once a particular word is
chosen. Minimum frozen tier and strict public gain require a fresh proof.

In particular the word now contains 00. The previous simple no-00
exclusion of the frozen suffix bank cannot be reused. Inspect the actual
finite catalog, every direct base family, the pumped seed, and both
pullbacks before asserting a tier separation. A fixed new class is
useful only after the previous adaptive public selector is also excluded.

## Formal next step

Cycle 10 constructs actual internal full maximal phases and their n²
bound. The next focused formal bridge is clipping to the least positive
original-target crossing, while retaining the full maximal-run guards.
Show that odd steps cannot create that crossing and that every selected
even checkpoint is at most the first even checkpoint. Then transfer
the natural setup-rank decrease to the clipped interface.

Concrete Python serialization, compiler, selector, and return refinement
remain separate. No new task should silently assume universal first
descent, universal connector admissibility, or universal coverage.
