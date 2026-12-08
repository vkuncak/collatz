# Lead review of the fixed odd source-divisor disposition

Reviewer: lead/integration; the reviewed note was authored by the
strategy worker. Date: 8 December 2026.

**Accepted with the stated scope.** This is an independent ordinary
proof review, with no new finite-control count or nonbase source
materialization.

The lead checked the following steps directly.

1. `L_j=162 A^j+1` and `z_j=(27 C^(A^j)+13)/128` follow from
   `A=3^(2^54)` and `C=3^162`. The valuations `v2(A-1)=56`,
   `v2(C-1)=3`, and `v2(C^(A-1)-1)=59` give the odd integer
   `D=3^165*(C^(A-1)-1)/2^59`, with `v3(D)=165`.
2. The geometric sum with `h_j=(A^j-1)/(A-1)` gives the exact source
   difference. The transport formula inverts only two modulo D; it
   never incorrectly inverts three. Compatible extra moduli combine
   by their least common multiple, retaining common factors.
3. For j>=2, `D<2^(2L_1)` and `L_j>4L_1`. Since L_j is odd, the
   resulting power lower bound is `2^((L_j+1)/2)`. The induction from
   odd L=163 proving `2^((L+1)/2)>L^2+1` has positive increment
   `L^2-4L-3`.
4. An open interval of width V has at least `ceil(V/D)-1` integers
   in each residue class. The strict `V/D>L_j^2+1` bound therefore
   gives more than `L_j^2` representatives. The cited inherited strip
   formula was checked in its actual source file.
5. These are representatives in a relaxation, not actual states or
   common-word realizations. The proof assumes width at least `2^L_j`
   and j>=2. It does not apply the capacity conclusion to narrower
   endpoint intervals, to j=1, or to all possible growing-modulus
   source arguments. It yields no occupation upper bound.

The review requested an exact inherited strip citation and precise
least-common-multiple wording. Both were resolved before the final
input hashes were recorded. The separate ternary identity is attributed
to earlier work, not presented as a new result.
