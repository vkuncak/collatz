# Counting and ranks: proofs and finite controls

The full proofs are in research_report/sections/background_density.tex
and background_termination.tex.

## First descent

For a parity word of length k with s ones, the affine offset satisfies
0 <= beta <= 3^k - 2^k. If s <= 3k/5, then 3^s < 2^k. Every realizing
positive integer n >= 3^k therefore satisfies C^k(n) < n.

Across the complete set of 2^k parity residues, the odd count has mean
k/2 and variance k/4. The elementary second-moment inequality bounds
the fraction with s > 3k/5 by 25/k. Thus at most
3^k + 25X/k + 2^k starts up to X have no descent by time k.
First hold k fixed and take X to infinity; then take k to infinity.
This gives the classical density-one first-descent conclusion.

This is a coarse elementary exposition, not an improvement on published
stopping-time estimates. It says nothing by itself about every member of
a specified zero-density family. The diagonal horizon 4(2*3^r+1) also
cannot be inferred from uniform parity counts at a fixed precision.

Primary sources inspected: Terras 1976, publisher archive PDF
https://matwbn.icm.edu.pl/ksiazki/aa/aa30/aa3034.pdf;
Everett 1977, publisher abstract and metadata
https://doi.org/10.1016/0001-8708(77)90087-1;
Terras 1979, publisher metadata
https://doi.org/10.4064/aa-35-1-101-102.
The 1979 full PDF was inaccessible through the web reader.
Tao's published Theorem 1.3 was inspected at
https://doi.org/10.1017/fmp.2022.8.
Only its precise statement is used; its deep proof is not reproduced.

## Reset ranks

Lexicographic order on (a,b) is well founded even if a decrease resets
b arbitrarily. The full relation admits ordinal rank omega*a+b and
cannot have a natural rank: (1,0) has descendants (0,j) of arbitrarily
large finite chain length.

On the restricted carrier 0<=b<=f(a), the natural rank
sum_{i<a}(f(i)+1)+b strictly decreases whenever a decreases, or a is
unchanged and b decreases. No monotonicity of f is needed.

The rank is a property of a specified call relation. It is not a
coverage theorem and is not a claim about the proof-theoretic strength
of Collatz. Standard order-theoretic terminology is attributed to
Jech's Set Theory (2003); the needed arguments are proved in full.

## Validation boundary

verify_counting_ranks.py checks the finite affine and counting
interfaces through length 12 and selected nonmonotone reset bounds.
The general claims rest on the written proofs. The independent review
of both chapters found no mathematical correction necessary.

## Polynomial positivity interface

The termination chapter also proves the direct implication from an exact
sum-of-squares identity for R(x)-R(T(x))-epsilon on a polynomial guard
domain to a uniform decrement. When the same R and positive decrement
work on every enabled branch, boundedness below proves termination.
No completeness claim for this restricted certificate form is made.
The references are Parrilo 2003 (publisher abstract and metadata inspected)
and Chatterjee–Fu–Goharshady 2016 (author arXiv abstract inspected); these
identify search methods and their separate probabilistic setting. No deep
Positivstellensatz theorem or algorithmic guarantee is imported.
https://doi.org/10.1007/s10107-003-0387-5
https://arxiv.org/abs/1604.07169
