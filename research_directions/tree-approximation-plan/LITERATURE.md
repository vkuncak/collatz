# Literature interfaces for tree and rational approximation

This note records the published inputs needed by this direction and the exact
questions they leave open. The report already supplies elementary proofs of
parity-cylinder uniqueness and rational separation. Those proofs should be reused;
the analogy with continued fractions is not itself a new approximation theorem.

Throughout, `C` is the shortcut map: `C(x)=x/2` for even `x` and
`C(x)=(3x+1)/2` for odd `x`. For a reduced rational `a/b`, with `b>0`, put
`H(a/b)=max(|a|,b)`.

## 1. Classical coding and continued fractions

[Bernstein and Lagarias, *The 3x+1 Conjugacy Map* (1996)](https://websites.umich.edu/lagarias/doc/bernstein.pdf),
especially the introduction and explicit inverse formula, provides the classical
framework already cited as `bernstein1996`:

\[
Q(x)=\sum_{j\ge0}(C^j(x)\bmod2)2^j,
\qquad Q\circ C=S\circ Q,
\qquad
\Phi\!\left(\sum_i2^{d_i}\right)
=-\sum_i\frac{2^{d_i}}{3^{i+1}}.
\]

Here `Q` and its inverse `Phi` are isometries on the 2-adic integers. A length-`k`
parity prefix therefore determines one residue modulo `2^k`. Rationality of
`Q(x)` is equivalent to eventual periodicity of the orbit. The assertion that
every rational starting state has a rational code remains the Periodicity
Conjecture. For positive integers, eventual periodicity alone still allows an
additional positive cycle; the report's stronger target is `3Q(n)` in the ordinary
integers, equivalently the denominator-three criterion.

[Van der Poorten, *An Introduction to Continued Fractions*](https://homepages.math.uic.edu/~kauffman/VanPoortenIntroCF.pdf),
Sections 1--3, is the existing `poorten1986` source for the comparison. Ordinary
continued fractions use the matrices

\[
\begin{pmatrix}a&1\\1&0\end{pmatrix},\qquad \det=-1,
\]

and their unimodular determinant identity underlies best approximation and the
Euclidean algorithm. The Collatz inverse branches instead have primitive integral
matrices

\[
\begin{pmatrix}2&0\\0&1\end{pmatrix},\qquad
\begin{pmatrix}2&-1\\0&3\end{pmatrix}.
\]

They are affine and have determinants 2 and 6. Symbolic expansions, exact dyadic
precision, and rational periodic completions transfer to this setting; classical
best approximation and Euclidean termination do not follow from that analogy.
In particular, height bounds for a code and for its image under `Phi` are separate
claims.

The existing `conradpadicexpansion` and `lagarias1990cycles` references cover,
respectively, [rational 2-adic digit expansions](https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf)
and [rational Collatz cycles](https://doi.org/10.4064/aa-56-1-33-53). No additional
general survey is needed for these elementary background statements.

## 2. Rational reconstruction: what can actually be certified

[Wang, Guy, and Davenport, *P-adic Reconstruction of Rational Numbers* (1982)](https://www.cecm.sfu.ca/personal/monaganm/teaching/TopicsinCA13/GuyDavenWang.pdf)
is a two-page primary paper; publication metadata is
[ACM SIGSAM Bulletin 16(2), 2--3, DOI 10.1145/1089292.1089293](https://doi.org/10.1145/1089292.1089293).
It proves recovery by extended Euclid of a rational `a/b` from a residue `r`
modulo a positive integer `M`, provided

\[
\gcd(b,M)=1,\qquad a\equiv rb\pmod M,
\qquad |a|,|b|<\sqrt{M/2}.
\]

The rational is unique within these bounds if it exists; some residues have no
such representative. Section 3 identifies the algorithm's Euclidean quotients
with ordinary continued-fraction quotients of `r/M`. This is a direct bridge
between congruence information and continued fractions.

For `M=2^k`, the report's separation lemma already proves the relevant uniqueness
claim. If reduced `a/b` and `c/d` have odd denominators, height at most `H`, and
the same residue, then

\[
2^k\mid ad-bc,\qquad |ad-bc|\le 2H^2.
\]

Under the strict inequality `2H^2<2^k`, the cross-determinant is zero. This proves
uniqueness, not existence of a bounded-height representative. More generally,
bounds `|a|,|c|<=A` and `b,d<=B` give uniqueness when `2AB<2^k`.

A reconstruction experiment must use prefixes of `Q(n)`, rather than reconstruct
the already known integer `n`. Each output should be checked by exact reduction,
oddness of the denominator, the congruence, and the claimed height bound. Finite
success does not certify the unknown infinite code.

There is a useful elementary stability interface. Suppose rational `q_k` agrees
with `Q(n)` modulo `2^k`, and for every sufficiently large `k`,

\[
2H(q_k)H(q_{k+1})<2^k.
\]

Applying the same cross-determinant argument to successive candidates forces
`q_k=q_{k+1}`. Their common value is `Q(n)`, by dyadic convergence. Thus a uniform
bound `H(q_k)<=C 2^{(1/2-epsilon)k}`, with fixed `C` and `epsilon>0`, would suffice.
Success at arbitrarily separated precisions does not supply this consecutive
stability premise. Even stability must be followed by the denominator-three test
to conclude convergence to 1.

## 3. A historical inverse-tree bound calibrates the generator search

[Applegate and Lagarias, *Density Bounds for the 3x+1 Problem. I. Tree-Search Method*](https://websites.umich.edu/lagarias/doc/applegateI.pdf)
was published in *Mathematics of Computation* **64**(209), 411--426 (1995),
[DOI 10.1090/S0025-5718-1995-1270612-0](https://doi.org/10.1090/S0025-5718-1995-1270612-0).
The inspected primary text is the author-hosted preprint dated 15 December 1993;
the [author's publication list](https://websites.umich.edu/lagarias/papers.html)
confirms the publication details and notes that hosted preprints precede editing.

Their equation (1.4) defines

\[
n_k(a)=\#\{n\in\mathbb Z:C^k(n)=a\}.
\]

For fixed `a` not divisible by 3, Theorem 1.1 gives an exponential upper bound
for all sufficiently large `k`. We use the conservative base `lambda=1.359`,
weaker than the inspected theorem's `1.358386`. This is a historical published
benchmark, not a claim about the latest bound or a new tree-counting result.

The conversion to the report's generator is short and exact:

- Its inverse-word count satisfies `F_k(4)=n_k(4)`, in the same shortcut convention.
- Every integer preimage of 4 is positive. Since `4 -> 2 -> 1 -> 2`, a preimage
  at depth `k` first visits 4 at that time and first visits 1 at time `k+2`.
- The report proves that an integral generator output at index `b` has first-hit
  time `h(b)=ceil(log_2 b)`.

Consequently, if `K=ceil(log_2 B)` and `B>=4`, the count of integral outputs at
indices at most `B` obeys

\[
I(B)\le 2+\sum_{k=0}^{K-2}F_k(4).
\]

Absorbing the finitely many early depths into a constant gives
`F_k(4)<=C lambda^k`. Summing the geometric series and using
`lambda^K<=lambda B^{log_2 lambda}` yields

\[
I(B)=O(B^{\delta_{\rm AL}}),\qquad
\delta_{\rm AL}=\log_2(1.359)\approx0.4425454561.
\]

If an exhaustive cutoff `b<=cX^alpha` covered every integer through `X`,
injectivity would require `X<=I(cX^alpha)`. This is impossible for sufficiently
large `X` when

\[
\alpha<1/\delta_{\rm AL}\approx2.2596548811.
\]

This derived calibration has an unspecified constant and uses the published
computer-assisted bound. The report's explicit `3B^delta` estimate from its own
finite certificate should remain available. Neither estimate obstructs all
targeted inversion algorithms or settles whether every positive integer occurs.

## 4. Targeted next literature deliverables

1. **Certified reconstruction interface.** Translate the two-page Wang proof into
   an exact input/output specification for parity-code residues, including all
   denominator, sign, height, and failure conditions. Use the already established
   values `Q(3)=-23/3`, `Q(5)=-13/3`, and `Q(1/5)=-1/7` as controls distinguishing
   reconstruction from the required denominator-three conclusion. State exactly
   which uniform height or stability premise remains unproved for actual sources.

2. **Source-aware tree comparison.** Match the weighted leaf statistics and
   residue classes in Applegate--Lagarias Sections 2--3 to the report's `F_k`,
   first-hit levels, and full source filter. The deliverable is a correspondence
   table and one proved transfer, or an explicit statement of the missing
   conditioning hypothesis. An aggregate count cannot exclude the particular
   bad word selected by a prescribed source without an additional argument.

The first task connects the continued-fraction question to a usable arithmetic
algorithm; the second tests whether classical tree estimates retain information
needed by the present source-specific proof obligation.
