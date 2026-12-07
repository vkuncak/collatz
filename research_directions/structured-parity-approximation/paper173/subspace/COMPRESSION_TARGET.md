# A precise sparse-compression target

## Status

The fixed-term compression below is **unproved**. No plausibility claim
is made. The bounds on the natural run-boundary terms are established
by the elementary proof below. The target uses no descent below the
original start; it does not assume avoidance of affine-coefficient
crossing.

Write

\[
L=L_r=2\cdot3^r+1,\qquad N=N_r=2^L-1,\qquad
H_r=(3^{L+2}+c_r)/64,
\]

where \(c_r=29\) for odd \(r\) and \(13\) for even \(r\).
Let \(x_s=C^s(H_r)\), with the shortcut Collatz convention, and let
\(w_r\) be its actual parity sequence.

## Proposed lemma

There exist fixed constants \(D\in\mathbb N\), \(B>0\), a finite
set \(\mathcal A\subset\mathbb Q\), and an index \(r_0\), such
that whenever \(r\ge r_0\) and

\[
x_s\ge N\qquad(0\le s\le4L),
\]

some integer \(t\in[L,2L]\) has an actual prefix \(W=w_r[0:t]\)
whose inverse offset admits

\[
g(W)=\sum_{\nu=1}^{d}a_\nu U_\nu,\qquad d\le D,
\quad a_\nu\in\mathcal A,
\]

\[
U_\nu=2^{u_\nu}3^{v_\nu}>0,\quad u_\nu,v_\nu\in\mathbb Z,
\qquad |u_\nu|+|v_\nu|\le BL,
\qquad U_\nu<2^{3L/4}.
\]

All constants and the coefficient set are independent of \(r\).

## Established bounds for the natural terms

Let \(a(s)\) count the actual odd steps before \(s\), and put
\(M_s=2^s3^{-a(s)}\). Under the avoidance hypothesis, the exact
branch identities give, for \(s\le2L\),

\[
M_s=\frac{H_r}{x_s}
\prod_{\substack{i<s\\w_{r,i}=1}}
\left(1+\frac1{3x_i}\right)
\le\frac{H_r}{N}\exp\left(\frac{2L}{3N}\right).
\]

The established bounds \(H_r<3^{L-1}\), \(N>2^{L-1}\) imply

\[
M_s<(3/2)^{L-1}2^{3/4}<2^{3L/4}\qquad(r\ge1).
\]

Indeed, \(L\ge7\), and \(2^L\ge2L\) gives
\(N\ge2L-1>4L/3\). Hence
\(2L/(3N)<1/2<(3/4)\ln2\), using \(\ln2>2/3\).
Also \((3/2)^4<2^3\).
Every natural boundary unit satisfies

\[
s+a(s)\le4L,\qquad H(M_s)\le3^{2L}<2^{4L}.
\]

If the maximal odd runs of \(W\) are \([a_j,b_j)\), its inverse
offset is exactly

\[
g(W)=\sum_j(M_{b_j}-M_{a_j}).
\]

Thus the natural expression already has coefficients \(\{-1,1\}\),
the required real smallness, and linear logarithmic heights. Its
term count is \(2R_r(t)\), not a fixed bound. An odd run cut off by
the prefix endpoint is counted.

## Consequence if the target were proved

The missing assertion is compression to a fixed \(D\), using actual
parity identities while preserving the bounds. It is not an assertion
of boundedly many odd runs. The sparse-offset exclusion in
`diophantine/paper173_sparse_runs.tex`, label `p173run:sparse-offset`,
would contradict this description on any infinite avoiding family:
the units have logarithmic height \(O(L)\) and are
\(o(3^{L+2})\), and the coefficient list has only finitely many
possibilities. Thus the target would give descent within the specified
\(4L\) tail window for all sufficiently large indices. An effective
exceptional-index bound and the remaining finite cases would still
need separate treatment.

The real and height estimates use the repository's established
checkpoint formula and actual branch identities. The conditional
compression target is proposed here; it is not attributed to
Paper 173 and is not a theorem imported from that paper. Its LaTeX
counterpart is `paper173_compression_target.tex`.
