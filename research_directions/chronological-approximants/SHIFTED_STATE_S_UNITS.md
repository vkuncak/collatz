# Shifted states, periodic completion, and escape from a fixed prime set

Date: 7 December 2026. Ordinary mathematical research note. The only deep input is the published Evertse--Schlickewei--Schmidt theorem stated below. The application and its nondegeneracy check are proved here. This note excludes certain arithmetic descriptions of a hypothetical nonrepeating orbit; it neither excludes all such orbits nor excludes additional positive cycles. No literature priority is claimed.

## 1. The arithmetic object selected by the approximation calculation

For an actual positive odd Syracuse orbit write

\[
2^{a_{n+1}}y_{n+1}=3y_n+1,\qquad
S_n=\sum_{i=1}^n a_i,\qquad
Q_n=B_n/3^n,\qquad t_n=2^{S_n}/3^n.
\]

On a nonrepeating orbit the previously proved real limit is \(Q_n\to\alpha\), and the exact source identity is \(t_ny_n=y_0+Q_n\). Put

\[
L_n=Q_n+t_n,\qquad
y_n+1=2^{k_n}3^{u_n}w_n,
\quad \gcd(w_n,6)=1.
\]

The general periodic-center calculation in `ARITHMETIC_APPROXIMATION_EXTENSIONS.md` gives, for all sufficiently large \(n\),

\[
L_n=\frac{p_n}{q_n},\quad
q_n=3^{n-u_n},\quad
L_n+y_0=\frac{2^{S_n+k_n}w_n}{3^{n-u_n}}.
\tag{1}
\]

The product of the natural two linear forms at each of the places \(\infty,2,3\), evaluated on the reduced pair \((p_n,q_n)\), is

\[
\mathscr P_n
=q_n(\alpha-L_n)2^{-(S_n+k_n)}
=\frac{w_n(\alpha-L_n)}{y_0+L_n}.
\tag{2}
\]

Thus primes in the cofactor \(w_n\) are precisely the primes outside two and three in the shifted numerator \(p_n+y_0q_n\). This identifies a concrete arithmetic restriction to seek, without requiring algebraicity of \(\alpha\).

The all-one completion and the constancy of its approximant along runs of valuation one are established background in rStation paper 168/v1. The normalization in (1)--(2) is proved in the accompanying approximation note. This note addresses the changing cofactors.

## 2. The external theorem and the group to which it applies

For a finite set of primes \(\mathcal S\), a positive rational \(\mathcal S\)-unit is a number

\[
\prod_{p\in\mathcal S}p^{e_p},\qquad e_p\in\mathbb Z.
\]

These numbers form a multiplicative group \(U_{\mathcal S}\) of rank \(|\mathcal S|\). An integer is \(\mathcal S\)-smooth if all of its prime factors belong to \(\mathcal S\); equivalently it is an integer in \(U_{\mathcal S}\).

**External theorem (Evertse--Schlickewei--Schmidt, Theorem 1.1).** For a multiplicative subgroup \(\Gamma\subset(K^*)^m\) of finite rank \(r\), in characteristic zero, the equation \(c_1x_1+\cdots+c_mx_m=1\) has at most

\[
\exp\big((6m)^{3m}(r+1)\big)
\tag{3}
\]

solutions in \(\Gamma\) for which no nonempty subsum on the left vanishes. All coefficients are fixed and nonzero. We use the theorem with rational positive coordinates, viewed in an algebraic closure of \(\mathbb Q\). The theorem is deep; no new proof of it is asserted here.

Primary source: J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807--836, DOI <https://doi.org/10.2307/3062133>. The statement, nondegeneracy definition and rank convention were inspected in the author manuscript <https://arxiv.org/pdf/math/0409604>, pages 807--810.

## 3. A finite theorem for every transition ending a run of ones

Call an actual transition \(y\mapsto y'\) an **exit** if its valuation \(a=v_2(3y+1)\) is at least two. This includes an isolated valuation greater than one; no preceding nonempty run is required.

**Theorem 1 (finite prime support at both shifted endpoints).** Fix a finite set of primes \(\mathcal S\) containing two and three, and put \(s=|\mathcal S|\). There are only finitely many positive odd pairs \((y,y')\) satisfying

\[
2^a y'=3y+1,\qquad a\ge2,
\qquad y+1,y'+1\in U_{\mathcal S}.
\tag{4}
\]

The number of distinct transitions in (4) is at most

\[
\exp\big(18^9(2s+2)\big).
\tag{5}
\]

**Proof.** Define

\[
A=2^{a-1}(y'+1),\qquad
B=\frac{3(y+1)}2,\qquad C=2^{a-1}.
\]

The Syracuse identity is equivalent to

\[
B+C-A=1.\tag{6}
\]

Here \(A,B\in U_{\mathcal S}\), \(C\in\langle2\rangle\), \(B\ge3\), and \(C\ge2\). The three individual terms are nonzero. The two-term subsums are

\[
B+C>0,\qquad B-A=1-C<0,\qquad C-A=1-B<0.
\]

The full sum equals one. Thus the solution is nondegenerate. Apply (3), with coefficients \((1,1,-1)\), to

\[
\Gamma=U_{\mathcal S}\times\langle2\rangle\times U_{\mathcal S},
\]

which has rank \(2s+1\). This gives (5). Finally the triple \((B,C,A)\) determines the transition uniquely:

\[
a=1+v_2(C),\qquad y=2B/3-1,\qquad y'=A/C-1.
\]

Consequently the count of triples bounds the count of transitions. \(\square\)

The exclusion of \(a=1\) is essential. Then \(C=1\) and \(A=B\), so a two-term subsum vanishes. Indeed arbitrarily long valuation-one runs preserve the same cofactor. The theorem is a count of **distinct transitions**, not a bound on visits to a cycle.

## 4. Consequences for a nonrepeating orbit

There are infinitely many exits: an eventually all-one tail would require \(v_2(y_n+1)\) to decrease forever from a finite value. At successive exits the starting values \(y_n\) are distinct on a nonrepeating orbit.

**Corollary 2.** For every fixed finite prime set \(\mathcal S\), all sufficiently late exits have a prime outside \(\mathcal S\) dividing

\[
(y_n+1)(y_{n+1}+1).
\tag{7}
\]

Equivalently, the largest prime factor of (7) tends to infinity along the exit indices. Adding two and three to \(\mathcal S\) does not change the conclusion.

Partition the orbit into maximal runs linked by valuation-one transitions, called plateaus. On such a run, \(y+1\mapsto3(y+1)/2\), so \(w_n\) is constant. Denote successive plateau cofactors by \(W_0,W_1,\ldots\). Corollary 2 says that, for every fixed finite \(\mathcal S\), sufficiently late adjacent cofactors \(W_j,W_{j+1}\) cannot both have all prime factors in \(\mathcal S\).

In particular:

* \(\max(W_j,W_{j+1})\to\infty\).
* For any fixed prime bound, at least one member of each sufficiently late adjacent pair contains a prime exceeding that bound. The lower asymptotic density of such plateaus is at least one half.
* The shifted numerators of the plateau approximants in (1) cannot all belong to any fixed finitely generated group of rational units.

The conclusion does not say that each \(W_j\) tends to infinity, or that its growth has a proved rate in the orbit index.

There is a very weak quantitative version. Let \(K\) distinct exits be given, and let \(d_K\) count the distinct primes other than two and three in their two shifted endpoints. Taking \(s=d_K+2\) in (5) gives

\[
K\le\exp\big(18^9(2d_K+6)\big),\qquad
d_K\ge\frac{\log K}{2\cdot18^9}-3.
\tag{8}
\]

The constant makes this unsuitable as a computational stopping bound. It is an exact consequence of the cited theorem and clarifies what the theorem controls: the number of distinct solutions for a fixed prime set, not the height or the last index at which one occurs.

## 5. Comparison with the recent wave-minimum formulation

Verger-Gaugry's 2026 paper uses a prime set containing the factors of a wave-minimum \(\mu+1\) and of later **unshifted** wave values. Its Theorem 1.2(iii) assumes bounded wave heights. For that defined set, the classical two-variable unit equation already removes the height assumption: \(X=3(\mu+1)/2\), \(Y=T(\mu)\) satisfy \(X-Y=1\), and both are units in the same fixed prime set. Unit-equation finiteness forces finitely many distinct \(\mu\), contradicting infinitely many distinct wave minima. This proves the assertion called Conjecture 3.2 there by the cited classical theorem. Our exit theorem instead concerns two **shifted** adjacent states. We make no claim of priority for either application.

Primary text inspected: J.-L. Verger-Gaugry, *Divergent trajectories in the 3x+1 problem and a S-units equation*, Uniform Distribution Theory 21 (2026), no. 1, 1--9, DOI <https://doi.org/10.66833/UDT-2026-0001>; publisher PDF <https://cervantes.erdospublish.org/archive/2026/udt.2026.21.openvl/UDT.2026.1.00001/divergent-trajectories-in-the-3x-1-problem-and-a-s-units-equation.pdf>, definitions on page 3, Theorem 1.2 on page 4, and Conjecture 3.2 on page 8. No Bennett--Billerey theorem or unverified inference from that paper is used as a proof input.

## 6. The remaining approximation gap

Equations (1)--(2) identify the exact cofactor whose arithmetic matters. The exit theorem rules out an entire fixed-prime model for those cofactors using a non-elementary published theorem. It does not bound their height, give a rate for the real error, or force a contradiction for the actual residual source. A hypothetical divergent orbit can satisfy the conclusion by continually introducing larger primes. A subsequent argument must either control those prime factors or exploit their interaction with the reduced approximation height; simply invoking unit-equation finiteness again supplies no uniform descent theorem.
