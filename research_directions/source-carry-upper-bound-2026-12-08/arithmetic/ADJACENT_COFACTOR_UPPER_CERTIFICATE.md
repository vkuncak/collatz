# An upper certificate from adjacent source cofactors

Date: 8 December 2026. Parent main:
d0f5c28f4d1c4d38492347faa4603fc5eb983255, after merged PR #31.

## Status and external input

This note proves a **conditional upper bound** for the accumulated normalized
source carry. Its arithmetic premise is coverage of pairs of adjacent
source cofactors by a controlled collection of multiplicative cosets. The
recurrence gives a two-variable unit equation with an injective time
coordinate. This supplies an explicit upper certificate, with no return
word enumeration and no zero-defect exception.

The required coverage estimate is **not proved for the prescribed source**.
The short expression for the source and the integral cofactor recurrence
do not supply it. The result does not establish the unconditional bound
\(e_{q+1}-e_{p+1}\le m/60\), an actual nonbase descent, or a new crossing.

The external input is the already attributed Beukers--Schlickewei bound in
research_directions/source-cover-continuation-2026-12-08/SOURCES.md:
\(X+Y=1\) has at most \(2^{8R+8}\) solutions in a group of rank \(R\)
in \((\mathbb C^*)^2\). We use its rational positive specialization.
The proof below checks the group and the added ranks. No new numerical
verification or formal proof of the external theorem is claimed.
Theorem 1.1 is available in the
[author manuscript](https://www.researchgate.net/profile/F-Beukers/publication/27708784_The_equation_xy1_in_finitely_generated_groups/links/53e731ea0cf25d674ea587e4/The-equation-x-y1-in-finitely-generated-groups.pdf).
The integrating researcher reopened its first page in this round; this
note reuses the attributed result rather than claiming a new deep-input audit.

## 1. Contract and observable arithmetic data

Retain the complete critical-band contract of CONTINUATION.md and the
frozen occupation component. In particular,
\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z=(3^{L+2}+13)/128,
\]
\[
p=16,\quad S_p=51,\quad n=\lfloor17L/8\rfloor,\quad
m=n-p,\quad d=\lfloor3m/4\rfloor,\quad q=p+d.
\]
The certified sixteen valuations, original target \(N\), shortcut clock,
feasibility, critical total, and no-suffix central band are unchanged.
A full actual survivor would have \(S_n=U_n\); an actual prefix under
test is not assumed to attain that future total. The upper certificate
itself needs positive valuations and the guards through \(q\).
The retained loss-test hypotheses suffice to exclude a feasible loss
failure; the full endpoint contract is used for the ensuing central-band
consequence.

Use
\[
\begin{split}
\kappa&=\log_2 3,\qquad U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\\
\delta_i&=U_i-S_i\ge0,\qquad
\theta_i=\{(L+i+2)\kappa\},\qquad f_i=2^{-\theta_i},\\
\Gamma_i&=\frac{3^{L+i+2}}{2^{L+7+S_i}}
=2^{\delta_i+\theta_i},\qquad
H_d=\sum_{i=p+1}^{q}f_i .
\end{split}                                                     \tag{1}
\]
The source cofactors and normalized carries are
\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\qquad
e_i=\frac{2^L C_i}{3^{L+i+2}}.                                  \tag{2}
\]
Every \(C_i\) is a positive odd integer; for \(i\ge1\) it is prime to
three. These properties hold for formal positive valuation words too.
Exact actualness additionally requires
\(v_2(3^{L+i+2}+C_i)=S_i+7\); it is never inferred from (2).
The frozen carry identity and phase estimate give
\[
e_{i+1}-e_i=\frac1{3\Gamma_i},\qquad
H_d\le\beta d+\frac35,\qquad \beta=\frac{36341}{50000}.            \tag{3}
\]

For an integer \(h\ge0\), select the edges
\[
\mathcal I_h=\{i:p<i\le q,\ \delta_i\le h\},\qquad E_h=|\mathcal I_h|.
                                                                    \tag{4}
\]
Let \(G\le\mathbb Q_{>0}^*\) be finitely generated, of rank at most
\(\rho\), and put
\[
\mathcal M=\bigcup_{a=1}^{K}\alpha_aG,\qquad
\alpha_a\in\mathbb Q_{>0},\quad K\ge1.                            \tag{5}
\]
An edge \(i\) is **covered** when both \(C_i\) and \(C_{i+1}\) belong
to \(\mathcal M\). Let \(U_h\) count selected edges that are not covered.
This premise concerns two neighboring cofactors, not just \(C_i\), the
state \(y_i\), or a shifted state. Generator primes and coset
representatives are unrestricted. Exact membership can be witnessed by
coset labels and integer exponent vectors in supplied generators.

## 2. Uniformly bounded covered edges

### Theorem 1. Adjacent-cofactor unit bound

For any positive valuation word, the number of covered edges in any
subset of its times is at most
\[
\boxed{M(G,K)=K^2 2^{16\rho+24}.}                               \tag{6}
\]
In particular \(E_h\le U_h+M(G,K)\). Actualness, state distinctness,
and height guards are not required for this counting statement.

**Proof.** Each edge supplies
\[
X_i=\frac{3C_i}{C_{i+1}},\qquad
Y_i=\frac{2^{S_i+7}}{C_{i+1}},\qquad X_i+Y_i=1.                  \tag{7}
\]
Both coordinates are positive. Since \(C_{i+1}\) is odd,
\[
v_2(Y_i)=S_i+7.                                                \tag{8}
\]
Strict increase of \(S_i\) makes the pairs distinct across time.

Choose one label for each covered endpoint. For a fixed ordered label
pair \((a,b)\), write \(C_i=\alpha_a g\) and
\(C_{i+1}=\alpha_b h\), where \(g,h\in G\). Then
\[
(X_i,Y_i)=
\left(\frac{3\alpha_a}{\alpha_b},\frac1{\alpha_b}\right)
\left(\frac gh,\frac1h\right)(1,2)^{S_i+7}.                     \tag{9}
\]
The pairs \((g/h,1/h)\) are an invertible image of \(G\times G\),
of rank at most \(2\rho\). The variable generator \((1,2)\) costs at
most one more rank. Adjoining the single fixed coefficient vector in
(9) costs at most one further rank. The group for this label pair
therefore has rank at most \(2\rho+2\). Beukers--Schlickewei gives
at most \(2^{8(2\rho+2)+8}=2^{16\rho+24}\) solutions.
Sum over at most \(K^2\) label pairs and use (8). Coset overlaps do
not harm this union bound. QED.

Coefficient primes were not silently inserted into \(G\): the variable
power of two and the fixed coefficient vector were separately charged.
Every equation (7) has the nonzero right side one and two positive
coordinates; there is no exceptional zero-defect case.

## 3. The carry upper certificate

### Theorem 2. Layerwise upper bound

Under the guards through \(q\), let \(h\ge0\) be an integer,
\(t_h=2^{-h-1}\), and \(M=M(G,K)\).
Then
\[
\boxed{
e_{q+1}-e_{p+1}
\le\frac{t_h}{3}H_d+\frac{1-t_h}{3}(U_h+M)
\le\frac{t_h}{3}\left(\beta d+\frac35\right)
 +\frac{1-t_h}{3}(U_h+M).}                                    \tag{10}
\]

**Proof.** At an unselected index, \(\delta_i\ge h+1\), so
\(\Gamma_i^{-1}=f_i2^{-\delta_i}\le t_hf_i\). At a selected index
it is at most \(f_i\). Hence
\[
\sum_{i=p+1}^q\Gamma_i^{-1}
\le t_h H_d+(1-t_h)\sum_{i\in\mathcal I_h} f_i
\le t_h H_d+(1-t_h)E_h.
\]
Use Theorem 1 and (3). QED.

A sharper weighted version replaces \(U_h\) in (10) by
\[
\sum_{\substack{i\in\mathcal I_h\\i\text{ not covered}}}f_i.     \tag{11}
\]
Indeed retain these weights, and bound the total weight of at most
\(M\) covered indices by \(M\). This requires no independence between
coset membership and the rotation phases. The count \(U_h+M\) can also
be capped by \(d\), or by any separately proved upper bound for \(E_h\).

### Corollary 2.1. Explicit certificate for \(m/60\)

For \(h=3\), (10) becomes
\[
\boxed{
e_{q+1}-e_{p+1}
\le\frac{\beta d}{48}+\frac1{80}+\frac5{16}(U_3+M).}            \tag{12}
\]
Thus the inequality
\[
\boxed{U_3+K^2 2^{16\rho+24}
\le\frac{50977}{3000000}m-\frac1{25}}                           \tag{13}
\]
implies \(e_{q+1}-e_{p+1}\le m/60\). For \(m\ge2593\) it excludes
an actual feasible failure of the retained strict loss test, and hence
every compatible critical central-band completion.

**Proof.** Since \(d\le3m/4\), use
\[
\frac{\beta}{64}+\frac5{16}\frac{50977}{3000000}=\frac1{60},
\qquad \frac1{80}-\frac5{16}\frac1{25}=0.                       \tag{14}
\]
The frozen necessary carry-growth bound for a feasible loss failure is
\[
e_{q+1}-e_{p+1}>
\frac{34703m-12194703}{1800000}.                               \tag{15}
\]
Its right side exceeds \(m/60\) at \(m=2593\) by
\(176/1800000>0\), and the difference increases thereafter. QED.

A convenient stronger certificate, using integers alone, is
\[
\boxed{100U_3\le m,\qquad
150K^2 2^{16\rho+24}\le m,\qquad m\ge2593.}                     \tag{16}
\]
Its first two contributions sum to at most \(m/60\). The right side
of (13) minus \(m/60\) is \(977m/3000000-1/25\), nonnegative at
every integer \(m\ge123\). The threshold in (16) is larger.

## 4. A positive fraction of covered pairs is enough

### Corollary 2.2. Fractional coverage

Suppose at least a fraction \(\vartheta\), where \(0<\vartheta\le1\),
of the selected edges in \(\mathcal I_3\) are covered. Then
\[
E_3\le M/\vartheta,\qquad
\boxed{e_{q+1}-e_{p+1}
\le\frac{\beta d}{48}+\frac1{80}+\frac{5M}{16\vartheta}.}        \tag{17}
\]
A sufficient finite certificate is
\[
\boxed{\frac{K^2 2^{16\rho+24}}{\vartheta}
\le\frac{50977}{3000000}m-\frac1{25}.}                          \tag{18}
\]
Here \(\vartheta\) is a coverage fraction, distinct from the rotation
phases \(\theta_i\).

**Proof.** There are at least \(\vartheta E_3\) covered selected
edges, and at most \(M\) by Theorem 1. Substitute the resulting count
in the proof of (12). The case \(E_3=0\) is included. QED.

Along unbounded retained instances, the groups and cosets may vary.
If a fixed \(\vartheta>0\) works and
\[
K_m^2 2^{16\rho_m}=o(m),                                      \tag{19}
\]
then
\[
\boxed{\limsup\frac{e_{q+1}-e_{p+1}}m
\le\frac{\beta}{64}=\frac{36341}{3200000}<\frac1{60}.}           \tag{20}
\]
This follows directly from (17), with \(d/m\le3/4\). It eventually
contradicts (15). More generally positive fractions \(\vartheta_m\)
may tend to zero if \(K_m^2 2^{16\rho_m}/\vartheta_m=o(m)\).
The fixed factor \(2^{24}\) remains included in every finite bound.

Thus **any fixed positive fraction of adjacent cofactor pairs** would
suffice at the stated rank and coset scale. This coverage has not been
proved for the prescribed source. These objects differ from the
shifted-state coverage objects in the prior component; neither type
of coverage is implied by the other.

## 5. The remaining source obligation

A finite certificate can supply generators, at most \(K\) representatives,
and exact membership decompositions for enough neighboring cofactors.
Theorem 1 turns the decompositions into an upper bound on \(E_3\);
(12) or (17) turns that into a carry bound. A complete factorization is
unnecessary if the generator decompositions are otherwise available.

A uniform theorem must establish that coverage for this particular source
as its own parameter grows, within the explicit rank, coset, and
exception budgets. The expression \(C_i=13\,3^i+128B_i\) is additive;
it does not put its values in the group generated by \(2,3,13\).
A short program for these integers does not bound their multiplicative
rank. These are not premises supplied by the present note.

## 6. A concise audit of cofactor cancellation

### Lemma 3. Exact block precision and reduced height

For \(i<j\), put \(D=j-i\) and
\[
B_{i,j}=\sum_{a=0}^{D-1}3^{D-1-a}2^{S_{i+a}-S_i}.
\]
This is a positive odd integer, and
\[
\begin{split}
C_j&=3^D C_i+2^{S_i+7}B_{i,j},\\
\gcd(C_i,C_j)&=\gcd(C_i,B_{i,j}),\\
v_2(e_j/e_i-1)&=S_i+7 .
\end{split}                                                   \tag{21}
\]
Consecutive cofactors are coprime. The telescoped ratio has exactly
the first edge's precision, not the sum of the intervening precisions.

Suppose also that the block is guarded, \(i\ge1\) is shallow with
\(\delta_i\le3\), and an earlier shallow visit has occurred. Then
the reduced denominator of \(e_j/e_i\) is strictly greater than
\[
\boxed{\frac{3^{L+i+2}}{256D\,2^L}.}                           \tag{22}
\]

**Proof.** Iterate (2). The first term of \(B_{i,j}\) is odd and
every later term is even. Oddness of \(C_i\) gives the gcd identity.
Division by \(3^D C_i\), also odd, gives the valuation identity.

An earlier shallow visit contributes more than \(1/48\) to \(e_i\),
so \(C_i>3^{L+i+2}/(48\,2^L)\). Furthermore,
\[
B_{i,j}=3^D\Gamma_i(e_j-e_i)
<\frac{16D}{3}\,3^D,
\]
because \(\Gamma_i<16\) and guarded increments are less than \(1/3\).
Let \(g=\gcd(C_i,C_j)\le B_{i,j}\). Since \(3\nmid C_j\), the
reduced denominator of \(C_j/(3^D C_i)=e_j/e_i\) is exactly
\(3^D C_i/g\). These estimates give (22). QED.

For \(D=O(L)\), the logarithm of this denominator is at least
\((L+i+2)\ln3-L\ln2-O(\ln L)\), still linear in \(L\).
One cannot declare the ordinary height of this rational coefficient
small just because a block product telescopes. This does not rule out
a new theorem using its structure; it identifies the cost that a
generic height substitution continues to pay.

## 7. Exact controls

The companion verify_adjacent_cofactors.py checks finite cofactor
recurrences, pair injectivity, the multiplicative coordinate map and
rank count, odd block numerators, gcd and dyadic precision, reduced
denominators, layerwise upper inequalities, and all rational threshold
constants. It also replays the actual base source on its guarded prefix.
Synthetic guarded words test algebra only, not nonbase source orbits.
The external unit theorem is not proved by these controls.

The receipt binds this note, its driver, the local report fragment,
and the frozen mathematical dependencies. The positive result is the
conditional upper certificate. Its source coverage premise and the
unconditional \(m/60\) bound remain open.

