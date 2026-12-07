# Rational periodic approximants for primitive valuation substitutions

## Established extension

For every integer `k>=2`, consider the control sequence

\[
u_n=v_2(n+1)\pmod k,\qquad n\ge0.
\]

It is the fixed point of the primitive substitution
`j -> 0,(j+1 mod k)`. The familiar period-doubling sequence is the
case `k=2`.

Replace its `k` symbols by **any pairwise distinct binary parity words
of a common length**. Their odd counts need not agree, and their affine
maps need not expand. The resulting infinite Collatz parity word has
an irrational 2-adic seed. The conclusion survives any finite shift
of the control sequence and any finite parity prefix.

There is also a uniform finite statement. At the actual checkpoint

\[
H_r=(3^{L_r+2}+c_r)/64,\qquad L_r=2\cdot3^r+1,
\quad c_r\in\{13,29\},
\]

a prefix of length `t` followed by a coding of the control sequence
starting at index `h` must disagree with the actual parity tail within
fewer than

\[
\boxed{t+16\bigl[L_r+2+t+p(h+1)\bigr]}
\tag{1}
\]

bits, where `p` is the common block length. This includes arbitrary
finite changes to an initial segment of the coded sequence.

The proofs use explicit rational periodic approximants, exact parity
agreement, and ordinary height bounds. They require no generic
irrationality theorem for automatic sequences. They do not prove
descent at the first mismatch or cover every imbalanced actual tail.

## 1. A general rational-approximation transfer

For a chronological parity word `V` of length `ell>=1`, odd count
`s`, and ordered offset `beta_V`, write

\[
F_V(x)=\frac{3^s x+\beta_V}{2^\ell},\qquad
D_V=3^s-2^\ell.
\]

The integer `D_V` is odd and nonzero. Also

\[
|D_V|<3^\ell,\qquad 0\le\beta_V<3^\ell.
\tag{2}
\]

For the offset bound, the maximal ordered offset with fixed `ell,s`
has all zeroes before all ones and equals
`2^(ell-s)(3^s-2^s)<3^ell`.

The rational number

\[
\nu_V=-\frac{\beta_V}{D_V}\in\mathbb Z_2
\tag{3}
\]

has the exact infinite parity itinerary `V^infinity`. Indeed,
`D_V==3^s (mod 2^ell)`, so (3) belongs to the residue class
`-beta_V*3^(-s) mod 2^ell` that realizes `V`, and `F_V(nu_V)=nu_V`.
The parity-guard statement follows inductively from divisibility of
the affine numerator at each step. It applies to `Z_2`, not just to
ordinary integers.

**Parity-distance lemma.** If two 2-adic integers have exactly `q`
initial parity bits in common and differ at the next bit, their
difference has valuation exactly `q`.

**Proof.** While the bits agree, each shortcut step divides the
difference by two and may multiply it by three. Its valuation
decreases by exactly one. At the first different bit the two current
states have different parity, so their difference has valuation zero.
The converse follows by the same induction. Every infinite binary
word has a unique seed because its finite parity words specify nested
single residues modulo successive powers of two. `square`

**General transfer theorem.** Let `W` have seed `xi`. Suppose there
are words `V_j` of lengths `ell_j` tending to infinity such that
`W` and `V_j^infinity` agree for exactly `q_j` bits, and

\[
q_j-\ell_j\log_2 3\longrightarrow+\infty.
\tag{4}
\]

Then `xi` is irrational.

**Proof.** If `xi=a/b` in lowest terms, then `b` is odd. By the
parity-distance lemma, the integer
`aD_(V_j)+b beta_(V_j)` is nonzero with valuation `q_j`. Hence (2)
would give

\[
2^{q_j}\le|aD_{V_j}+b\beta_{V_j}|
 <(|a|+|b|)3^{\ell_j},
\]

contradicting (4). This explicitly handles the nonzero error; a
periodic word whose seed equals the approximant does not meet the
hypothesis of exact finite agreement. `square`

There is a useful finite version. If `nu=a/b`, with odd `b`,
approximates a seed `xi` with exact error valuation `e<infinity`,
and an integer `H` satisfies

\[
|bH-a|<2^e,
\tag{5}
\]

then the parity words of `H` and `xi` disagree among their first
`e+1` bits. Agreement that long would force `v_2(bH-a)=e`,
inconsistent with (5). The numerator in (5) may be zero: that case
already gives `H=nu` and exact agreement length `e` with `xi`.

## 2. The primitive control and its exact periodic approximation

Define the substitution on `{0,...,k-1}` by

\[
\sigma(j)=0\,(j+1\pmod k).
\]

The identities

\[
u_{2n}=0,\qquad u_{2n+1}=u_n+1\pmod k
\tag{6}
\]

prove that its fixed point starting with zero is precisely
`u_n=v_2(n+1) mod k`. The substitution is primitive:
`sigma^(k-1)(0)` contains every symbol, and every `sigma^k(j)`
contains that word.

For a power `N=2^m`, the first `N-1` symbols of the second
length-`N` block agree with those of the first. For `0<=j<N-1`,
`v_2(N+j+1)=v_2(j+1)`. At the last symbol, however,

\[
u_{N-1}=m\pmod k,\qquad
u_{2N-1}=m+1\pmod k.
\tag{7}
\]

Thus repeating the initial `N` control symbols agrees with the
control sequence for exactly `2N-1` symbols.

The sequence is not eventually periodic. If a proposed eventual
period is `T=2^a b`, with `b` odd, choose arbitrarily large `m>a`
with `m mod k != a mod k`. At `n=2^m-1`, one has
`u_n=m mod k` but `u_(n+T)=a mod k`, a contradiction.

## 3. Irrationality for all injective uniform binary codings

Let `A_0,...,A_(k-1)` be pairwise distinct binary words of a
common length `p>=1`. Such a choice necessarily has `k<=2^p`.
Let

\[
W=A_{u_0}A_{u_1}A_{u_2}\cdots,
\qquad V_m=A_{u_0}\cdots A_{u_{N-1}},\quad N=2^m.
\]

Write `ell=pN`, let `s_m,beta_m` be the odd count and ordered
offset of `V_m`, and put

\[
D_m=3^{s_m}-2^{pN},\qquad \nu_m=-\beta_m/D_m.
\tag{8}
\]

For each residue `j mod k`, let `d_j` be the number of initial
bits shared by `A_j` and `A_(j+1 mod k)`. Distinctness guarantees
`0<=d_j<p`. Equations (6)--(7) show that `W` and `V_m^infinity`
agree for **exactly**

\[
\boxed{e_m=p(2N-1)+d_{m\bmod k}}
\tag{9}
\]

bits. Consequently their seeds satisfy

\[
\boxed{v_2(\xi-\nu_m)=e_m.}
\tag{10}
\]

**Uniform-coding theorem.** The seed `xi` is irrational for every
choice of the blocks above.

**Proof.** The rational approximants (8) have numerator and
denominator bounded in absolute value by `3^(pN)`, whereas

\[
e_m-pN\log_2 3
 =pN\log_2(4/3)-p+d_{m\bmod k}\longrightarrow+\infty.
\]

Apply the general transfer theorem. Equivalently, a hypothetical
fixed rational seed would imply
`2^(-p)(4/3)^(pN)<|a|+|b|` for unbounded dyadic `N`, which is
impossible. No assumption on the individual or combined odd counts
has entered. `square`

For explicit uniformly expanding examples at every `k>=2`, take
`p=k+2` and let `A_j` consist of ones except for a single zero at
zero-based position `j+2`, for `j=0,...,k-1`. Every block begins
with two ones. Its multiplier remains above one at every nonempty
prefix: immediately after its only zero it is at least `9/8`.
Every concatenated prefix therefore expands. The odd density is
`(p-1)/p`, which approaches one as `k` grows. All of these entire
infinite parity patterns are excluded from rational seeds by the
theorem, not merely from a particular residual index.

## 4. Generating functions when the affine multiplier is common

The special case of a common odd count gives an additional exact
functional-equation description. Suppose every `A_j` has odd count
`s` and offset `beta_j`, and put `lambda=2^p/3^s`. Define, with
subscripts reduced modulo `k`,

\[
F_j(z)=\sum_{n\ge0}\beta_{u_n+j}\,z^n.
\]

Equation (6) gives the vector functional system

\[
\boxed{F_j(z)=\frac{\beta_j}{1-z^2}+zF_{j+1}(z^2),}
\qquad
\boxed{\xi=-\frac1{3^s}F_0(\lambda).}
\tag{11}
\]

These series converge 2-adically because `v_2(lambda)=p>0`,
including cases where `lambda>1` in the ordinary absolute value.
The periodic-prefix rational approximation is

\[
F_{0,m}(z)=\frac{\sum_{j=0}^{N-1}\beta_{u_j}z^j}{1-z^N}.
\]

Its seed value is exactly (8). The first different coefficient is
`beta_((m+1) mod k)-beta_(m mod k)` at degree `2N-1`.
For common length and odd count, its valuation is `d_(m mod k)<p`:
the two inverse-word residues differ by this offset difference
times the same odd unit. Every later coefficient contributes at
least one further factor `2^p`. Thus the series also proves the
exact error (10), with no hidden cancellation.

For ordinary period doubling (`k=2`), write

\[
\mathcal D(z)=\sum_{n\ge0}(v_2(n+1)\bmod2)z^n.
\]

Then

\[
\mathcal D(z)=\frac{z}{1-z^2}-z\mathcal D(z^2),
\qquad
\xi=-\frac{\beta_0}{3^s-2^p}
    -\frac{\beta_1-\beta_0}{3^s}\mathcal D(\lambda).
\tag{12}
\]

Iterating yields

\[
\mathcal D(z)=R_m(z)+(-1)^m z^{N-1}\mathcal D(z^N),
\qquad
R_m(z)=\frac{\sum_{j=0}^{N-1}u_jz^j}{1-z^N}.
\tag{13}
\]

Since `mathcal D(z)` begins with `z`,
`v_2(mathcal D(lambda)-R_m(lambda))=(2N-1)p` exactly.
This is a functional-equation route to the same approximation, not
an application of a generic real or p-adic transcendence theorem.

## 5. Shifts, arbitrary finite prefixes, and a linear overlap bound

Let `h>=0` be a control shift, and let `P` be any finite parity
word of length `t>=0`, odd count `a`, and offset `beta_P`.
Consider the infinite pattern

\[
Z=P\,A_{u_h}A_{u_{h+1}}\cdots.
\tag{14}
\]

Its seed is irrational: shifting by `ph` actual steps and prepending
`P` both apply invertible affine maps with rational coefficients to
the irrational seed already obtained.

For the finite statement, take `N=2^m>h`, and rotate `V_m` by
`ph` bits. Let `Gamma_m` be this rotated word's offset. Its length
and odd count remain `pN,s_m`, so its rational periodic seed is
`-Gamma_m/D_m`. This is also the result of taking `ph` actual
steps from `nu_m`, since the relevant initial blocks agree.

Applying the inverse affine map of `P` gives the approximant

\[
\eta_m=-\frac{2^t\Gamma_m+\beta_PD_m}{3^aD_m}
\tag{15}
\]

to the seed `eta` of (14). Its denominator is odd, and the error
valuation is exactly

\[
\boxed{e=t+p(2N-1-h)+d_{m\bmod k}.}
\tag{16}
\]

**Finite overlap theorem.** Put

\[
F=L_r+2+t+p(h+1)
\]

and choose `N` to be the least power of two with `pN>=4F`.
Then the actual tail at `H_r` disagrees with (14) among its first
`e+1` bits, and

\[
e+1<t+16F.
\tag{17}
\]

**Proof.** The chosen `N` automatically exceeds `h`. The numerator
of the difference between `H_r` and (15), over an odd denominator,
is

\[
I=D_m(3^aH_r+\beta_P)+2^t\Gamma_m.
\]

Both signs of `D_m` are allowed, and `I` may be zero. The generic
offset bounds give

\[
|I|<3^{pN+t}(H_r+2)<3^{pN+t+L_r+2}.
\tag{18}
\]

The last comparison follows from the canonical formula and
`L_r>=7`, which give `H_r+2<3^(L_r+2)`.
The integer inequality `4^4=256>243=3^5` shows

\[
(4/3)^{pN}\ge(4/3)^{4F}>3^F.
\]

Together with (16), this implies
`3^(pN+t+L_r+2)<2^e`: after canceling these powers, it is enough
that

\[
(4/3)^{pN}>(3/2)^t\,3^{L_r+2}\,2^{p(h+1)-d_{m\bmod k}},
\]

and the right side is smaller than `3^F`. Therefore `|I|<2^e`,
so the finite principle (5) excludes agreement through `e+1` bits.
This includes the case `I=0`.

Finally, least-dyadic choice gives `pN<8F`, and `d_j<=p-1` gives
`e+1<=t+2pN-ph<=t+2pN<t+16F`. This proves (17) and (1).
`square`

Any finite modification of an initial segment of the control coding
fits (14): choose `h` beyond the modified blocks and let `P` be the
modified initial parity word. The bound retains both parameters;
neither the shift nor the prefix length has been treated as a fixed
constant when it varies with the residual index.

## 6. Scope and exact verification

These results exclude an explicit family of primitive substitutions,
all its injective uniform binary codings, and finite-prefix/shift
extensions. The uniformly expanding examples show that the conclusion
does not merely restate ordinary coefficient contraction. The finite
overlap theorem compares an actual integer with the irrational seed
using both 2-adic precision and ordinary size.

The result does not assert that the actual residual tail belongs to
this family. Every fixed finite prefix of these patterns is still
realized in residual parameter classes by the previously proved
classifier. The finite overlap bound couples the permitted agreement
length to the ordinary size of the same residual input; it does not
make a mismatch into a descent certificate.

The adjacent independent checker verifies the substitution against
the valuation definition, exact first mismatches, rational seed
errors, affine guards, the common-multiplier functional system,
shift/prefix errors, and complete-integer finite overlap examples.
It imports no repository modules and uses no floating-point arithmetic.
The receipt records each finite scope and all source hashes. The
infinite statements rest on the proofs above.
