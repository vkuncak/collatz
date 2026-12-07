# Universal binary Padé bounds and a mismatch within 4L

## Established results

This component strengthens the earlier rational-approximation exclusion in
three ways.

1. An exact cancellation reduces the height of its simple approximants.
   The Thue–Morse product is consequently irrational at **every** binary
   Collatz multiplier parameter \(2^p/3^s\), \(p\ge1\), \(0\le s\le p\).
   The earlier restrictions on the combined odd density are unnecessary.
2. A finite catalogue of 41 explicitly supplied rational functions gives
   a quantitative agreement bound for every noncommuting binary
   Thue–Morse code and every rational target in \(\mathbb Z_2\). The
   bound is linear in the binary height of the rational target, with
   explicit dependence on the chosen code.
3. For the original code \(0\mapsto110\), \(1\mapsto1110\), the
   actual canonical residual tail at \(H_r\) disagrees with the coded
   word **among its first \(4L_r\) bits, for every \(r\ge1\)**.

The third result reaches the same length budget as the desired odd-count
condition. It excludes one specified aperiodic pattern; disagreement
does not itself imply the desired odd count, coefficient crossing, or
descent. Prefix-replacement extensions are handled in the separate
coverage component.

## 1. Notation and the paired-block seed

Write

\[
\mathcal P(z)=\prod_{j\ge0}(1-z^{2^j})
 =\sum_{n\ge0}(-1)^{t_n}z^n,
\qquad t_n=\operatorname{popcount}(n)\bmod2.
\]

The product and series converge in \(\mathbb Z_2\) whenever
\(v_2(z)>0\). For nonempty binary words \(U,V\), put

\[
p=|U|+|V|,\quad s=|U|_1+|V|_1,\quad a=2^p,\quad b=3^s,
\]

and let \(\beta_0,\beta_1\) be the affine offsets of \(UV,VU\).
Thus the paired maps are \((bx+\beta_i)/a\). Define

\[
B_0=\beta_0+\beta_1,\qquad \Delta=\beta_0-\beta_1.
\]

Pairing the identities \(t_{2n}=t_n\), \(t_{2n+1}=1-t_n\)
gives the exact 2-adic seed

\[
\xi=-\frac{B_0}{2(b-a)}-
       \frac{\Delta}{2b}\mathcal P(a/b).
\tag{1}
\]

Both \(b\) and \(b-a\) are odd and nonzero. The formula belongs
to \(\mathbb Z_2\), as follows either from its parity cylinders or
from \(B_0\equiv\Delta\pmod2\) and
\(\mathcal P(a/b)\equiv1\pmod2\). The useful case below is
\(\Delta\ne0\). Equal offsets imply equal words \(UV=VU\) by
uniqueness of the finite parity cylinder; the complementary commuting
classification is developed in the accompanying classification note.

## 2. Cancellation removes every density restriction

The rational function

\[
R(z)=\frac{1-2z}{1-z}
\]

satisfies

\[
v_2\bigl(\mathcal P(z)-R(z)\bigr)=3v_2(z)+1.
\tag{2}
\]

Indeed, the difference has coefficients zero or two, first nonzero at
degree three. For \(N=2^m\), \(m\ge1\), define
\(\mathcal P_m(z)=\prod_{j<m}(1-z^{2^j})\). The earlier approximant
\(\mathcal P_m(z)R(z^N)\) has the exact cancellation

\[
\boxed{\mathcal P_m(z)R(z^N)
 =\mathcal P_{m-1}(z)\frac{1-2z^N}{1+z^{N/2}}.}
\tag{3}
\]

At \(z=a/b\), an explicit odd numerator and odd denominator are

\[
\begin{aligned}
U_m&=\left[\prod_{j<m-1}(b^{2^j}-a^{2^j})\right](b^N-2a^N),\\
D_m&=b^{N-1}(b^{N/2}+a^{N/2}).
\end{aligned}
\tag{4}
\]

These need not be relatively prime; cancellation beyond (3) is not
required. Put \(M=\max(a,b)\) and \(d_N=3N/2-1\). Then

\[
\boxed{|U_m|<2M^{d_N},\qquad 0<D_m<2M^{d_N},\qquad
v_2\bigl(\mathcal P(a/b)-U_m/D_m\bigr)=3pN+1.}
\tag{5}
\]

For the ordinary bounds, every difference in the product has absolute
value less than the corresponding power of \(M\), and
\(|b^N-2a^N|<2M^N\). The denominator has the same total degree.
The error follows from (2) and the functional equation, because
\(\mathcal P_m(a/b)\) is a 2-adic unit. No sign condition on the
numerator, no real convergence of the product, and no inequality
\(a<b\) is used.

**Theorem 1.** For every \(p\ge1\), \(0\le s\le p\),
\(\mathcal P(2^p/3^s)\notin\mathbb Q\).

**Proof.** Suppose the value equals \(c/d\) in lowest terms.
Its 2-adic valuation is zero, so \(d\) is odd. By (5), the nonzero
integer \(cD_m-dU_m\) has valuation exactly \(3pN+1\), while

\[
2^{3pN+1}\le|cD_m-dU_m|
 <2(|c|+|d|)M^{3N/2-1}.
\]

But

\[
M=\max(2^p,3^s)\le3^p<4^p,
\]

so \(M^3<2^{6p}\); the required divisibility grows strictly faster
than the displayed ordinary bound as \(N=2^m\) tends to infinity.
This is a contradiction. \(\square\)

Equation (1) therefore has an irrational seed whenever
\(\Delta\ne0\). This includes all noncommuting binary code pairs,
whether their combined multiplier \(3^s/2^p\) expands or contracts
in the real absolute value. When \(s=0\) or \(s=p\), the product
irrationality theorem still holds, but binary code pairs themselves
commute and have \(\Delta=0\); there is no contrary conclusion
about their periodic seeds.

## 3. A general finite bound from ordinary rational height

Let the target be \(x=h/k\in\mathbb Z_2\), with \(h\in\mathbb Z\)
and odd nonzero \(k\), and assume \(\Delta\ne0\). Put

\[
\nu=v_2(\Delta),\qquad
C_{h,k}=2b|b-a||h|
       +|k|\bigl(bB_0+|b-a||\Delta|\bigr)>0.
\tag{6}
\]

For an odd rational product approximant \(U/D\), the corresponding
seed approximant is

\[
\xi_{U/D}=-\frac{K}{b(b-a)D},\qquad
K=\frac{bB_0D+(b-a)\Delta U}{2}\in\mathbb Z.
\tag{7}
\]

The integrality of \(K\) uses that \(U,D,b,b-a\) are odd and
\(B_0\equiv\Delta\pmod2\). Its denominator is odd, even when
it has not been reduced. Clearing the target denominator gives

\[
J=b(b-a)Dh+kK.
\tag{8}
\]

If \(v_2(\xi-\xi_{U/D})=e<\infty\) and \(|J|<2^e\), the
two parity words disagree among their first \(e+1\) bits. Otherwise
\(v_2(x-\xi)\ge e+1\), so the ultrametric inequality makes
\(v_2(x-\xi_{U/D})=e\). Since all cleared denominators are odd,
\(J\) would be a nonzero integer divisible by \(2^e\), impossible
at that absolute value. The case \(J=0\) also gives disagreement:
then the target equals the approximant and its error from \(\xi\)
has valuation exactly \(e\).

For the cancelled approximants (4), equations (5)--(8) give

\[
e=3pN+\nu,\qquad |J|<C_{h,k}M^{3N/2-1}.
\tag{9}
\]

Thus the entirely integer condition

\[
\boxed{C_{h,k}M^{3N/2-1}<2^{3pN+\nu}}
\tag{10}
\]

is an explicit finite agreement certificate. Some dyadic \(N\)
always satisfies it by Theorem 1's strict height margin.

The following catalogue gives a shorter general bound and will reach
the particular \(4L\) budget.

## 4. A finite algebraic catalogue with exact error

The file `pade_catalogue.json` supplies integer polynomials
\(A_d(z),B_d(z)\) for **every** \(d=40,\ldots,80\). Their
coefficients are listed in increasing powers. Each entry has the
following independently checked properties:

\[
\begin{gathered}
\deg A_d,\deg B_d\le d,\quad A_d(0)=B_d(0)\text{ odd},\\
\|A_d\|_1,\|B_d\|_1\le311254<2^{19},\\
B_d(z)\mathcal P(z)-A_d(z)
 =c_dz^{2d}+O(z^{2d+1}),\qquad v_2(c_d)=1,\\
\boxed{B_d(z)\equiv(1-z)A_d(z)\pmod2.}
\end{gathered}
\tag{11}
\]

The error statement through degree \(2d\) is a finite convolution
of the displayed polynomial with the explicitly defined signs
\((-1)^{t_n}\). The last polynomial identity controls **all** later
coefficients: \(\mathcal P(z)\equiv1/(1-z)\pmod2\), so every
coefficient of \(B_d\mathcal P-A_d\) is even. Consequently, for
every \(v_2(z)\ge1\),

\[
v_2\!\left(\mathcal P(z)-\frac{A_d(z)}{B_d(z)}\right)
=2d\,v_2(z)+1.
\tag{12}
\]

This includes the smallest precision \(v_2(z)=1\): no higher
coefficient of odd valuation can tie or cancel the leading error.
The denominator is a 2-adic unit because its constant coefficient
is odd.

For \(N=2^m\), now allowing \(m=0\), lift these approximants by

\[
Q_{d,N}=\mathcal P_m(a/b)
 \frac{A_d((a/b)^N)}{B_d((a/b)^N)}=U_{d,N}/D_{d,N}.
\]

For a polynomial of degree at most \(d\), write
\(A_d^{\mathrm h}(u,v)=\sum_j A_{d,j}u^jv^{d-j}\), padding
with powers of \(v\) when its degree is smaller. The exact common
integer representation is

\[
\begin{aligned}
U_{d,N}&=\left[\prod_{j<m}(b^{2^j}-a^{2^j})\right]
                    A_d^{\mathrm h}(a^N,b^N),\\
D_{d,N}&=b^{N-1}B_d^{\mathrm h}(a^N,b^N).
\end{aligned}
\tag{13}
\]

Both integers are odd. They are not assumed positive or relatively
prime. With \(S_d=\max(\|A_d\|_1,\|B_d\|_1)\),

\[
\begin{aligned}
\max(|U_{d,N}|,|D_{d,N}|)&\le S_dM^{(d+1)N-1},\\
v_2(\mathcal P(a/b)-Q_{d,N})&=2dpN+1,\\
v_2(\xi-\xi_{Q_{d,N}})&=2dpN+\nu.
\end{aligned}
\tag{14}
\]

**Quantitative rational-height theorem.** Define the binary length
\(\ell(C)=\lfloor\log_2 C\rfloor+1\) for a positive integer,
and put \(\mathcal B=\ell(C_{h,k})+18\). The target \(h/k\)
and the coded word disagree within

\[
\boxed{\max\{80p,6\mathcal B\}+\nu+1\text{ bits}.}
\tag{15}
\]

**Proof.** Equations (6)--(8) and (14) give

\[
|J|\le\tfrac12 C_{h,k}S_dM^{(d+1)N-1}
 <2^{\mathcal B}M^{(d+1)N-1}.
\]

Since \(M\le3^p\) and \(3^5<2^8\), the integer condition

\[
T:=5\mathcal B-8p-5\nu\le(2d-8)pN
\tag{16}
\]

implies \(|J|<2^{2dpN+\nu}\). If \(T\le72p\), use
\(N=1,d=40\), giving \(e+1=80p+\nu+1\).

Otherwise choose the largest dyadic \(N\) such that
\(72pN\le T\), and the smallest \(d\ge40\) satisfying
(16). Then \(T<144pN\), so \(d\le76\), inside the catalogue.
Minimality gives

\[
e=2dpN+\nu\le T+10pN+\nu
 \le\frac{41}{36}T+\nu
 <6\mathcal B+\nu.
\]

The finite agreement principle applied to \(e\) proves (15).
\(\square\)

This is an explicit rational-height bound for the stated class, not a
statement that arbitrary actual parity words have such approximants.

## 5. The original aperiodic word is excluded within 4L

Return to \(U=110,V=1110\), so

\[
p=7,\ s=5,\ a=128,\ b=243,\quad
\xi=-\frac{269}{115}-\frac{2}{27}\mathcal P(128/243).
\]

Let \(L\ge2241\) be an integer and let \(H\) be any integer with

\[
1\le |H|<3^{L+2}/32.
\tag{17}
\]

For a catalogue approximant (13), its seed approximant is

\[
\xi_{d,N}=-\frac{7263D_{d,N}+230U_{d,N}}{3105D_{d,N}},
\qquad v_2(\xi-\xi_{d,N})=14dN+2.
\tag{18}
\]

Clearing the odd denominator gives

\[
I=3105D_{d,N}H+7263D_{d,N}+230U_{d,N}.
\]

Using \(S_d<2^{19}\), \(10598<2^{14}\), and (17),

\[
\begin{aligned}
|I|
&\le \bigl[(3105|H|+7263)\|B_d\|_1+230\|A_d\|_1\bigr]
                 243^{(d+1)N-1}\\
&<2^{33}|H|\,243^{(d+1)N-1}\\
&<\boxed{2^{28}\,3^{L-3+5(d+1)N}.}
\end{aligned}
\tag{19}
\]

By \(3^5<2^8\), the integer condition

\[
\boxed{8L\le(30d-40)N-106}
\tag{20}
\]

implies \(|I|<2^{14dN+2}\): raise (19) to its fifth power and
compare \(140+8[L-3+5(d+1)N]\) with \(5(14dN+2)\).
Hence the words disagree among their first \(14dN+3\) bits.

To fit that disagreement into \(4L\), require also

\[
14dN+3\le4L.
\tag{21}
\]

For dyadic \(N\ge16\), conditions (20)--(21) hold throughout the
integer interval

\[
\boxed{\frac{7dN}{2}+1\ \le L\le
        \frac{(15d-20)N}{4}-14.}
\tag{22}
\]

**Interval-covering lemma.** The intervals (22), for
\(d=40,\ldots,80\) and dyadic \(N\ge16\), cover every integer
\(L\ge2241\).

**Proof.** The first interval begins at
\(7\cdot40\cdot16/2+1=2241\). For adjacent values of \(d\),
the preceding upper endpoint is at least the next lower endpoint
minus one exactly when

\[
(d-34)N\ge56,
\]

which holds for \(d\ge40,N\ge16\). Between successive dyadic
scales, the final upper endpoint at \(N\) is \(295N-14\), while
the first lower endpoint at \(2N\) is \(280N+1\). These also
leave no missing integer, since \(15N\ge14\). \(\square\)

**Theorem 2 (four-length mismatch).** For every integer \(L\ge2241\)
and every integer \(H\) satisfying (17), the parity itinerary of
\(H\) differs from the \(110/1110\) Thue–Morse word among its
first \(4L\) bits.

The theorem follows by selecting the interval (22), applying (19)--(20),
and using (21). It is a height theorem for all integers in the stated
range, not just for residual checkpoints.

**Corollary (all residual indices).** Set

\[
L_r=2\cdot3^r+1,\qquad
H_r=\frac{3^{L_r+2}+c_r}{64},\qquad
c_r=29\ (r\text{ odd}),\quad13\ (r\text{ even}).
\]

For every \(r\ge1\), the actual tail beginning at \(H_r\) differs
from the stated aperiodic word among its first \(4L_r\) bits.

For \(r\ge7\), \(L_r\ge4375>2241\), and
\(0<H_r<3^{L_r+2}/32\), so Theorem 2 applies. For \(r=1,\ldots,6\),
the checker constructs the complete integer \(H_r\), compares the
actual bits directly, and finds a mismatch within the first 32 bits,
in each case strictly before \(4L_r\).

## 6. Certificate, reproducibility, and remaining limitation

The finite catalogue is part of the proof. Its validity does not depend
on a general existence theorem for Padé approximants or on trusting a
symbolic solver. `verify_pade.py`, using only Python's standard library,
checks every assertion in (11) by exact integer arithmetic, including
the polynomial identity modulo two that controls the infinite error
tail. It also checks the cancelled rational identities for 540 binary
parameter/scaling combinations, selected exact 2-adic errors on both
sides of the real value one, the height inequalities, and the finite
residual exceptions.

Run:

```sh
python3 collatz_ordinal/rational_tail_progress/pade/verify_pade.py
```

The resulting `receipt.json` records all control parameters, exact error
valuations, constants, and source/certificate hashes. The optional
`generate_catalogue.py` reproduces the same 41 entries using the locally
installed SymPy formal-series approximant generator; its version and
source hash are recorded in the catalogue. Generation is unnecessary
for verification.

The original simple approximants, the universal rational-height bound,
and the sharper \(4L\) theorem have different roles. Cancellation
removes the previous density restrictions. The catalogue supplies
approximants at enough intermediate scales to avoid the factor-of-two
loss from one dyadic sequence. The final height comparison excludes
the specified word within the desired budget. None of these statements
asserts that every imbalanced actual word lies in the classified family,
or that a first mismatch supplies enough even steps to establish the
open odd-count bound.
