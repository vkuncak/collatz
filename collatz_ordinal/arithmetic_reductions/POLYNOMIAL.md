# Polynomial source margins and a ternary-depth barrier for later mergers

This note treats two complete inverse phases and mergers into an initial
odd run. It keeps the integrality conditions separate from real polynomial
inequalities. Its new universal result is a lower bound on the odd depth
of **any** inverse word merging at such a checkpoint, followed by a
strengthening using explicitly checked finite paths. It does not prove
that two phases suffice, or that the residual family has smaller sources.

Use the unrestricted shortcut map

\[
C(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd}.\end{cases}
\]

The source is compared with the original target \(N\), even when its
common checkpoint is larger. The prior direct-ancestry lift is in
[`../retained_target_progress/ancestry/NOTE.md`](../retained_target_progress/ancestry/NOTE.md);
the prior one-phase checkpoint window is in
[`../retained_target_progress/generator/FORWARD_WINDOW.md`](../retained_target_progress/generator/FORWARD_WINDOW.md).

## 1. Two complete phases: integer cofactors first

Let the target checkpoint \(Y>1\) be odd. Write the chronological inverse
word as \(Q=1^a0^b1^c0^d\), where all four exponents are positive. Put

\[
A=2^a,\quad B=2^b,\quad E=2^c,\quad D=2^d,
\qquad U=3^a,\quad V=3^c.
\]

The exact cofactor parametrization is

\[
Vt=DY+1,\qquad z=Et-1,\qquad Uu=Bz+1,\qquad m=Au-1.       \tag{1}
\]

Here \(t,u\) must be positive odd integers. These conditions are
equivalent to the actual two complete maximal phases

\[
m\xrightarrow{1^a0^b}z\xrightarrow{1^c0^d}Y.
\]

Indeed, the odd run from \(Au-1\) ends exactly after \(a\) steps at
\(Uu-1=Bz\); because \(z\) is odd, its next even run has exactly
\(b\) steps. The second phase is identical. Thus no parity or maximality
condition is inferred just from a real inequality.

Eliminating the cofactors gives

\[
J=BEDY+BE-V(B-1),\qquad
m+1=\frac{AJ}{UV}.                                    \tag{2}
\]

The single congruence

\[
\boxed{UV\mid J}                                     \tag{3}
\]

is equivalent to the two divisibilities in (1). Reduction modulo \(V\)
first gives \(V\mid DY+1\), because \(BE\) is coprime to three.
Then \(J/V=BEt-(B-1)=Bz+1\), which supplies the other divisibility.
Positivity and oddness of both cofactors follow from \(Y>0\) and
\(a,b,c,d\ge1\). In particular, (3) defines one target residue class
modulo \(3^{a+c}\), with oddness imposed separately.

## 2. The polynomial source margin

The exact denominator-cleared comparison with the retained target is

\[
\boxed{M(N,Y)=UV(N+1)-AJ=UV(N-m).}                    \tag{4}
\]

Once (3) is established, \(m<N\) is equivalent to \(M>0\), and also
to \(M\ge UV\), since \(N-m\) is an integer. This is a polynomial
identity in the displayed power variables, \(N\), and \(Y\).

Suppose the first \(p\ge0\) steps from \(N\) are odd, and use

\[
Y_p=\left(\frac32\right)^p(N+1)-1.
\]

For two complete inverse phases \(Y_p\) must be odd. Put
\(s=a+c\) and \(k=a+b+c+d\). Substitution in (4) yields

\[
\begin{split}
2^pM(N,Y_p)&=K(N+1)+H,\\
K&=2^p3^s-2^k3^p,\\
H&=2^{p+a}\left[2^{b+c}(2^d-1)+3^c(2^b-1)\right]>0.
\end{split}                                           \tag{5}
\]

This already supplies exact polynomial positivity certificates:

* If \(K>0\), every positive target satisfying the arithmetic guard
  has \(m<N\).
* If \(K<0\), the exact condition is the finite bound
  \(N+1<H/(-K)\).
* The case \(K=0\) is impossible: equality of the powers forces
  \(s=p=k\), whereas \(k=s+b+d>s\).

For fixed phase parameters the margin is affine, so a general
sum-of-squares solver is unnecessary. Its possible use is in proving
parameter-family inequalities after exact congruences and cofactor
conditions have been retained. Replacing those conditions by a real
relaxation changes the problem.

## 3. New odd-depth bound at every initial odd checkpoint

The next result is not restricted to two phases.

**Theorem 1 (checkpoint ternary-depth bound).** Let \(N>1\) be odd,
and suppose its first \(p\ge1\) shortcut steps are odd. Let \(S\ge0\)
be an integer with \(N\equiv1\pmod{3^S}\). If a positive integer
\(m<N\) reaches \(Y_p=C^p(N)\) along an actual word \(Q\), and \(s\)
is the number of odd steps in \(Q\), then

\[
\boxed{s>p+S.}                                      \tag{6}
\]

The target checkpoint may be even; only the source target \(N\) and
its stated initial odd prefix are assumed. The special two-complete-phase
application additionally has an odd endpoint.

**Proof.** Let \(k=|Q|\). For a positive start \(x\), any prescribed
\(j\)-bit affine word has value at most
\((3/2)^j(x+1)-1\): at each positive value, the odd affine branch is
larger than the even branch. If \(k\le p\), applying this to \(m<N\)
contradicts the value of \(Y_p\). Thus \(k>p\).

Suppose \(s\le p+S\), and define

\[
\alpha=2^{k-p}3^{p-s},\qquad
m_1=m-\alpha(N-1),\qquad
\eta_p=2(3/2)^p-1.                                   \tag{7}
\]

The ternary hypothesis makes \(m_1\) an integer. Moreover
\(m_1\equiv m\pmod{2^{k-p+1}}\), because \(N-1\) is even and
the only denominator being cancelled is odd. Write
\(h=k-p+1\). The first \(h\) parity bits of \(Q\) are therefore
actual at \(m_1\), including when \(m_1\) is nonpositive; here extend
the parity-defined shortcut map to all integers. Affine substitution gives

\[
F_Q(m_1)=\eta_p.                                     \tag{8}
\]

There remain exactly \(p-1\) formal affine bits after the actual
prefix. If \(m_1\le0\), that actual prefix ends at a nonpositive
integer: the shortcut map preserves nonpositivity on integers. By
monotonicity of both affine branches, any \(p-1\)-bit suffix from a
nonpositive value is at most its maximum value from zero,
\((3/2)^{p-1}-1\). This is less than \(\eta_p\), contradicting (8).
Thus \(m_1\ge1\).

Now \(m=m_1+\alpha(N-1)<N\) forces \(\alpha<1\). If
\(F_Q(x)=(3^sx+\beta_Q)/2^k\), with \(\beta_Q\ge0\), (8) also gives

\[
m_1=\alpha\left(2-(2/3)^p\right)-\frac{\beta_Q}{3^s}
<2\alpha<2.
\]

Consequently \(m_1=1\). Its actual \(h\)-bit prefix ends at one
or two. The largest possible value after the remaining \(p-1\) bits
is exactly \(\eta_p\), attained only when the prefix ends at two
and every remaining bit is odd. (For \(p=1\) the suffix is empty and
the endpoint is two.) Thus

\[
Q=(10)^t1^p,\qquad k=2t+p,\qquad s=t+p
\]

for some \(t\ge0\). Equation (7) gives
\(\alpha=(4/3)^t\ge1\), the final contradiction. QED.

The formal suffix in this argument is used only for an affine upper
bound. It is not asserted to be an actual integer path from \(m_1\).

## 4. Strengthening by finite first-hit certificates

**Theorem 2 (finite certificates strengthen the checkpoint bound).**
Fix an integer \(R\ge1\), put

\[
c_R=(3/2)^R,\qquad K_R=\lceil2c_R\rceil-1,
\]

and supply a verified first-hit path to one for every integer
\(1\le a\le K_R\). Let its shortcut length and odd count be
\(k_a,h_a\), and define

\[
H_R=\max_{1\le a\le K_R}h_a,\qquad
\mu_R=\min_{1\le a\le K_R}2^{k_a-2h_a}>0.             \tag{9}
\]

Under the hypotheses of Theorem 1, suppose also \(S\ge\max(1,H_R)\) and

\[
\boxed{\mu_R4^S>c_R3^S+\frac{\max(c_R-2,0)}2.}        \tag{10}
\]

Then every smaller source reaching \(Y_p\) uses at least

\[
\boxed{s\ge p+S+R+1}                                \tag{11}
\]

odd steps. Condition (10), once true, remains true for every larger \(S\).

**Proof.** Theorem 1 handles \(s\le p+S\). For a contradiction
suppose \(s=p+S+r\), with \(1\le r\le R\), and cut \(Q\) just
after its \(r\)-th odd step. Call the value there \(x\), and the
remaining word \(v\). Its odd count is \(p+S\), so \(|v|>p\).
An odd step
multiplies \(x+1\) by \(3/2\), and an even step does not increase it.
Therefore

\[
x+1\le(3/2)^r(m+1)\le c_RN.                         \tag{12}
\]

Repeat the lift (7)--(8) for \(v\):

\[
a=\operatorname{Inv}_v(\eta_p),\qquad
x=a+\alpha(N-1),\qquad
\alpha=\frac{2^{|v|-p}}{3^S}.
\]

It is integral and positive by the same valid-prefix/nonpositive-invariance
argument. The affine endpoint identity gives \(a<2\alpha\).
Together with (12), this implies

\[
a<\frac{2(c_RN-1)}{N+1}<2c_R,
\qquad 1\le a\le K_R.                               \tag{13}
\]

The actual prefix of \(v\) of length \(|v|-p+1\) contains at least
\(S+1\) odd bits. Since \(S\ge h_a\), it must have reached one
along the supplied first-hit path. Its endpoint is therefore one or two.
The equality argument in Theorem 1 forces endpoint two and an all-odd
suffix of length \(p-1\). The actual prefix consists of that first-hit
path followed by \((10)^{S-h_a}1\). Hence

\[
|v|=k_a+2(S-h_a)+p,\qquad
\alpha=2^{k_a-2h_a}(4/3)^S\ge\mu_R(4/3)^S.           \tag{14}
\]

On the other hand, (12) and \(a\ge1\) give

\[
\alpha\le c_R+\frac{c_R-2}{N-1}
\le c_R+\frac{\max(c_R-2,0)}{2\cdot3^S},              \tag{15}
\]

using oddness and \(N\equiv1\pmod{3^S}\). Equations (14)--(15)
contradict (10). Persistence follows by multiplying the strict inequality
by four; both terms on its right grow no faster than that. QED.

For the concrete choice \(R=16\), the checker verifies all 1,313
finite first-hit paths and obtains

\[
K_{16}=1313,\qquad H_{16}=66,\qquad\mu_{16}=2^{-17}.
\]

The minimum is attained at \(a=871\), with \((k_a,h_a)=(113,65)\),
and \(a=1161\), with \((k_a,h_a)=(115,66)\). The maximum odd count
is 66. The exact rational inequality (10) holds at \(S=66\), hence
for all \(S\ge66\). This is a finite dependency of the theorem, not
an assumption that unspecified positive inputs converge.

## 5. Consequences for the residual family

Put

\[
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1,\qquad r\ge1.
\]

The elementary lifting-the-exponent identity gives
\(v_3(N_r-1)=r+1\). Every initial odd checkpoint
\(Y_p=C^p(N_r)\), \(1\le p<L_r\), therefore satisfies:

\[
\begin{array}{ll}
s(Q)\ge p+r+2,& r\ge1,\\[2pt]
s(Q)\ge p+r+18,& r\ge65.
\end{array}                                          \tag{16}
\]

For two complete inverse phases this means \(a+c\) obeys these
bounds. The result permits any number of phases and initial even steps
in \(Q\); it is not a bounded-template experiment.

In particular, a proposed initial-checkpoint construction with uniformly
bounded surplus \(s(Q)-p\le B\) fails for every sufficiently large
\(r\) (already for \(r\ge B-1\), with \(r\ge1\)). This rules out
a concrete tempting strategy: adding a fixed odd-depth allowance to an
arbitrarily long initial forward odd prefix. The inverse budget must
grow with the ternary closeness of the original target to one.

The bound does not exclude mergers after the initial odd run. Nor does
it show that the allowed budgets yield an ancestor. A search can use it
as an exact rejection condition before carrying out cofactor tests.

## 6. Exact checks and their scope

Run from the repository root:

```sh
python3 collatz_ordinal/arithmetic_reductions/polynomial_certificates.py
```

The script emits a JSON summary and makes no file changes. It checks
the two-phase cofactor equivalence and polynomial margins by exact integer
arithmetic, verifies actual maximal phases independently, and compares
the checkpoint odd-depth bound against elementary trajectories on a
specified finite domain. It independently constructs all 1,313 auxiliary
first-hit paths, checks their affine endpoint identities, and verifies
the exact rational strengthening inequality. The optional
`--include-auxiliary` flag includes every auxiliary parity word in the
JSON output so the finite dependency can be archived.

The universal claims are the proofs above. The finite checks do not
establish universal coverage, and no polynomial ranking of all Collatz
steps or new Lean declaration is asserted.
