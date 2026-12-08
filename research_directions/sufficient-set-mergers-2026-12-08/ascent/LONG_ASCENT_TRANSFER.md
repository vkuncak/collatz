# Long initial ascents: exact baseline and a transfer-exponent obstruction

Date: 8 December 2026. This is the secondary actual-integer test suggested
by the user. The main direction remains smaller mergers inside 20 modulo
27. The proposed relative descent theorem at time 2b is **not proved**.

Use the shortcut map T and put kappa=log_2(3). For integers 0<=h<=b,
define the finite sample

\[
 A_{b,h}=\{n\in[2^b,2^{b+1}):n\equiv-1\pmod{2^h}\}.
\]

It has exactly N=2^(b-h) members, parametrized without an endpoint error by

\[
 n=2^h a-1,\qquad N+1\le a\le2N.
 \tag{1}
\]

The first h steps are odd and

\[
 T^h(n)=3^h a-1.
 \tag{2}
\]

All proportions below are relative to this sample, not to the ambient
integers. Reaching a value below the input is different from reaching 1.

## 1. The exact free-digit window

The first b parity bits are in bijection with the input residue modulo
2^b. One elementary proof appends one bit at a time: two lifts differing
by 2^j have identical first j parities and their j-th iterates differ by
an odd multiple of one, so their next parities differ. Conditioning the
first h bits to be one leaves all 2^(b-h) suffixes once each. Therefore,
for h<=t<=b, the number O_t of odd steps has the exact distribution

\[
 O_t=h+\operatorname{Bin}(t-h,1/2).
 \tag{3}
\]

The affine iterate formula is

\[
 T^t(n)=3^{O_t}\bigl(n/2^t+r_t\bigr),\qquad 0\le r_t<1.
 \tag{4}
\]

For completeness, r_0=0. An even next step sends r to r/2; an odd
next step sends r to r/2+1/(2*3^(O_t+1))<=r/2+1/6. Thus the upper
bound in (4) follows directly by induction. Nonnegative additive terms
also give T^t(n)>=3^(O_t)n/2^t.

### Proposition 1. A sharp exponential threshold at time b

Fix 0<=alpha<1 and put h=floor(alpha b). If

\[
 \alpha<\alpha_0:=\frac2\kappa-1,
 \tag{5}
\]

all but an exponentially small relative fraction have T^b(n)<n. If
alpha>alpha_0, only an exponentially small relative fraction ever
descend below n by time b. Constants in these statements may depend on
the fixed strict distance from alpha_0. No assertion at equality is made.

**Proof.** At t=b the mean in (3) is (b+h)/2. Below (5) this lies a
positive constant times b below b/kappa. With exponentially high
probability, O_b is still a positive constant times b below b/kappa,
by the elementary binomial tail bound. Since n>=2^b, (4) gives

\[
 T^b(n)<2\,3^{O_b}n/2^b<n
\]

for all sufficiently large b on that event.

For the other direction, no descent occurs during the first h odd
steps. At h<t<=b, descent requires O_t<t/kappa by the lower bound
in (4). Its distance below the mean is

\[
 \frac{t+h}{2}-\frac{t}{\kappa}
 =\frac h2-\left(\frac1\kappa-\frac12\right)t
 \ge\frac{b+h}{2}-\frac b\kappa.
\]

For alpha>alpha_0, this is at least delta b for a fixed delta>0
and large b. The binomial lower-tail bound is at most
exp(-2 delta^2 b^2/(t-h))<=exp(-2 delta^2 b). Sum over at most b
possible times. A polynomial factor does not change exponential
decay. QED.

The binomial tail bound used here follows, for example, by applying
Markov's inequality to exp(s(Bin(m,1/2)-m/2)), using
cosh(s/2)<=exp(s^2/8), and optimizing s. Thus (5) is independent of
any later progression-transfer theorem.

## 2. The proposed deadline and an elementary fixed-translate bound

The proposed theorem fixes h=floor(b/3) and asks whether the fraction
that has not descended below its own n by time 2b tends to zero.
Write

\[
 A=\frac{2+\kappa}{3},\qquad m=T^h(n)=3^h a-1.
\]

Uniformly in (1), log_2(m)=Ab+O(1). The remaining time is
q=2b-h=5b/3+O(1). A typical-growth upper estimate

\[
 T^q(m)\le(\sqrt3/2)^q m^{1+\epsilon}
 \tag{6}
\]

would imply descent for these inputs provided

\[
 0<\epsilon<\epsilon_0
 :=\frac{12-7\kappa}{2(2+\kappa)}.
 \tag{7}
\]

Indeed log_2(T^q(m)/n) is bounded above by

\[
 \left(\frac{7\kappa-12}{6}+\epsilon A\right)b+O(1).
 \tag{8}
\]

The constants are approximately alpha_0=0.2618595,
A=1.1949875 and epsilon_0=0.1262583. Positivity of epsilon_0 follows
exactly from 3^7<2^12. These approximations are descriptive; the
proof uses the displayed symbolic inequalities.

### Proposition 2. Transfer for this one translate

Let G be a fixed set of good positive integers with an exceptional-count
bound

\[
 \#([1,X]\setminus G)\le C X^{1-D},\qquad 0<D\le1.
 \tag{9}
\]

For h=floor(b/3), the fraction of inputs (1) with 3^h a-1 outside G
is at most

\[
 O\left(2^{-\gamma b}\right),\qquad
 \gamma=\frac{D(2+\kappa)-\kappa}{3},
 \tag{10}
\]

when gamma>0. Thus the direct ambient-count application works if

\[
 D>\frac{\kappa}{2+\kappa}\simeq0.4421141.
 \tag{11}
\]

**Proof.** The map a -> 3^h a-1 is injective, and its maximum is at
most 2^(Ab+O(1)). Divide the total ambient exceptional bound at that
maximum by the sample size 2^(2b/3+O(1)). The exponent is
A(1-D)-2/3=[kappa-D(2+kappa)]/3. QED.

This argument needs just one translate at each b. It asserts no
equidistribution of exceptional values in the progression. If G
supplies (6) at the needed q, (7) and (11) together give a conditional
proof of the proposed relative descent theorem. The required good set
with these properties has not been constructed.

## 3. What Inselmann's stated transfer lemma requires here

Primary source: Manuel Inselmann, *An Approximation of the Collatz Map
and a Lower Bound for its Average Total Stopping Time*,
[arXiv:2402.03276v3](https://arxiv.org/html/2402.03276v3#S2), version
dated 13 August 2024; Definition 2.6 and Lemma 2.13. The stated lemma
starts with (9) and transfers the good property simultaneously to
3^k M+i for all k<=eta log_3 M and 0<=i<K*3^k. Its resulting
exponent is D(1+eta)-2eta, and it requires eta<D/(2-D).

Our translate is exactly

\[
 3^h a-1=3^h(a-1)+(3^h-1).
\]

Here M=a-1 has log_3 M=(2/(3 kappa))b+O(1). To include k=h for
all sufficiently large b, choose eta>kappa/2. There exists such an
eta below D/(2-D) precisely when

\[
 D>\frac{2\kappa}{2+\kappa}\simeq0.8842282.
 \tag{12}
\]

The positive exponent then gives a relative estimate on the comparable
interval for M. This is a quantifier calculation for a particular use
of the stated lemma, not an assertion that every application of that
paper requires (12). The weaker condition (11) is enough for this one
translate, since it does not ask for all translates simultaneously.

The source's natural-density conclusion alone supplies neither of
these explicit exceptional exponents. No audit of the complete
preprint, or relative sparse-sample theorem from it, is claimed here.

## 4. A uniform growth set cannot have the needed exponent

There is a further exact obstruction to the naive application of (6).
Let G_epsilon be any set on which the upper estimate

\[
 T^t(m)\le C_0(\sqrt3/2)^t m^{1+\epsilon}
 \tag{13}
\]

holds for every integer 0<=t<=floor(log_2 m), with one fixed C_0>0.
Any longer uniform approximation window includes this one.

### Proposition 3. Exceptional exponent forced by initial odd runs

If 0<epsilon<kappa/2 and G_epsilon satisfies (9), then

\[
 D\le\frac{2\epsilon}{\kappa}.
 \tag{14}
\]

**Proof.** Choose any theta strictly between 2epsilon/kappa and 1.
For each large integer B put j=ceil(theta B). There are exactly
2^(B-j) integers m in [2^B,2^(B+1)) with m=-1 mod2^j. They have
j consecutive odd steps, so

\[
 T^j(m)=(3/2)^j(m+1)-1\ge(3/2)^j m.
\]

The ratio of this lower bound to the right side of (13) is at least
3^(j/2)/(C_0*2^(epsilon(B+1))), which tends to infinity because
theta*kappa/2>epsilon. Also j<=B for large B. All these inputs
are therefore exceptional. Comparing 2^(B-j) with
C*2^((B+1)(1-D)) from (9) gives D<=theta. Let theta decrease to
2epsilon/kappa. QED.

For every epsilon allowed by (7), the upper bound in (14) is
strictly **below** the threshold in (11):

\[
 \frac{2\epsilon}{\kappa}
 <\frac{12-7\kappa}{\kappa(2+\kappa)}
 <\frac{\kappa}{2+\kappa}.
 \tag{15}
\]

The second inequality is equivalent to kappa^2+7kappa-12>0;
it follows already from kappa>3/2, or 3^2>2^3. Thus a uniform
growth set with sufficiently small error for (8) cannot have the
ambient exceptional exponent needed by this direct counting method.
In particular, replacing a missing relative estimate by an unspecified
positive density exponent cannot prove the proposed theorem.

This is a limitation of the **specified transfer argument**. It does
not refute relative descent by time 2b. A tailored progression estimate,
an estimate only at the relevant deadline, or an argument exploiting
the already prescribed initial run could avoid the obstruction. No
claim is made that all methods in the cited preprint fail.

## 5. Reproduced finite calibration

Exhaustive integer iteration with the shortcut map and the exact sample
(1) gives:

| b | h | Inputs | No descent by b | No descent by 2b |
|---:|---:|---:|---:|---:|
| 18 | 6 | 4,096 | 2,224 | 699 |
| 24 | 8 | 65,536 | 36,825 | 9,518 |
| 30 | 10 | 1,048,576 | 652,148 | 146,413 |

The first two 2b counts reproduce the user's supplied calibration.
The last is one additional finite sample. All trajectories are stopped
as soon as they first fall below their own start, or at the stated
deadline. These counts do not establish an asymptotic trend or the
proposed limit. They also do not concern the exceptional pure Mersenne
subsequence alone.

The companion checker independently verifies finite parity bijections,
the exact conditional binomial counts, initial ascent identities, and
the three exhaustive counts. The uniform propositions above have
separate proofs; no sampling result is substituted for them.
