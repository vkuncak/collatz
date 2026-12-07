# Real-size equidistribution of exact source representatives

## Status and scope

This is a proved consequence of the project's all-conductor offset theorem and the new uniform positive fractional-moment lemma. The proof below is self-contained once those two established estimates are supplied. It concerns the distribution obtained by choosing a positive valuation composition uniformly. It does not say that a particular prescribed integer chooses a typical composition.

The ordinary integer sources are exact: every composition is assigned its least positive odd source representative, with the terminal oddness bit retained. The result therefore connects the arithmetic source filter to ordinary real size.

## 1. Exact source and endpoint

Let a be a positive composition of u into m parts, and put

    B_m = sum_(j=1)^m 3^(m-j)*2^(S_(j-1)),
    F_m = B_m/2^u,
    M=3^m, P=2^(u+1).

Let R(a) be the least positive odd representative of

    R(a) = 3^(-m)*(2^u-B_m) modP.

Thus 1<=R(a)<=P-1 and

    Y(a)=(3^m R(a)+B_m)/2^u

is a positive odd integer. The exact source-filter theorem implies that a is its actual first m Syracuse valuations.

Write X=R/P in (0,1). Let nu_(m,u) be its law under the uniform composition ensemble.

## 2. A precise CRT identity for source Fourier coefficients

The real source equation is

    R/P=(Y-F_m)/(2M).

Let inv2=(M+1)/2, the inverse of2 modulo M. Since Y is odd and Y=F_m modM,

    exp(2*pi*i*t*Y/(2M))
       =(-1)^t * chi_(m,t*inv2)(F_m)

for every integer t. Here chi is evaluated after reducing the dyadic rational modulo M. Consequently

    nuhat_(m,u)(t)
      =(-1)^t E[chi_(m,t*inv2)(F_m) * exp(-pi*i*t*F_m/M)].

This is an exact identity, not an approximation of a modular inverse by a real reciprocal.

Fix a compact K inside (kappa,infinity), kappa=log_2 3, and assume u/m in K. The fractional-moment lemma supplies theta in (0,1) and C_K such that E F_m^theta<=C_K uniformly. Therefore

    |nuhat(t)|
       <= |E chi_(m,t*inv2)(F_m)| + C_K*(|t|/M)^theta.

For 0<|t|<M, the first character has conductor3^j with j=m-v_3(t). The all-conductor estimate thus proves

    |nuhat(t)| <= C_(A,K)*[m-v_3(t)]^(-A)
                  +C_K*(|t|/3^m)^theta.

In particular, for every fixed epsilon in (0,1),

    sup_(1<=|t|<=3^((1-epsilon)m)) |nuhat(t)|
        <= C_(A,K,epsilon)*m^(-A)

for every A>0. The exponentially small moment error is absorbed in the displayed bound. The integer t can be highly divisible by3; the frequency cutoff still forces its conductor to be at least epsilon*m.

## 3. Elementary discrepancy lemma using a positive Fejer kernel

For a probability measure nu on the circle, write

    delta_H=max_(1<=|t|<=H)|nuhat(t)|.

For every H>=3 and every circular interval I,

    |nu(I)-length(I)| <= 5/sqrt(H+1)+4H*delta_H.

### Proof

Use the normalized nonnegative Fejer kernel

    K_H(x)=(1/(H+1))*(sin(pi*(H+1)x)/sin(pi*x))^2.

Its integral is one, and its Fourier coefficients are
`1-|t|/(H+1)` for |t|<=H and zero otherwise. Hence nu*K_H has a continuous density rho satisfying

    sup_x |rho(x)-1| <= 2H*delta_H.

For circular distance |x|<=1/2, the elementary sine bound gives

    K_H(x)<=1/[4(H+1)x^2].

Therefore the kernel mass outside distance eta is at most

    tau <= 1/[2(H+1)*eta].

Let I^eta be the circular eta-neighborhood of I, of length at most length(I)+2eta. Every point in I remains in I^eta after a shift of distance at most eta. Thus

    nu(I)*(1-tau) <= (nu*K_H)(I^eta)
                  <= length(I)+2eta+2H*delta_H.

Take eta=(H+1)^(-1/2). For H>=3, tau<=eta/2<=1/4. Rearranging and using `(1-tau)^(-1)<=2` gives

    nu(I)-length(I) <= 5eta+4H*delta_H.

Apply the same bound to the complementary circular interval for the reverse inequality. Half-open endpoint conventions cause no problem; the convolution has a continuous density, and the interval enlargement covers any boundary atoms.

## 4. Real-source equidistribution theorem

### Theorem

For every compact K inside (kappa,infinity) and every A>0,

    sup_(circular intervals I)
      |P(R(a)/2^(u+1) in I)-length(I)|
       <= C_(A,K)*m^(-A)

uniformly for u/m in K.

### Proof

Take H=floor(m^(2A+4)). For sufficiently large m this cutoff is at most3^(m/2). Apply the source Fourier bound with epsilon=1/2 and an exponent B>3A+5. Then H*delta_H=O(m^(-A-1)), while H^(-1/2)=O(m^(-A-2)). The discrepancy lemma proves the result. Finitely many smaller m are absorbed by increasing the constant.

This includes ordinary star discrepancy, but the circular-interval formulation is convenient because it is invariant under fixed translations. It gives exact-source counting in every ordinary interval within one period:

    #{a: R(a)/2^(u+1) in I}
      = length(I)*binom(u-1,m-1)
        +O_(A,K)(m^(-A)*binom(u-1,m-1)).

The source representatives can have strongly biased low binary digits while their normalized ordinary sizes become uniformly distributed. These are different observables, so there is no contradiction with the fixed-weight parity constraint.

## 5. Exact wrapped-source translation after partial conditioning

Use the companion partial-source notation: the original word has n parts,total s; h source bits have been retained; p actual valuations are completed before time h; m=n-p,u=s-h+1; and b is the adjusted suffix composition. Let R_a and R_b be the least positive odd exact-source representatives of the original and adjusted words.

The exact offset factorization gives the integer identity

    B_n(a)=2^(h-1)*B_m(b)+C,
    C=2^s*Delta
      =3^(m-1)*(3B_p+2^(T_p)-2^(h-1)).

Let P=2^(s+1), and let lambda be the residue of 3^(-m)*C modulo P. Division by3 here is performed modulo a power of two, even when the corresponding rational number is not an ordinary integer.

Subtract the two exact-source congruences to obtain

    3^p*R_a+lambda = 2^(h-1)*R_b modP.

Since s=(h-1)+u, division by P gives the pointwise identity on the circle

    {3^p*R_a/P} = R_b/2^(u+1)-lambda/P mod1.

Thus the WRAPPED conditional source coordinate is exactly a circle translate of the adjusted source law. If u/m belongs to a compact supercritical interval, its interval discrepancy is O_(A,K)(m^(-A)) for every A.

This does not imply unwrapped equidistribution of R_a/P when p>0. Multiplication by3^p on the circle is not injective, and the distribution among its branches has not been controlled. If p=0, the identity is a translation and does give the unwrapped conditional conclusion.

### A valid ordinary-interval upper bound

For any ordinary interval J of normalized source coordinates, the image under multiplication by3^p has circular length at most min(1,3^p*length(J)). Consequently

    P(R_a/P in J | retained source bits)
      <= min(1,3^p*length(J))+C_(A,K)*m^(-A).

This is an upper bound, not unwrapped equidistribution. It gives a useful source-dependent estimate for intervals shorter than3^(-p), without imposing the remaining exact-source bits.

## 6. Unwrapped equidistribution after logarithmic source precision

The companion logarithmic-precision theorem supplies a stronger conclusion when the number of retained source bits grows only logarithmically. Fix a compact K inside (kappa,infinity) and D>=0. Suppose s/n belongs to K and

    h-1 <= D log(n+1).

Then, uniformly over all nonempty odd source fibers E_h(z),

    sup_(circular intervals I)
      |P(R_(n,s)/2^(s+1) in I | E_h(z))-length(I)|
       <= C_(A,K,D) n^(-A)

for every fixed A>0. All these fibers are nonempty for sufficiently large n.

This controls the UNWRAPPED coordinate. The exact CRT identity from Section 2 applies with the original n,s and conditional expectation. Write F_n=Delta+F_m(b) and factor the deterministic unit-modulus real phase exp(-pi*i*t*Delta/3^n) outside the expectation. Replacing the remaining factor exp(-pi*i*t*F_m(b)/3^n) by one costs at most

    C*(|t|/3^n)^theta E F_m(b)^theta.

For large n, p<=h-1=O_D(log n), m=n-O_D(log n), u=s-O_D(log n), and u/m remains in a fixed compact interval above kappa. The moment is uniformly bounded. The modular factor now has conductor 3^(n-v_3(t)), at which the companion logarithmic-precision theorem gives rapid decay through the full depth n. The same frequency cutoff and Fejer proof establish the conclusion. Finitely many smaller n are absorbed into the constant whenever the conditional event is nonempty.

The exact conditional counting statement is

    #{a in E_h(z): R_(n,s)(a)/2^(s+1) in I}
      = length(I)*binom(s-h,m-1)
        +O_(A,K,D)(n^(-A)*binom(s-h,m-1)).

The companion all-conductor extension has been independently reviewed: its new input is the nonnegative pair-splitting majorant after deleting the at most O(log n) pair factors touched by the source event. The exact cylinder probability is at least c_K^(h-1), so both costs are polynomial and may be absorbed by increasing the requested damping order. The proof does not divide an oscillating unconditional Fourier average by the event probability.

## 7. Why this does not yet exclude a prescribed source

The discrepancy error is additive. A singleton actual source can have probability exactly the reciprocal of the composition count, which is exponentially small in m and is consistent with every displayed polynomial error bound. Uniformity of ordinary source size therefore supplies a new quantitative arithmetic interface, but does not identify the actual completion of H_r as typical or prove it descends.

No literature-priority claim is made for this consequence. It is new to this project's argument.

## Independent review and finite audit

The exact CRT phase, positive-kernel discrepancy lemma, wrapped translation, ordinary-interval upper bound, and quantifiers have passed independent reviews by both companion agents. The logarithmic all-conductor extension was independently checked against the established nonnegative damping lemma, whose epsilon is fixed by K independently of the desired decay order.

The exact checker `verify_source_equidistribution.py` covers totals up to 13 and lengths up to 6. Its receipt records 4,095 exact-source/CRT phase identities, 47,437 wrapped source congruences (including 17,296 even-censor cases), 63 injective source maps, 16,299 partial-source fibers, and 126,164 hypergeometric counting identities. These are finite exact checks of identities, not evidence establishing the analytic asymptotic decay.
