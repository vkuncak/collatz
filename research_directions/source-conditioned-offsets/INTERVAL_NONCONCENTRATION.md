# Exponentially short modular progressions and integer endpoint windows

## Status and input

These deductions use the established all-conductor estimate for fixed-total compositions. Let a be uniform on positive compositions of s into n parts, with s/n in a fixed compact interval K inside `(log_2 3,infinity)`. For each 1<=j<=n and primitive character at modulus 3^j, the established estimate is

    |E exp(2*pi*i*xi*[F_n(a)]_(3^j)/3^j)| <= C_(A,K) j^(-A)

for every fixed A>0. The constants are uniform in n,s,j and xi subject to those hypotheses.

The results below are stronger than bounds for polynomial-size sets of residues: the progression can contain exponentially many residues. They do not assert full total-variation smoothing or membership of a specified actual word in a typical set.

## 1. Modular arithmetic progressions of exponentially short cardinality

### Theorem

Fix epsilon in (0,1). Uniformly for n>=k>=1, for every arithmetic progression

    I = {a+d*t mod3^k : 0<=t<ell}

whose displayed residues are distinct and whose cardinality satisfies

    ell <= 3^((1-epsilon)*k),

one has

    P([F_n]_(3^k) in I) <= C_(A,K,epsilon) k^(-A)

for every A>0. The step d need not be a unit. In particular this includes cyclic intervals and all their unit dilates.

### Proof

Put M=3^k and use the normalized Fourier coefficients

    hat(1_I)(xi) = (1/M) sum_(x in I) exp(-2*pi*i*xi*x/M).

They satisfy the two bounds

    |hat(1_I)(xi)| <= ell/M,
    sum_(xi modM) |hat(1_I)(xi)| <= 2+log M.

For a unit step, the second follows from the geometric-series formula, using

    |sum_(t=0)^(ell-1) exp(-2*pi*i*xi*t/M)|
      <= min(ell, 1/|sin(pi*xi/M)|)

and `sin(pi*r/M)>=2*r/M` for `1<=r<=M/2`. Pair the frequencies xi and M-xi and sum the harmonic bound. Translation has no effect on absolute values, and unit dilation permutes frequencies.

For a general step let g=gcd(d,M) and Q=M/g, the additive order of d. The assumption of distinct residues gives ell<=Q. As xi ranges modulo M, each frequency modulo Q occurs g times in the progression sum. The normalized Fourier l1 norm is therefore exactly the corresponding normalized l1 norm of an ordinary interval in Z/QZ. It is at most 2+log Q<=2+log M. The case Q=1 is the singleton case.

Set J=floor(epsilon*k/2). There are exactly 3^J characters of conductor at most 3^J, including the trivial character. Their contribution to Fourier inversion is at most

    3^J * ell/M <= 3^(-epsilon*k/2).

All other characters have conductor 3^j with j>J and hence j>epsilon*k/2. Apply the established bound with exponent B to their distributional Fourier coefficients, and use the l1 bound for the progression indicator. Their total contribution is at most

    C_(B,K) (epsilon*k/2)^(-B) (2+k*log3).

Choosing B>A+1 proves the result. No exponential number of pointwise probability bounds is summed.

The same argument applies to a union of at most k^C such progressions, after increasing the Fourier exponent by C.

## 2. After a partial dyadic source filter

Use the exact factorization proved in the companion partial-source proof. A q-bit odd source cylinder fixes a q-bit parity prefix with k_0 ones. For a nonempty fiber among length-n,total-s words, put

    m=n-k_0+1,
    u=s-q+1.

The conditional ensemble is in bijection with uniform positive compositions of u into m parts, and

    F_n = F_m(transformed word)+Delta,

where Delta is a deterministic dyadic rational. Thus if u/m stays in a compact interval K above log_2 3, the progression theorem applies to the conditional law modulo 3^j for every j<=m. Translation by Delta only translates the target progression.

This conclusion does not divide by the probability of the source cylinder. The exact factorization handles even exponentially rare partial filters.

## 3. A source-dependent integer endpoint-window estimate

Fix a positive odd integer y0 in that dyadic source cylinder. For each composition define the formal endpoint

    Y(a) = 3^n*2^(-s)*y0+F_n(a).

Let I be any interval of W consecutive integers, where

    W <= 3^((1-epsilon)*j),   j<=m.

Then, under the partial-source composition law,

    P(Y(a) is an integer in I)
       <= C_(A,K,epsilon) j^(-A).

The same bound holds with the stronger requirement that the word is the actual Syracuse word from y0 and that its endpoint lies in I.

### Proof

All quantities are dyadic rationals, so reduction modulo 3^j is defined. Since j<=m<=n,

    [Y(a)]_(3^j) = [F_n(a)]_(3^j).

If Y(a) is an integer in I, its residue belongs to the cyclic interval obtained by reducing I modulo 3^j. The progression theorem, followed by the deterministic translation from the partial-source factorization, gives the bound. Exact Syracuse admissibility is a subset of the event just bounded.

This conclusion is an upper bound on the JOINT event of integrality and a short endpoint window. It does not bound the probability of the window after fully conditioning on the actual source.

### Why the integrality condition matters

For unrestricted real affine endpoints, a real interval of width W corresponds to a numerator interval of width 2^u W after removing the partial source. Such a convex hull may be longer than the relevant modulus. For integer endpoints, however, the possible numerators lie in an arithmetic progression of cardinality W. Replacing that progression by its convex hull would discard the useful information and give a false scale obstruction.

## 4. Deterministic counting form and its limit

Let M0=binom(s-q,n-k_0) be the exact cardinality of the partial-source fiber. The theorem bounds the number of its words that are admissible at y0 and end in the integer window by

    C_(A,K,epsilon) j^(-A) M0.

Admissibility at a fixed source already allows at most one word. The new estimate becomes a deterministic exclusion only if its explicit right side is strictly below one. In the compact supercritical regime, log M0 = m*h(u/m)+O(log m), with h positive, while the available bounds decay polynomially in j<=m. Consequently the present asymptotic estimate does not by itself reach the one-word scale on any sequence with m tending to infinity.

The fact that a bound holds for every fixed A does not justify choosing A with m while ignoring C_A. An additional exponential estimate, a much smaller candidate family, or a source-specific arithmetic cancellation would be needed for that upgrade.

The useful new interface is nevertheless concrete: a source-dependent bad-event majorant expressible as polynomially many short integer endpoint windows (or translated/dilated residue progressions) has superpolynomially small mass even after a macroscopic partial dyadic source filter, provided the residual mean remains supercritical. Whether the actual residual obstruction admits such a majorant with enough quantitative gain remains open.
