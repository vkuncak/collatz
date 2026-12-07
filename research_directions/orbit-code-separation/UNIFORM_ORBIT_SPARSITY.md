# An elementary uniform sparsity bound for a single Collatz orbit

## Status and relation to the literature lead

The proof below is self-contained from elementary parity coding. Uniform orbit sparsity has classical published background: Garcia and Tal, *A note on the generalized 3n+1 problem*, Acta Arithmetica 90 (1999), 245--250, DOI [10.4064/aa-90-3-245-250](https://doi.org/10.4064/aa-90-3-245-250), equation (6) and Corollary 1. Their displayed bound, using a Heppner input, already yields a uniform power times logarithm estimate for every infinite orbit, and hence reciprocal summability. The complete primary paper at the DOI above was inspected directly. We do not separately import or audit Heppner's theorem here.

The explicit elementary version below also handles finite and eventually periodic orbit sets uniformly. It supplies the orbit-set sparsity property used as input (B1) in Section 9 of [rStation paper 19, v2](https://rstation.ai/problems/collatz/papers/19), where the input is attributed to Leen. We have not audited Leen's original proof and make no priority claim. None of the canonical trace, inverse-law, synchronization, or stationary-distribution assertions is used below.

Let C be the shortcut Collatz map on the positive integers:

    C(x)=x/2 for even x,   C(x)=(3x+1)/2 for odd x.

An orbit set means the set of distinct values in one forward trajectory. Any subset of such a set is also covered by the statements below. A union of arbitrarily many unrelated orbit sets is not covered.

## Theorem

Put

    theta=39/40,
    alpha=3^(3/5),   tau=2^(39/40),
    C0=6/[1-alpha/tau]+3.

For every orbit set O, every real b>=0, and every real M>=1,

    #(O intersect [b,b+M)) <= C0*M^theta.

The constant is independent of the starting value, the orbit, the interval location, and its length. The proof does not assume that the orbit converges or that its actual parity bits are random.

## 1. Synchronous multiplicity on one orbit

For every integer k>=0, the restriction of C^k to O has fibers of size at most k+1.

If the trajectory never repeats, index its distinct values x_0,x_1,...; equality C^k(x_i)=C^k(x_j) means x_(i+k)=x_(j+k), so i=j.

Otherwise the trajectory consists of a finite preperiod followed by a cycle. A preperiodic target has at most one predecessor in O at distance k. For a cycle target, at most k preperiodic values can map to it in k steps: they must lie among the last k positions before cycle entry. The map C^k is a permutation on the cycle itself, contributing one further value. Thus the bound k+1 holds in every case. Passing to a subset cannot increase a fiber.

## 2. Uniform endpoint interval at a fixed odd count

A binary word w of length k with j odd inputs has the affine form

    C_w(x)=(3^j/2^k)*x+F_w.

For every such word,

    0<=F_w<=(3/2)^j-1.

To prove it, enumerate the odd positions chronologically. The contribution of the lth odd input is 3^(j-l)/2^(k-t_l), where its position t_l lies in {0,...,k-1}. There are at least j-l+1 divisions remaining, so k-t_l>=j-l+1. Summing gives

    F_w<=sum_(r=0)^(j-1)3^r/2^(r+1)=(3/2)^j-1.

The empty sum handles j=0.

Consequently, for inputs x in [b,b+M) with this odd count, all actual k-step endpoints lie in one real interval of length at most

    M*3^j/2^k+(3/2)^j-1.

It contains at most M*3^j/2^k+(3/2)^j integers. This common interval is the reason the estimate is uniform in b: all words in this layer have the same slope.

## 3. Split the parity words

Take k=floor(log_2 M), so 1<=M/2^k<2, and let t=floor(3k/5).

### Words with j<=t odd inputs

The endpoint-interval estimate and synchronous multiplicity imply

    #good inputs
      <=(k+1)sum_(j=0)^t [M*3^j/2^k+(3/2)^j]
      <=6(k+1)*3^t
      <=6(k+1)*alpha^k.

For the middle inequality, bound M/2^k by2 and sum the two geometric series. It also holds when k=t=0.

### Words with j>3k/5 odd inputs

Elementary parity coding assigns each binary word of length k one residue class modulo 2^k, and these classes are distinct. Each such class has fewer than three representatives in an interval of length M<2^(k+1). Therefore three times the number of bad words bounds all bad inputs, including those in O.

Using the weight v=3/2 and the binomial theorem,

    #bad words
      <= v^(-3k/5)sum_(j=0)^k binom(k,j)*v^j
      =[(5/2)*(2/3)^(3/5)]^k
      =beta^k,

where beta^5=3125/108. This is an exact combinatorial exponential bound; it is not a distributional assumption about O.

Combining the two parts gives

    #(O intersect [b,b+M))
      <=6(k+1)*alpha^k+3*beta^k.

## 4. Strict exponent gap and explicit constant

The integer inequalities

    3^24 < 2^39,
    3125^8 < 2^39 * 108^8

give alpha<tau and beta<tau after raising the comparisons to the 40th power. They have been checked exactly by the companion arithmetic audit.

Let r=alpha/tau<1. The elementary bound

    (k+1)*r^k <=sum_(j=0)^k r^j <=1/(1-r)

absorbs the polynomial factor. Hence

    #(...) <=[6/(1-r)+3]*tau^k
             =C0*(2^k)^theta <=C0*M^theta.

This proves the theorem for all M>=1, with no asymptotic cutoff. The exponent and constant are convenient choices and are not claimed to be optimal.

## 5. Uniform reciprocal tails and exact correction products

Define

    K0=C0/[3*(1-2^(-1/40))].

For every N>=1 and every single orbit set O,

    sum_(x in O, x odd, x>=N) log(1+1/(3x))
       <=K0*N^(-1/40).

Indeed, on the shell [2^j N,2^(j+1)N), the theorem gives at most C0*(2^j N)^theta points, each contributing at most 1/(3*2^j N). Summing the convergent geometric series proves the assertion.

Suppose an actual forward segment has m distinct odd inputs, all at least N. If its shortcut length is T and its starting value is x0, then its exact multiplicative identity gives

    C^T(x0)/x0
      =(3^m/2^T)*product_(odd inputs x)(1+1/(3x))
      <=(3^m/2^T)*exp(min(m/(3N),K0*N^(-1/40))).

Thus, under no descent below N, the necessary coefficient inequality is

    T-kappa*m <=log_2(x0/N)
                  +min(m/(3N),K0*N^(-1/40))/log(2).

Equivalently, violating this inequality proves an actual descent or a repeated odd input before the end of the proposed segment. Repeated visits cannot be counted only once in a product, so the distinctness hypothesis must not be silently dropped.

For the censored restart of `../source-height-gap/HEIGHT_SELECTION_AND_TARGET_DEBT.md`, the artificial first input is handled separately. If its later actual odd inputs are distinct and remain at least N, then

    u-kappa*m <=log_2(zeta/N)
       +[1/(2N-1)+min((m-1)/(3N),K0*N^(-1/40))]/log(2).

The same bound with the exact first logarithm is slightly sharper. This yields a horizon-independent tail alternative but still does not force the actual valuation sum across the required coefficient threshold.

## 6. Consequences and limits relevant to the current problem

- The global reciprocal bound needed for the nonperiodic inverse-code separation argument follows from this theorem. Each finite distinct inverse prefix lies in the forward orbit of its last point, so the same constant applies at every depth.
- A single traversal of a positive odd cycle also satisfies the reciprocal bound; repeated traversals do not. Its multiplier is therefore at least exp(-K0*N^(-1/40)) when its smallest odd value is N. This does not exclude additional cycles.
- For the present residual horizons m=O(log N), the elementary m/N correction is smaller than N^(-1/40). The new uniform-horizon alternative therefore does not strengthen the already established linear-time balance criterion.
- No parity drift, source equidistribution, or convergence conclusion follows from sparsity alone. The result controls the additive correction once an actual coefficient history is given.

The proof matches the quantifier strength of the orbit-set sparsity input as stated in paper 19: one orbit, all translated intervals, and a common exponent below one. It does not audit the separate trace, atom-floor, inverse-selection, or quotient-conditioning dependencies.
