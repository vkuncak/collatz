# Exact first moments and the critical window of fixed-total offsets

Status: written root proof; independent source-arithmetic review passed. The exact formula was initially checked on 70 small parameter pairs; the companion receipt records the final audit range. This is an ensemble result. It does not identify a prescribed source's actual word.

Write C_(n,s) for positive compositions of s into n letters, and F_n for their real affine offset. Let

    C = binom(s-1,n-1), lambda=3^n/2^s,
    T_p(s,n)=P(Bin(s,p)>=n).

## 1. Exact formula for every n>=1 and s>=n

The identity is

    E F_n = [2^(s-1)/C] [T_(3/4)(s,n)-T_(1/2)(s,n)] +(lambda-1)/2.     (1)

### Generating-function proof

Reversing a composition preserves its uniform law, and changes its offset to

    G_n = sum_(j=1)^n 3^(j-1) 2^(-S_j).

Put U(x)=x/(1-x), V(x)=x/(2-x). The generating series for the sum of offsets over all compositions of length n is

    sum_(s>=n) C E F_n x^s
      = sum_(j=1)^n 3^(j-1) V(x)^j U(x)^(n-j)
      = [(1-x)/(1-2x)] [(3x/(2-x))^n-(x/(1-x))^n].                  (2)

All identities are formal power-series identities. The apparent pole at x=1/2 is removable in the difference, but no analytic continuation is needed.

For 0<p<1, the waiting time for the nth success in independent Bernoulli(p) trials gives

    T_p(s,n)=p^n sum_(j=0)^(s-n) binom(n+j-1,j)(1-p)^j.             (3)

The coefficient of x^k in (1-x)/(1-2x) is 1 at k=0 and 2^(k-1) for k>=1. Consequently the coefficient of x^s in the second summand of (2), before its minus sign, is

    2^(s-1) T_(1/2)(s,n) + C/2,

and in the first summand it is

    2^(s-1) T_(3/4)(s,n) + lambda*C/2.

Subtract and divide by C to obtain (1).

## 2. The critical mean two

At s=2n, set c_n=binom(2n,n), and let

    epsilon_n=P(Bin(2n,3/4)<=n-1).

Binomial symmetry and C=c_n/2 give the exact specialization

    E_(n,2n) F_n = 4^n/(2 c_n) -1 +(1/2)(3/4)^n -(4^n/c_n)epsilon_n.   (4)

In particular

    0 < E_(n,2n) F_n < sqrt(n).                                    (5)

For the upper bound, c_n/4^n >=1/(2sqrt(n)). This follows by induction from n=1: the ratio at n+1 is (2n+1)/(2n+2)>=sqrt(n/(n+1)). Drop the nonnegative final term of (4) and note -1+(1/2)(3/4)^n<0.

Stirling's formula and an elementary binomial Chernoff estimate yield

    E_(n,2n) F_n = (sqrt(pi)/2)sqrt(n)-1+O(n^(-1/2)).                (6)

Indeed epsilon_n<=P(Bin(2n,3/4)<=n)<= (3/4)^n by Markov's inequality with exp(-t)=1/3: E exp(-t X)=(1/2)^(2n), and exp(t n)=3^n. Its product with 4^n/c_n is exponentially small.

The conditional first moment therefore grows as sqrt(n), whereas the unconditioned n-term mean-two geometric series has expectation n/3 and the infinite limiting law has infinite first moment. These three statements are compatible and distinguish the conditioning effects precisely.

## 3. Means on either side of two

For mu_n=s/n in a fixed compact interval inside (kappa,2), where kappa=log_2 3, both binomial tails in (1) are exponentially close to their respective limits one and zero. Thus uniformly on that compact interval,

    E F_n ~ 2^(s-1)/binom(s-1,n-1)
          ~ sqrt(pi*n*mu_n*(mu_n-1)/2)
             exp(n*[mu_n log2 - H(mu_n)]),                        (7)

where H(mu)=mu log(mu)-(mu-1)log(mu-1). The exponent is positive away from mu=2. The additive (lambda-1)/2 is negligible relative to this exponentially growing term.

For mu_n in a fixed compact interval inside (2,infinity),

    E F_n - 1/(mu_n-2) ->0                                        (8)

uniformly. An elementary proof from (1) avoids a uniform-integrability assumption. Rewrite the first term using the two lower tails. For p=1/2 it becomes

    [1/(2C)] sum_(j=0)^(n-1) binom(s,j).

Relative to the last summand, the successive backward ratios converge uniformly for each fixed number of steps to 1/(mu_n-1), and are bounded by a constant <1. Also binom(s,n-1)/C=s/(s-n+1). Dominated geometric summation gives mu_n/[2(mu_n-2)]. For p=3/4, the analogous scaled final summand is at most a constant times lambda, and its backward ratio is bounded by 1/[3(mu_- -1)]<1; hence it tends uniformly to zero. Finally (lambda-1)/2 ->-1/2. This proves (8).

## 4. A transition window

Suppose n->infinity and

    (s-2n)/sqrt(n) -> a in R.

Then (1), Stirling's formula, and the binomial central limit calculation give

    [E F_n]/sqrt(n) -> sqrt(pi) exp(a^2/4) Phi(-a/sqrt2),           (9)

where Phi is the standard normal distribution function.

To see the two factors separately, put a_n=(s-2n)/sqrt(n). Stirling gives

    [2^(s-1)/binom(s-1,n-1)]/sqrt(n)
       ->sqrt(pi) exp(a^2/4).

The 3/4 upper tail tends to one exponentially, while the 1/2 upper tail tends to Phi(a/sqrt2); lambda tends to zero. The elementary binomial central limit step can be obtained by applying Stirling uniformly on a bounded standardized window, summing the resulting Gaussian Riemann sums, and bounding the outer tails by Chebyshev before letting the window grow. Thus no quantitative Berry--Esseen estimate is needed for the stated limit.

This limit supplies the crossover between the bounded mean for mu>2 and the growing finite means for mu<=2. It is an ensemble asymptotic, not a real-frequency Fourier decay theorem.

## 5. Sharper finite deep-conductor obstruction

In the established source-one cylinder take

    n=4q, s=8q, h=2q+1, m=3q, u=6q.

The conditional offset is a deterministic translate of F_m on C_(m,2m). At the primitive frequency 2^u modulo 3^n, its Fourier magnitude is at least

    1-2*pi*sqrt(3q)*(64/81)^q,                                   (10)

by |exp(it)-1|<=|t| and (5).

For q=60, n=240, s=480, h=121, m=180, u=360. Since pi<4 and sqrt(180)<14,

    2*pi*sqrt(180)*(64/81)^60
       <112*(64/81)^60 <1/10000.

The final comparison is an exact integer inequality

    112*10000*64^60 <81^60.

Thus the original full-conductor primitive coefficient exceeds 9999/10000 already in a 240-letter example retaining 180 free valuations. The earlier 400-letter example remains correct; this is a strengthened finite certificate from a sharper mean estimate, not a counterexample to Collatz.

## 6. Polynomial moment recurrence

For each nonnegative integer r define

    P_(n,r)(x)=sum_(s>=n) x^s sum_(a in C_(n,s)) F_n(a)^r.

Then

    P_(n,r)(x)=[x/(2^r-x)] sum_(j=0)^r binom(r,j) 3^j P_(n-1,j)(x), (11)

with P_(0,0)=1 and P_(0,r)=0 for r>0. This follows directly by appending the final valuation a_n to F_n=(3F_(n-1)+1)/2^(a_n), expanding the rth power, and summing a_n>=1. In particular these generating functions are rational and computed by a triangular recurrence. The r=0 case is U(x)^n; the r=1 case recovers (2). This is a tool for exact ensemble moments, not a polynomial ranking function for actual trajectories.
