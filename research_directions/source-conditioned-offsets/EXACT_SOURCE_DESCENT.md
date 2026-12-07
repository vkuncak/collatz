# Elementary almost-all descent of exact source representatives

## Status and scope

This is an internal elementary consequence of exact source injectivity and an affine-offset bound. It does **not** require the new Fourier or real-source equidistribution theorems. It gives an exponentially small exceptional fraction in a specified finite composition ensemble, including after logarithmic source precision. It does not classify the actual valuation word of a prescribed residual integer.

Throughout, logarithms without a subscript are natural. Fix a compact interval

    K=[mu_-,mu_+] inside (kappa,infinity), kappa=log_2 3,

and let a be uniform on positive compositions C_(n,s), with s/n in K. Write

    P=2^(s+1), lambda=3^n/2^s,
    R=least positive odd representative of 3^(-n)(2^s-B_n) modP,
    Y=(3^n R+B_n)/2^s=lambda R+F_n.

The source-filter theorem makes a the actual first n Syracuse valuations of R. Thus Y is its actual nth Syracuse checkpoint, after exactly s shortcut steps. Define the endpoint failure event

    B_(n,s)={Y>=R}.

Strict endpoint descent implies first descent no later than that checkpoint. The converse is not required: a path may have descended earlier and then returned above its start.

## 1. Uniform affine threshold

For every positive word,

    F_n=sum_(j=1)^n 3^(n-j) / 2^(a_j+...+a_n)
       <= sum_(r=0)^(n-1) 3^r/2^(r+1)
       =(3/2)^n-1.

Every suffix of length r+1 has sum at least r+1; this proves the inequality term by term. Put

    Q_(n,s)=[(3/2)^n-1]/(1-lambda).

Because s/n>kappa, one has lambda<1. If Y>=R, then (1-lambda)R<=F_n, and therefore R<=Q_(n,s).

The map a -> R is injective for fixed n,s: the actual first n valuations of any given positive integer are unique. Thus there are at most floor((Q_(n,s)+1)/2) failing words. In particular the following exact finite estimate holds:

    P(B_(n,s)) <= floor((Q_(n,s)+1)/2) / binom(s-1,n-1).

The right side need not be below one for small parameters; it remains a valid upper bound.

## 2. Explicit uniform entropy rate

Define

    H(mu)=mu log(mu)-(mu-1)log(mu-1),
    q_K=3/2^mu_- <1,
    beta_K=H(mu_-)-log(3/2),
    C_K=mu_+*(mu_++1)/[2(1-q_K)].

Then beta_K>0; in fact beta_K>(1/2)log3. Indeed H'(mu)=log(mu/(mu-1))>0 and kappa>3/2, while

    H(3/2)-log(3/2)=(1/2)log3.

For every n>=1 and s/n in K,

    P(B_(n,s)) <= C_K*n*exp(-beta_K*n).

### Proof without Stirling's formula

Put mu=s/n. In a binomial distribution with s trials and success probability n/s, the integer n is a mode: the adjacent mass ratios are respectively greater than one immediately before n and less than one immediately after n. Its mass is consequently at least 1/(s+1). Therefore

    binom(s-1,n-1)=(1/mu)binom(s,n)
       >= exp(n H(mu)) / [mu(s+1)].

Also lambda<=q_K^n<=q_K. The number of possible failing odd representatives is at most

    (Q_(n,s)+1)/2 <= (3/2)^n/[2(1-q_K)].

Divide by the composition count, use H(mu)>=H(mu_-), and use mu(s+1)<=mu_+*(mu_++1)*n. This proves the displayed bound with its stated constant. No large-n qualification is needed for the unconditional estimate.

## 3. Prescribed source bits

Use the established partial-source event E_h(z), with H0=h-1, 1<=h<=s. Set

    delta0=(1/2)min(1,mu_- -1),
    c_K=delta0/mu_+ in (0,1).

When H0<=delta0*n, every odd source fiber is nonempty and its exact composition probability is at least c_K^H0. Consequently

    P(B_(n,s) | E_h(z))
       <= C_K*n*exp(-beta_K*n)*c_K^(-H0),

uniformly over all positive odd z. The event still concerns the least exact source R(a) assigned to each word; conditioning on a source cylinder does not replace R(a) by the fixed z.

In particular, fix D>=0 and suppose

    h-1 <= D log(n+1).

For all sufficiently large n depending only on K,D, every such fiber is nonempty, and

    P(B_(n,s) | E_h(z))
       <= C_K*n*(n+1)^gamma_(K,D)*exp(-beta_K*n),
    gamma_(K,D)=D log(1/c_K).

Thus the probability is exponentially small; for example it is O_(K,D)(exp(-beta_K*n/2)). Enlarging the constant covers every smaller n with a nonempty fiber. This conditioning argument uses only the exact cylinder mass, not the logarithmic full-conductor theorem.

The same displayed estimate also proves an elementary linear-precision extension: if H0<=delta*n with delta<=delta0 and delta*log(1/c_K)<beta_K, then the conditional failure fraction is at most

    C_K*n*exp[-(beta_K-delta log(1/c_K))*n].

This optional extension reinforces that descent in the composition ensemble is easier than Fourier equidistribution; it does not identify a particular source's completion.

For a simple fixed margin, choose

    0<=delta<min(delta0,beta_K/[2 log(1/c_K)]).

Then every fiber with h-1<=delta*n is nonempty and its endpoint-failure probability is at most C_K*n*exp(-beta_K*n/2). The small-linear conclusion is included in the LaTeX corollary.

## 4. Period scaling and the analytic comparison

Writing X=R/P, endpoint failure forces

    X <= L_(n,s) := [(3/2)^n-1]/[2^(s+1)(1-lambda)].

Let eta=mu_- -kappa>0. For n>=ceil(1/eta), lambda<=1/2 and

    L_(n,s) <= (3/2)^n/2^s
                =lambda*2^(-n)
                <=2^(-(1+eta)n).

The unconditional real-source discrepancy theorem, or its logarithmic-cylinder unwrapped version, would therefore give

    P(B_(n,s) | optional logarithmic fiber)
      <=L_(n,s)+C_(A,K,D)n^(-A).

This is a correct but weaker deduction. The direct counting proof above supplies an exponential rate without the analytic distribution theorems. It should be the main proof in the report.

## 5. Relation to classical stopping-time results

Terras's 1976 paper contains the parity-periodicity theorem (Theorem 1.2), the affine threshold for descent (Proposition 1.7), and eventual descent within a contracting residue class (Theorem 1.9). Everett's 1977 paper proves that almost every positive integer has an iterate smaller than its start. These are the classical natural-density stopping-time results already explained in the report's background section.

The present calculation organizes the same elementary mechanisms for fixed odd count n, fixed division total s, least positive source representatives in one period, and a prescribed initial source cylinder. Its exponential rate is with respect to this finite composition ensemble; it is not an improvement on the classical natural-density theorem or a claim of literature priority. It is useful internally because it shows that almost-all descent in this ensemble is already elementary. The unresolved task is source-specific selection of the actual valuation word, including its division total, for the residual family.

Primary sources checked:

- Riho Terras, *A stopping time problem on the positive integers*, Acta Arithmetica 30 (1976), 241–252. DOI: https://doi.org/10.4064/aa-30-3-241-252. Original article: https://matwbn.icm.edu.pl/ksiazki/aa/aa30/aa3034.pdf#page=1. In particular the original text of Theorem 1.2, Proposition 1.7, and Theorem 1.9 was consulted.
- C. J. Everett, *Iteration of the number-theoretic function f(2n)=n, f(2n+1)=3n+2*, Advances in Mathematics 25 (1977), 42–45. DOI: https://doi.org/10.1016/0001-8708(77)90087-1. Publisher page and abstract: https://www.sciencedirect.com/science/article/pii/0001870877900871. The publisher's abstract explicitly states the almost-every-integer descent conclusion.

## Verification decision

No additional computation is needed for this direct inequality. The existing exact audit has already checked injectivity and actual-source admissibility for 4,095 words and all small source fibers. The new argument is a termwise geometric-series bound, an exact count of small odd integers, a binomial-mode inequality, and the previously checked exact fiber mass. Numerical testing would not strengthen these proofs.
