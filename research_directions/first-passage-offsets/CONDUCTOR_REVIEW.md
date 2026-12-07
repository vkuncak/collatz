# Independent review: every conductor and point masses

## Reviewed claim

`../conditional-offsets/CONDUCTOR_COROLLARY.md` extends the fixed-sum primitive Fourier estimate to the reduction of F_n modulo 3^k, uniformly for n>=k>=1 and s/n in a fixed compact interval K inside (log_2 3,infinity).

**Review result: passed.**

Modulo 3^k, all terms before the final k terms vanish exactly. The remaining expression is precisely the length-k forward offset of the suffix. Conditional on its total t, that suffix is a uniform positive composition of t: each suffix has the same number `binom(s-t-1,n-k-1)` of prefix completions when n>k. The case n=k is deterministic in total and is handled separately.

Choose a slightly larger compact interval K' still above log_2 3. With mu=s/n, the unconditioned suffix average leaves K' with probability O(exp(-c*k)), uniformly in mu, by the geometric Chernoff bound and the positive distance from K to the boundary of K'.

For k<=n/2, independence and the uniform negative-binomial mass bounds give

    P(E | S_n=s)
      <= [sup_u P(S_(n-k)=u) / P(S_n=s)] P(E)
      <= C sqrt(n/(n-k)) P(E)
      <= C' P(E).

Thus there is no sqrt(n) loss in this regime. For n/2<k<n, the cruder sqrt(n) loss is at most sqrt(2k) and is absorbed in the exponential suffix tail. For k=n the bad-mean event is empty. This proves the required uniform conditional concentration for every k.

Averaging the length-k fixed-sum theorem over these suffix totals proves the all-conductor bound. The law is not claimed to be projectively consistent; it is a mixture of fixed-total suffix laws, and the proof properly accounts for that mixture.

## Additional valid consequence: superpolynomial point-mass bound

Let P be the law of `[F_n] mod3^k`. Group the Fourier inversion formula by exact conductor. There is one trivial character and `2*3^(j-1)` characters of exact conductor 3^j for 1<=j<=k. Hence

    P(x) <= 3^(-k) [1 + sum_(j=1)^k 2*3^(j-1)*min(1,C_A*j^(-A))].

The characters with j<=floor(k/2) contribute at most `3^(-ceil(k/2))`. For j>k/2, use `j^(-A)<=2^A*k^(-A)` and bound their total cardinality by 3^k. Consequently

    sup_x P([F_n]_(3^k)=x) <= 3^(-ceil(k/2)) + 2^A C_A k^(-A)
                          = O_(A,K)(k^(-A)).

This is uniform for n>=k and s/n in K. Therefore concentration in any residue set of cardinality at most k^B is also superpolynomially small, after increasing the Fourier exponent by B.

This point-mass bound is compatible with the entropy obstruction to total-variation smoothing. A measure supported on exponentially fewer than 3^k points may have every atom exponentially small while remaining almost maximally far from a smoothed law. The inverse factor 3^(-k) in the atom formula is what makes grouping by conductors work; there is no corresponding cancellation of the exponential number of states when bounding total variation by this argument.

## Scope

The conclusion is for the random fixed-total composition law. Fully conditioning on a specified source's actual admissibility can leave one word and hence a point mass. Neither the all-conductor theorem nor this point-mass corollary justifies imposing that exponentially rare deterministic-source filter at polynomial cost.
