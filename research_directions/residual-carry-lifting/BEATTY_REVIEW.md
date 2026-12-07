# Independent review of the residual Beatty carry cap

Reviewed: `BEATTY_CARRY_PRUNING.md`, including the updated remainder constant 5/27 and the integer-count O(1) qualification. Baseline dependencies were checked in `research_report/sections/actual_parity.tex` and `research_report/sections/arithmetic_approximation.tex` at repository HEAD 414e3d2091256d04c2d472742b7e3b8c0ae123d6.

## Verdict

**Passed.** The stated r>=4, 1<=n<=3L-2 theorem proves a smaller necessary carry window for the actual residual source. The first-crossing transfer, exact floor barrier, formal fixed-total maximum, twelve-block rotation estimate, improved 5/27 constant, and strict carry rounding are sound. No statement here proves that the reduced window is empty. The two actual zero-carry examples correctly prevent an unqualified stronger claim at arbitrary near-crossing prefixes.

One minor asymptotic wording correction was requested and accepted: the number of integer carries from the old window is Gamma*n/6+O(1), whereas C_old/2 alone is Gamma*n/6+o(1). Floor rounding and the phase delta do not generally have vanishing error.

## 1. First-crossing transfer and exact floors

The existing initial-word theorem proves that the original trajectory from N=2^L-1 to H has length L+6, odd count L+2, and no coefficient crossing. Its six-bit suffix multiplier is uniformly at least 3/32, with the stated L>=7 margin. Thus the draft legitimately starts with the cumulative original coefficient, rather than the multiplier of the normalized tail alone.

For an actual candidate with at most n<=3L-2 subsequent odd steps, any first coefficient crossing has odd count K<=L+n+2<=4L. The baseline theorem gives

    tau(K)<2^14 K^15/3 <= 2^44 L^15/3.

The exact L=163 comparison holds with left/right ratio greater than 1308. Its extension to all integers L>=163 is justified by

    (2^(L+1)-1)/(2^L-1)>2,
    ((L+1)/L)^15 <= (164/163)^15<2.

Consequently N exceeds every needed first-crossing threshold. The proof depends on the repository's stated Rhin-based first-crossing theorem; the finite controls do not prove that external logarithmic-form input.

At normalization, a crossing can occur only on an even division. The normalization states decrease, so a normalization crossing and the first-crossing theorem imply z<N. Conversely Gamma_0>1 and the nonnegative affine offset imply z>N. Equality Gamma_0=1 is impossible because its numerator and denominator are nontrivial powers of distinct primes. This verifies the initial screen and gives eta=1/Gamma_0<1 strictly.

For the tail, each block first multiplies the coefficient by 3/2 and then divides by two until its next odd checkpoint. Its minimum coefficient is at an endpoint. Therefore the endpoint coefficient inequalities retain all intermediate shortcut coefficient guards. Combined with the full exact source filter, they are equivalent to actual survival in this budget.

Since (L+i+2)kappa is not an integer, the strict inequality

    T0+S_i < (L+i+2)kappa

is precisely S_i<=U_i. No rounded real logarithm or missing terminal bit occurs. At n=floor(17L/8), substituting s=4L-b-d gives

    d>=5L+6-floor((L+n+2)kappa),

and the cancellation of b is exact.

## 2. Fixed-total formal maximum

For any feasible positive composition, both inequalities

    S_i<=U_i,  S_i<=s-n+i

are necessary. Every numerator summand is increasing in its own S_i, so their coordinatewise minimum V_i gives a simultaneous upper bound.

The attainability proof is correct, including the initial endpoint: Gamma_0>1 implies U_0>=0, while U_i-U_(i-1) is one or two. Hence U_i>=i and V_1>=1. The minimum of the two increasing sequences has increments at least one, and V_n=s under n<=s<=U_n. The V_i therefore are the partial sums of one feasible positive formal composition, attaining the displayed maximum exactly.

This is formal sharpness only. The maximizing word is not asserted to satisfy the prescribed source congruence.

An optional simplification: M_(r,n,s) is always at most the block cap, since V_i<=U_i and the block bound majorizes the resulting rotation sum. Thus the draft's C_exact=min(M_(r,n,s), block cap) equals M_(r,n,s). Keeping the minimum is harmless; it does not add another independent restriction.

## 3. The twelve-block maximum and the 5/27 constant

The rotation function is right-continuous and decreases between its jump points. The maximum of a t-term sum therefore occurs at one of the t explicitly listed breakpoints. This proves that the finite rational calculations supply a bound for every real starting phase, not merely a sample of phases.

For t=12 the floor list is exact. Each of the eleven complementary pairs has sum 18, so

    W_(j+1)-W_j = f(-(j+1)kappa)-f((11-j)kappa)>0,

because their ratio is 3^12/2^19>1. The exact maximum is

    M12=2349463/262144=9-9833/262144.

I independently computed every smaller block maximum by rational arithmetic at all of its breakpoints. The updated table is correct, and

    max_(0<=t<=11)(1+M_t-3(t+1)/4)=5/9,

attained at t=3 and t=4. With n-1=12q+t, eta<1 and M12<9 imply the strict inequality

    eta+q M12+M_t < 3n/4+5/9.

Dividing by three gives precisely F_n<Gamma(n/4+5/27). Strictness holds even when q=0 because eta<1. This covers all small n in the stated theorem.

The exact nonstrict cap permits a floor in the carry bound. The simplified strict cap requires ceil((cap-delta)/2)-1. The draft handles that distinction correctly.

## 4. Actual examples and scope

Independent exact replay confirms r=2,n=13,s=28 and r=5,n=660,s=1327, with every checkpoint above N and J=0 in both cases. The latter is inside the r>=4 uniform theorem range. Both are before the stated fixed objective, so they do not contradict a possible future all-index exclusion at n=floor(17L/8).

The asymptotic comparison assumes Gamma bounded above and below and n proportional to L. Under those assumptions the old cap is Gamma*n/3+o(1), whereas the new simple cap is Gamma*n/4+O(1), with the exact twelve-block coefficient slightly better. The source-dependent floor phase is retained throughout.

## 5. A concrete combined suffix criterion

The cap can be combined with the short-suffix lifting results without making a new exclusion claim. Fix r,n,s in the theorem's domain, and let

    Jmax=floor((M_(r,n,s)-delta)/2).

If Jmax<0, this total is excluded. Otherwise choose 1<=k<n with 3^k>=Jmax+1. For a proposed terminal k-letter word b of total v and offset F_k(b), the entire interval 0<=J<=Jmax contains at most one candidate satisfying

    J=2^(-1)(F_k(b)-Y_*) mod3^k.

If none exists, reject the suffix. For the one remaining J, set

    Y=Y_*+2J,
    Z=(2^vY-C_k)/3^k,
    sigma=s-v,
    E=Z-3^(n-k)z/2^sigma
      =(2^v/3^k)(delta+2J-F_k(b)).

When Y>F_k(b), Z is a positive odd integer and b is an exact suffix from Z to Y. A full survivor must additionally satisfy:

- n-k<=sigma<=U_(n-k).
- sigma plus every proper suffix partial sum obeys its corresponding U_i barrier.
- The lifted suffix obeys all original lower-height guards.
- 0<E<=M_(r,n-k,sigma).

The final inequality is the exact fixed-total upper bound on the offset demanded of the missing prefix. These are explicit necessary tests, using no distributional assumption. If all pass, the remaining obligation is that the prescribed source z actually reaches Z with exactly n-k valuations and division total sigma, while respecting its prefix barriers. That source-prefix match has not been proved.

Because Jmax=O(L) near crossing, k=O(log L) remains sufficient. The improved cap reduces the possible carry count and may reduce the needed suffix length by a finite number of digits; it does not make the unknown terminal suffix typical or automatically remove its remaining candidate.

## 6. Independent finite controls

`verify_beatty_review.py` and `beatty_review_receipt.json` record the independent controls: the exact budget base and monotonicity comparison; all block maxima for lengths 0 through 12; 239 formal classes containing 2,477 barrier-feasible words; and exact replay of the two cited zero-carry examples. They passed. These supplement the written proof and the originating branch's controls, rather than replacing its all-parameter arguments.
