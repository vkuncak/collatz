# Pair-total bridges and a buffered first-passage window

## Status

The deterministic and elementary probabilistic statements below are proved here. The Fourier corollary uses the uniform tilted nonnegative renewal theorem proved in the companion `conditional-offsets/UNIFORM_RENEWAL_PROOF.md`; that proof passed the independent review in `INDEPENDENT_REVIEW.md`. No statement assumes that the valuation word of a particular Collatz input is random, and no restriction theorem for the residual family is supplied.

Write `kappa = log_2(3)`. Let `n = 2J` be even. A valuation word is a positive composition `a=(a_1,...,a_n)` of an integer `s`, with partial sums `S_k`. Let `B_j=S_(2j)` be its pair partial sums.

## 1. A cyclic bridge has probability at least 1/J

Let the word be uniform on all positive compositions of `s` into `2J` parts. Define

    Bridge = { B_j <= j*s/J for j=1,...,J }.

Then

    P(Bridge | S_n=s) >= 1/J.

Proof: the law of the J consecutive pairs is invariant under cyclic rotation. For any fixed pair sequence put `z_j=B_j-j*s/J`, so `z_0=z_J=0`. Choose an index `k` in `{0,...,J-1}` maximizing `z_k`. Rotate the pairs to start immediately after `k`. The centered partial sums of this rotation are `z_(k+j)-z_k` before wrapping, and `z_(k+j-J)-z_k` afterwards. They are all nonpositive. Thus every word has at least one bridge rotation. If the word is sampled and then rotated by an independent uniform rotation, its law is unchanged, and its conditional chance of producing a bridge is at least `1/J`. Periodic words and ties cause no difficulty.

The same conclusion holds for any cyclically invariant distribution on pair sequences with fixed total; the internal splits need not have identical laws for this counting conclusion alone.

## 2. Paired multiplier survival

Let `D>=0`, and suppose `s <= kappa*n+D`. Then the bridge event implies

    B_j <= 2*j*kappa+D   (1<=j<=J).

Indeed `j*s/J <= 2*j*kappa+(j/J)*D <= 2*j*kappa+D`. Consequently the event of coefficient survival at all paired checkpoints has probability at least `1/J` under the fixed-total law.

This event depends only on pair totals, so conditioning on it preserves the uniform and independent internal pair splits conditional on all pair totals. It does not enforce survival at odd intermediate checkpoints.

## 3. A bounded final window for all-step coefficient crossing

Take `s=floor(kappa*n+D)+1`, so

    delta=s-(kappa*n+D) in (0,1],
    eta=s/J-2*kappa > 0,
    D=J*eta-delta.

On the bridge event,

    B_j-2*j*kappa <= j*eta,

and hence the margin below the crossing boundary is at least

    D-(B_j-2*j*kappa) >= eta*(J-j)-delta.

At the odd checkpoint `2j-1`, positivity of `a_(2j)` gives

    S_(2j-1)-kappa*(2j-1)
       <= B_j-2*j*kappa+(kappa-1).

Therefore, whenever an integer `h` satisfies `h*eta >= delta+kappa-1`, no strict coefficient crossing can occur through checkpoint `2(J-h)`. At checkpoint `n`, the accumulated valuation excess is `D+delta>D`. The first strict coefficient crossing is thus in the last `2h` odd-to-odd steps. This assertion is meaningful for `J>=h`; otherwise it simply gives the full interval.

For means `s/n >= 32/17`, we have

    eta >= eta_0 = 64/17-2*log_2(3) > 0.5947.

Choosing `h=3` works for every `delta<=1`, since `3*eta_0 > kappa`. Thus a bridge word crosses its coefficient threshold in the last six Syracuse steps.

## 4. A robust final window for real affine descent

Let `y_0>=N>=1`, put `D=log_2(y_0/N)`, and define positive real affine iterates

    y_k=(3*y_(k-1)+1)/2^(a_k).

Choose instead

    s=floor(kappa*n+D)+2,

so `delta in (1,2]`. Assume `s/n>=32/17`, `n<=N`, and `n>=10`. On the bridge event the first descent below N lies within the final ten Syracuse steps:

    n-9 <= min{k>=1:y_k<N} <= n.

Proof of the lower bound: choose `h=5`. Since `5*eta_0>kappa+1`, the preceding margins are strictly positive at every odd or even checkpoint through `n-10`. Their linear coefficients relative to N exceed one. Every forward affine offset is positive, so the actual real affine values at those checkpoints exceed N.

Proof of the upper bound: the linear multiplier at n relative to N is `2^(-delta)<1/2`. If no descent had occurred, all odd inputs would be at least N, and the exact product identity would give

    y_n/N = 2^(-delta) * product_(k=1)^n (1+1/(3*y_(k-1)))
          <= (1/2)*exp(n/(3*N))
          <= (1/2)*exp(1/3) < 1,

a contradiction. The proof uses positive real affine paths; actual integer-admissible Syracuse trajectories are a special case. It is not an assertion that every random composition is integer-admissible at the fixed seed.

The event remains the pair-total bridge, not the full first-passage event. Its probability is at least `1/J` under the fixed-total ensemble.

## 5. Conditional Fourier implication

For `mu=s/n` in a fixed compact interval above `kappa`, let independent `Geom(mu)` variables generate the word. Conditioning on total `s` gives the uniform positive-composition law. The exact probability

    P_mu(S_n=s) = binom(s-1,n-1) * mu^(-n) * ((mu-1)/mu)^(s-n)

is bounded below by `c_K*n^(-1/2)` when `mu=s/n` lies in a fixed compact subset of `(1,infinity)`.

Conditional on all pair totals, the splits of the pairs are independent and uniform. Consequently any event E measurable in pair totals can be inserted before taking the absolute value in Tao's pair-splitting calculation. Its conditional Fourier coefficient is bounded by

    E_mu[damping] / P_mu(S_n=s,E).

If E has conditional probability at least `1/J`, the loss is only `O_K(n^(3/2))`. A superpolynomial uniform nonnegative damping estimate therefore implies superpolynomial primitive Fourier decay after conditioning on either the paired-survival event in Section 2 or the bridge event giving the final passage window in Sections 3–4.

Reversal of the valuation sequence preserves pair-total measurability when n is even, so Tao's reversed offset convention causes no problem.

This implication uses the tilted damping theorem in the companion conditional-offsets draft, which passed the independent review recorded alongside this note. The cyclic bridge theorem and buffered passage theorem do not depend on that theorem.

## 6. Why arbitrary first-passage conditioning is different

The full first-passage event usually depends on internal pair splits. For example take `y_0=11`, threshold `N=9`, and total `a_1+a_2=4`. The split `(1,3)` first descends below 9 at step 2, whereas `(2,2)` and `(3,1)` first descend at step 1. Thus conditioning on first passage at step 2 leaves only one of the three internal splits. The unconditioned pair cancellation cannot simply be reused.

The bridge construction selects an explicitly controlled subensemble with passage in a bounded window. It does not identify the distribution conditional on the whole first-passage event, and it does not transfer that subensemble to the actual residual word.

## Primary source

T. Tao, *Almost all orbits of the Collatz map attain almost bounded values*, arXiv:1909.03562v7, Section 7.1, especially equations (7.4)–(7.10). The cycle-rotation and buffered-passage arguments above are separate elementary deductions; the pair-splitting damping framework is from that source.
