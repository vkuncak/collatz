# Exact continuation counts, bad parity events, and information limits

## 1. The remaining binary word is a uniform fixed-weight word

Write a positive composition of s into n parts as `a_1,...,a_n`, with partial sums S_j. Its source parity word has ones at positions

    0=S_0 < S_1 < ... < S_n=s.

Thus the word of length s+1 has first and last bit one and exactly n+1 ones. The n-1 interior one positions are in bijection with the composition.

Fix an h-bit odd source cylinder, 1<=h<=s. Its parity prefix w is fixed by the dyadic parity conjugacy. Let k_0 be the number of ones in w. On a nonempty fiber, the remaining unfixed positions h,...,s-1 form a binary word of length

    J=s-h

with exactly

    R=n-k_0

ones. Every such word occurs once. Therefore the source fiber has exactly

    binom(J,R)=binom(s-h,n-k_0)

compositions. This is equivalent to the adjusted-composition factorization in the companion partial-source theorem, but directly displays the remaining parity freedom.

## 2. Exact finite bad-event counts

Let Z_ell count ones among the next ell unfixed positions, where 0<=ell<=J. Under the uniform source-fiber law,

    P(Z_ell=z) = binom(ell,z) binom(J-ell,R-z) / binom(J,R).

An impossible binomial coefficient is zero. Consequently the number of compositions violating a proposed threshold `k_0+Z_ell<=b` is exactly

    sum_(z>b-k_0) binom(ell,z) binom(J-ell,R-z).

This formula retains both the fixed source prefix and the prescribed total valuation. It is an exact finite bad-event count, rather than a heuristic binomial approximation.

### Exponential tail bound

For J>0 put p=R/J. If 0<p<theta<1, then

    P(Z_ell>=theta*ell) <= exp(-ell*D(theta||p)),

where

    D(theta||p)=theta*log(theta/p)+(1-theta)*log((1-theta)/(1-p)).

Proof: factorial moments of a sample without replacement give

    E binom(Z_ell,j)=binom(ell,j)*(R)_(falling j)/(J)_(falling j)
                   <=binom(ell,j)*p^j.

For lambda>=0, expand `(1+(exp(lambda)-1))^Z` and sum the nonnegative terms to get

    E exp(lambda*Z_ell) <= (1-p+p*exp(lambda))^ell.

Markov's inequality optimized at `exp(lambda)=theta*(1-p)/(p*(1-theta))` gives the bound. Lower tails follow by exchanging zeros and ones. The p=0 and p=1 cases are deterministic.

For a fixed theta>p, a union bound controls all ell>=ell_0 by

    P(exists ell in [ell_0,J]: Z_ell>=theta*ell)
      <= exp(-ell_0*D(theta||p))/(1-exp(-D(theta||p))).

No independence of the unfixed bits is asserted.

## 3. Exact limitation of a prefix-only deterministic certificate

Every integer value in the interval

    max(0,R-(J-ell)) <= Z_ell <= min(R,ell)

is realized by at least one completion. In particular a bound

    k_0+Z_ell <= b

holds for EVERY source in that dyadic cylinder with the prescribed n,s if and only if

    k_0+min(R,ell) <= b.

If this inequality fails, one can choose a completion with the offending odd count. Its exact-source residue modulo 2^(s+1) has a positive odd representative at most 2^(s+1)-1, and the source-filter theorem makes the entire composition an actual Syracuse word of that representative.

Thus a rare bad continuation under the conditional ensemble can still be an actual integer trajectory in the same partial source cylinder. The concentration estimate cannot be converted into a pointwise conclusion using that cylinder alone. A further ordinary-height or source-form restriction is necessary for the residual family.

This statement does not claim that the realizing positive representative is H_r, or that it lies in any prescribed short interval of ordinary integers.

## 4. How much information remains near full precision

If h=s-d with d>=0, then J=d and the fiber contains at most 2^d words. Its exact log-cardinality is

    log binom(d,n-k_0).

At h=s, every nonempty fiber already contains one composition. The final source bit h=s+1 determines whether this composition has an odd terminal endpoint and is the exact full source word; it can reject that one candidate, but cannot restore any randomness.

In the adjusted-composition notation, m=n-k_0+1 and u=s-h+1=d+1. Nonemptiness forces m<=u. If u/m lies in a fixed compact subset of (1,infinity), then

    log |fiber| = m*[mu*log(mu)-(mu-1)*log(mu-1)]+O(log m),
    mu=u/m.

The remaining information is exponentially large in m. Conversely, once the remaining division budget u is bounded, there is no growing-dimensional conditional law left to which an asymptotic mixing theorem can apply.

The companion fractional-moment theorem gives a further quantitative barrier: decay is guaranteed through conductor 3^m, whereas at primitive frequency 2^u one has magnitude at least `1-C*(2^u/3^k)^theta`. Hence full decay cannot continue once the conductor is substantially larger than the unspent division budget. The intermediate range is not classified; no optimality claim is made.

## 5. Exact counts on ordinary source intervals

Let E be any collection of B compatible compositions with fixed n,s and h-bit source prefix. Each composition selects one DISTINCT odd residue modulo P=2^(s+1). Therefore, for an interval I of X consecutive positive integers,

    | #{y in I: actual first n valuations lie in E} - B*X/P | <= B.

This follows by counting each residue class separately; each discrepancy is less than one in absolute value. For a complete aligned period of length P, the count is exactly B. For a short interval the valid upper bound is

    B*(floor(X/P)+1),

also bounded by the number of odd integers in I. The additive B error is unavoidable without information about where the selected residues occur in ordinary order. In particular this estimate does not exclude a single prescribed source when X is much smaller than P.

If one samples only the h-bit cylinder, writing y=z+2^h*t over a consecutive interval of t values, the period becomes 2^(s+1-h), with the same one-residue-per-composition assertion.

For the residual checkpoint map on either parity branch `r=2v+epsilon`, the established bijective dyadic isometry in v pulls every source residue back to a unique parameter residue. Fixing the initial valuation b=v_2(H_r), each n-step,total-s odd-source word therefore occurs on one v-class modulo 2^(b+s+1), equivalently one r-class modulo 2^(b+s+2) within the selected parity branch. Complete periods give exact counts. A short interval of ordinary parameters has the same additive-error limitation. The modulus is enormous at s comparable to L_r; fixed-resolution residue frequencies alone do not control that diagonal.

## 6. A quantitative barrier to full distributional transfer on sparse parameter sets

Let Q_R be the empirical law of any R actual source offsets modulo 3^k. It is supported on at most R residues. Let P_R be ANY mixture of the conditional composition laws covered by the new partial-source theorem, with common conductor k, at least k adjusted letters, and adjusted means in a fixed compact supercritical interval K. The uniform atom estimate gives

    max_x P_R(x) <= C_(A,K) k^(-A).

Testing total variation on the support of Q_R yields

    TV(Q_R,P_R) >= 1-C_(A,K)*R*k^(-A).

Thus if k>=R^delta for some fixed delta>0, these laws are asymptotically at total-variation distance one, by taking a fixed A>1/delta. This remains true even though each component of P_R may already have been conditioned on an exponentially rare partial source cylinder.

This is a restriction on FULL distributional transfer, not on estimates for a selected bad event. It gives a precise reason to seek an arithmetic majorant of the residual bad event rather than approximate the entire R-point source law by a random-composition law.

## Remaining useful interface

The new exact cylinder theorem genuinely permits arithmetic conditioning much deeper than polynomial-probability events. The exact bad-event counts and the short endpoint-window estimates provide explicit quantities that can be carried through that conditioning. The missing step is a source-form or height argument that constrains the actual completion more strongly than its already fixed prefix, at a scale where the resulting count reaches zero or the relevant bad-event majorant vanishes.

## Parameter-isometry provenance

The parameter-class calculation uses Theorem 1 of
`collatz_ordinal/actual_parity/structure/STRUCTURE.md`
(report label `parity:isometry`), already merged before this continuation.
