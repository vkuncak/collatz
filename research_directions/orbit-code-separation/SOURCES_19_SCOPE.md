# Paper 19: scope of integer conditioning and possible use

Read [paper 19](https://rstation.ai/problems/collatz/papers/19), v2 (22 October 2026), Sections 9, 9.2, 10.6 and 10.1. The conditioning claims assessed below remain unaudited; the orbit and integer-code components have separate self-contained reconstructions.

## Source statements being assessed

Section 9 assumes Z(e)=a and uses outer codes and inverse parents U(x_j)=x_(j-1). Section 9.2 fixes a positive odd unit a and states

    (1/K)sum_(k=1)^K 3^k nu(dR × (a+3^k Z_3)) -> h(a) mu_a.

Normalization uses averaged total mass; mu_a is an inverse Doob law. Individual-depth and moving-root rates are absent.

    P_h(a,x)=3*2^(-v_2(3x+1))*h(x)/h(a),  U(x)=a.

Section 10.6 studies stationary dyadic pushforwards on

    (R × Q_3)/diag Z[1/3],

using finite-partition and weak estimates.

Audit dependencies: Leen's orbit sparsity; Valbuena's trace; El Jaouhari's atom floor; paper 12's inverse law/selection. Quotient upper bounds use geometry, coupling, and digit entropy.

## Independent direction-of-coding check

The actual forward valuations of 5 are (4,2,2,...). Substituting these, in that order, into the outer-prefix series gives

    1/16 + (3/64)sum_(j>=0)(3/4)^j = 1/4,

both over the real numbers and over Q_3. It does not give the source 5. Thus the naive identification of an actual forward word with an integer-rooted outer code is false, even for a small convergent integer.

The correct inverse relation is a=R_j+A_j x_j, with x_j a predecessor of a. Our forward relation is y_j=(3^j/2^S_j)y0+F_j. Reversing a finite uniform word preserves an ensemble law, but it does not reverse the infinite actual orbit of one specified integer into a compatible inverse path rooted at that same integer.

Reversing a finite actual segment instead gives an inverse prefix rooted at its terminal value y_j. These roots move as j increases. A special construction under a hypothetical no-descent premise is not ruled out by the example at 5, but such a construction would be an additional arithmetic theorem.

## Why the stated limits do not close our gap

Three additional statements would be needed for a transfer to the residual family.

1. **A forward-to-inverse arithmetic relation.** A probability law on predecessors does not identify the future of the root. The calculation at 5 rules out the simplest proposed identification.
2. **Uniformity along the required roots and depths.** A limit for each fixed a does not permit substituting a=a_r tending to infinity while the conditioning depth changes with r. A proof would need an explicit bound with both dependencies visible, and the correct total-mass normalization retained.
3. **Sufficient precision after the actual-source restriction.** Our exact height theorem makes the remaining source event a zero-or-one-word event of conditional mass 1/M0 when present. An absolute distribution error above that scale cannot exclude it.

The normalization issue can be seen algebraically: dividing a sum of finite measures by its total mass produces an average of their normalized probabilities weighted by their masses. It need not equal the equally weighted average. A transfer cannot exchange these two operations.

The quotient also cannot distinguish the residual sources by itself: (a,a) belongs to the diagonal subgroup for every integer a, so every such pair has quotient class zero. A source-specific estimate would have to recover the discarded lift label through additional arithmetic information.

## A possible deterministic use of the sparsity input

The accompanying `UNIFORM_ORBIT_SPARSITY.md` now proves the required bound independently, with theta=39/40 and an explicit constant, and `INTEGER_CODE_GAP_RECONSTRUCTION.md` reconstructs the integer-code conclusion. This is a reconstruction of established theory: Garcia--Tal, *A note on the generalized 3n+1 problem*, Acta Arithmetica 90 (1999), 245--250, equation (6) and Corollary 1, already give a power times logarithm interval bound for every infinite orbit. Their primary paper has been read. The present proof does not depend on their separate Heppner input. In general, a bound

    #(O ∩ [b,b+M)) <= C_theta M^theta,   theta<1,

has been independently established for every set O of distinct values of an actual forward orbit. For a distinct orbit segment lying above N, dyadic shells then give

    sum_(x in O, x>=N) log(1+1/(3x))
      <= C_theta/[3(1-2^(theta-1))] * N^(theta-1).

Indeed the shell [2^j N,2^(j+1)N) contains at most C_theta(2^j N)^theta points, each contributing at most 1/(3*2^j N); sum the geometric series.

This would replace a finite-horizon correction bound of order n/N by a horizon-independent bound until the first repeated state. It would not force a coefficient crossing. Repeated cycle visits require separate treatment, and at our present n=O(log N) horizons the elementary n/N bound is smaller. Thus this input is potentially useful for unbounded-time arguments, but it is not the missing current forward-transfer theorem.

## Recommended audit boundary

The orbit-sparsity and exact integer-code pieces now have self-contained proofs in the companion notes. The trace/atom-floor/inverse-law dependencies still require separate audit. Within the conditioning argument, the retained terminal ternary digit, exact inverse-path probability, and bounded-selection step must be preserved before taking the Cesaro limit. None of those audits alone supplies moving-root control or the forward arithmetic relation.

The appropriate use at present is as a carefully scoped literature lead and a source of candidate deterministic inputs. It should not be cited as already resolving actual forward parity selection or universal Collatz convergence.
