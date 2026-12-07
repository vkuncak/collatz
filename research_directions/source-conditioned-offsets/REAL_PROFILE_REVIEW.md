# Independent review of the real resonance profile

Reviewed file: `../residual/REAL_RESONANCE_PROFILE.md`, including Sections 1--5 and the exact positive-moment threshold in Section 2a.

**Verdict: the mathematical statements and their proofs pass.** This is a proof review, not an independent claim of literature priority. Bibliographic metadata for the two general perpetuity references was not separately audited in this review.

## Points checked

1. **Uniform fractional moment and truncation tails.** The derivative of `log r_mu(theta)` at zero is strictly negative uniformly on a compact supercritical mean interval. The negative-binomial likelihood ratio is bounded for prefixes of length at most half the total. For longer prefixes, its `sqrt(m)` loss is absorbed by geometric decay. Taking `rho=sqrt(r_0)` gives the stated bound `C_K rho^J` uniformly even when `J` is close to `m`. Neither the moment bound nor the tail bound retains a `sqrt(m)` factor.

2. **Quantitative prefix coupling.** The first `T` separator indicators are a sample without replacement from a population with `m-1` successes and `s-m` failures. Coupling to sampling with replacement fails with probability at most `T(T-1)/(2(s-1))`. The difference between success parameters `(m-1)/(s-1)` and `m/s` is `O_K(1/m)`, so the second coupling costs `O_K(T/m)`. With `T=ceil(4 mu_+ J)`, the iid success count is below `J` with probability at most `e^{-J}`. The stated small fixed `c_K` can ensure both `T<=s-1` and `J<m`; on the successful coupling the first `J` gaps coincide. Thus the total variation bound `C_K J^2/m+e^{-J}` is correct.

3. **Characteristic-function rate.** Truncation at `J=C_K log(m+1)` costs `O_K,T(rho^J)` on each side. Comparing bounded truncated characteristic functions costs at most twice total variation. This proves the uniform `O_K,T(log^2(m+1)/m)` rate. A larger constant handles the finitely many `m` for which the chosen `J` is not yet below `c_K m`.

4. **Weak continuity and non-atomicity.** Finite geometric vectors depend continuously on the mean; uniform fractional tails pass this to the perpetuity law. The maximal-atom argument is valid: a positive supremum atom mass is attained, and the affine recursion would force infinitely many distinct preimages to have that same positive mass. No absolute continuity or high-frequency Fourier decay follows, and neither is claimed.

5. **Exact positive-moment threshold.** Subadditivity for powers at most one and Minkowski for powers at least one prove sufficiency when `R_mu(t)<1`. If a finite positive moment existed with `R_mu(t)>=1`, strict pointwise domination of the multiplicative term by the full recursion would contradict its moment identity. The first moment is therefore `1/(mu-2)` for `mu>2` and infinite for `log_2 3<mu<=2`, while the random variable is finite almost surely throughout the supercritical range.

6. **Primitive resonances.** Multiplying the dyadic offset character by `2^s` exactly cancels its denominator modulo `3^k`. The identity with the real characteristic function is algebraic and does not conflate real and 3-adic convergence. Multiples of three can be avoided when approximating a real frequency to within twice the mesh. The Holder-continuity error is uniform on compact real frequency intervals.

7. **Residual-source phase.** With `k=L+m+2`, multiplying the formal endpoint by `2^(s+b+6) ell` gives numerator

   `ell(3^(L+2+m)+c_r 3^m+2^(b+6) B_m)`.

   Its leading power contributes exactly the integer `ell` to the phase. The remaining source phase equals both `c_r ell/3^(L+2)` and `c_r tau_r Gamma_r/2^(b+6)`, as claimed. The constants `c_r` belong to `{13,29}`. The dependency `b=O(r)` is supplied by the existing report's Lemma `p173effrun:run` at time zero (with the case `b=0` immediate). The inequalities `k>=25L/8+1` and `2^32<3^25` give an exponentially small resonance mesh after its `2^O(r)` factor. Since the mean lies in a fixed compact interval above `log_2 3`, `Gamma_r` also decays exponentially.

8. **Mean-free support bound.** The number of positive `m`-part compositions of total at most `4L` is `binom(4L,m)`. Smoothing inside fibers retaining `floor(L/2)` ternary digits has maximum individual mass at most `3^{-(k-floor(L/2))}`. Testing on the original support gives the stated total-variation lower bound. The exact inequality `2^32<3^21` makes it tend to one.

## Scope retained

All conclusions concern the stated composition ensemble or its deterministic real law. The exact source filter can select one word. No profile, non-atomicity statement, or moment estimate is used to assert typicality of that selected word. The full-source arithmetic gap therefore remains open.

## Integration arrangement

The uniform moment and truncation-tail proofs have been written in `real_offsets_appendix.tex` with labels `realoffset:moment` and `realoffset:tail`. The remaining profile results can follow in the companion `real_profile_appendix.tex`; both files contain subsections only, allowing one parent appendix with label `realoffset:appendix`.
