# Independent review of the deeper-conductor component

Reviewed `../conditional-depth/DEEP_CONDUCTORS.md` and
`../conditional-depth/deep_conductors.tex`, together with the required
finite lower-tail identity in `SMALL_TAIL_AND_CARRY.md`
and the non-Haar proof in `NON_HAAR_PERIODIZATION.md`.

**Result: passed.** No mathematical correction is required for the stated
positive extension or the three resonance conclusions.

1. Padding by d one-valuations is exactly the `(d+1)`-bit cylinder of
   `2^(d+1)-1`: its first d valuations are one, its censor has `p=d,c=1`,
   and the remaining law is precisely `C_(m,u)`. The displayed deterministic
   offset shift has the correct power `3^m*2^(-(u+d))`. For
   `d<=D log(m+1)` the original mean stays in a fixed supercritical compact
   interval. Applying the established logarithmic-source theorem at the
   full padded conductor therefore proves the claimed extension.
2. The modular-to-real identity cancels the dyadic denominator without
   error. The non-Haar argument is valid at mean two: Haar periodization
   forces absolute continuity of the real law, which gives the required
   Riemann--Lebesgue limit. At means above two the contraction factor alone
   suffices. Joint continuity and compactness give the finite harmonic
   detection statement, and dividing out `3^v` gives exactly the stated
   conductor loss. The final conductor exceeds m uniformly for large m.
3. For a fixed rational supercritical mean, the holomorphic upper-half-plane
   transform cannot vanish on an open real interval. Reflection across a
   zero boundary interval and the identity theorem are applicable. The
   irrational rotation is `a/kappa`; its irrationality follows from that of
   kappa. The positive-density conclusion at the exact primitive conductor
   follows with no hidden averaging in the total.
4. The finite lower-tail estimate, rather than convergence in law, is the
   needed input at the shrinking Fejer scale. With
   `H=ceil(L*tau^(beta/(1-beta)))`, the scale lower bound holds for
   `E=D/(1-beta)+1`. The kernel is at least `4(H+1)/pi^2` on the stated
   interval; twice the sum of its positive-frequency weights is H.
   Hence some coefficient is at least `1/H`, and reducing its power of
   three gives the displayed primitive witness, with an `O(log m)` loss.
5. The growing-mean counterexample's composition tail and phase estimate
   are valid for m>=4. Its mean and relative-slack restrictions are honestly
   distinguished from the unresolved fixed-compact-mean, fixed-linear-slack
   regime.
6. The diagnostic recurrence is exact: split according to whether the
   last part exceeds one, or equals one. In the latter case
   `B_l=3B_(l-1)+2^(v-1)`, which reduces the conductor by one. Its zero
   boundary convention is sufficient.

The elementary finite lower-tail identity requires `m>=2` at its equality
endpoint. The underlying source note states this explicitly; all its uses
in this component are at sufficiently large m. No additional test is needed
for these direct proofs. None of the conclusions supplies a probability law
for a prescribed integer's actual forward trajectory.
