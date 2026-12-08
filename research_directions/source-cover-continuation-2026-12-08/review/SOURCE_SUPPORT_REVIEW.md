# Independent review of shallow prime-support growth

Date: 8 December 2026. Reviewer: `/root/survivor_dynamics`.
Scope: internal mathematical and implementation review, not external
peer review or formal verification.

Reviewed proof:
[SHALLOW_PRIME_SUPPORT.md](../source/SHALLOW_PRIME_SUPPORT.md).

SHA-256:

    90978c4eb48a4fd2a7770b42ba97f6516e6c9d36852cf8a4410739e8d221b250

Reviewed verifier SHA-256:

    87ee90243ef25dca1c19e37c09e505ad1975693b9e3ab6ded9103d5ba8af05f2

Reviewed receipt SHA-256:

    b964b3a5a8b137006cfa12c6ddce84dd8a330ccbb8e56e700e28ca800e00341d

## Outcome

The stated support inequality and its residual-parameter consequence are
correct under the complete retained actual loss-failure hypotheses.
No mathematical correction is requested. The result is a necessary
condition on a hypothetical actual survivor; it supplies no prime-support
upper bound and no actual survivor existence statement.

## Independent check of the published input

I opened the [Beukers--Schlickewei author manuscript](https://www.researchgate.net/profile/F-Beukers/publication/27708784_The_equation_xy1_in_finitely_generated_groups/links/53e731ea0cf25d674ea587e4/The-equation-x-y1-in-finitely-generated-groups.pdf)
and checked Theorem 1.1 on its first page. It applies to the rational-power
closure of a finitely generated subgroup of `(C*)^2` of rank `rho`, and
bounds solutions of `X+Y=1` by `2^(8rho+8)`. The manuscript displays a
2007 typesetting date, distinguished in the component source audit from
the 1996 journal publication. The direct published-scan URL was
inaccessible through the retrieval tool in this review; I did not infer
that its full proof had been independently reverified.

The theorem permits the negative second coordinate used by the local
application. Its rank, rather than the number of distinct primes
occurring anywhere in its generators, is the relevant parameter.

## Mathematical checks

1. **Shifted defect.** Appending a letter gives exactly
   `E(Wa)=3E(W)+2^w(2^a-2)`. Positive valuations make every summand
   nonnegative, and zero defect is equivalent to an all-one word.
   Its shifted multiplier is precisely `(3/2)^D`; no intermediate
   word positions have been omitted.

2. **Short nonzero-return count.** Seven consecutive zero-defect
   return edges multiply `y+1` by at least `(3/2)^7>17`, contradicting
   the ratio of endpoints in the specified shifted interval. Deleting
   the short nonzero and long edges therefore leaves components with
   at most seven vertices. The resulting `E<=7(1+F+B_long)` also
   handles an empty selected chain. The note separately treats the
   `E<=1` case before using the total return span. The long-return
   bound charges their full lengths, not a selected subset of their
   valuations.

3. **Effective constants.** Substituting the preceding strict
   occupation lower bound gives the stated slope
   `110909/144000000` and intercept `28603677/7000000`. Their
   difference from `m/2000` is increasing and has the positive
   stated margin at `m=20000`. The strictness needed in subsequent
   logarithms and integer rounding is retained.

4. **Finite word dictionary.** The two selected endpoint coefficients
   give `|D*kappa-w|<4`. Together with `D<=255` and
   `3^255<2^405`, this gives `w<=408`. Counting all positive words
   with total at most 408 deliberately enlarges the dictionary and
   yields `2^408-1`; it makes no assertion about the actualness of
   every word in that enlarged set.

5. **Coefficient-pair rank cost.** For a fixed nonzero-defect word,
   the equation becomes `(2^w/E)Z'+(-3^D/E)Z=1`. The endpoint
   prime-support group has product rank `2sigma`. Adjoining the
   single coefficient pair raises rank by at most one, independently
   of how many primes occur in the defect or coefficients. The bound
   per word is therefore `2^(16sigma+16)`. Omitting that extra
   generator would not be justified. Negative signs contribute
   torsion and do not invalidate the complex-group theorem.

6. **Distinct occurrences.** The order-rigidity theorem supplies
   distinct starting states on this exact guarded horizon. For a fixed
   word, scaling its two coordinates is injective, so different
   occurrences cannot evade the solution bound by representing the
   same pair repeatedly. Summing over fewer than `2^408` words
   gives the strict bound `F<2^(16sigma+424)`.

7. **Parameter conversion.** With `a=3^r`, the exact floor identity
   is `m=4a-14+floor((2a+1)/8)`, hence `m>=4a` for `r>=4` and
   `m>=27870` for `r>=8`. Therefore `F>3^r/500` in the applicable
   nontrivial range. Using only `kappa>3/2` and `500<2^9`
   gives `sigma>(3r-866)/32`. The floor-plus-one rounding and
   trivial treatment of `4<=r<8` are correct. For `r>=834`, the
   simpler lower bound `floor(r/16)` follows, covering every nonbase
   member of the certified progression.

8. **Conditional exclusion.** If a separate argument bounded the
   shallow union by `sigma_0` primes, the displayed condition
   `3r>=32sigma_0+866` would contradict the strict lower bound.
   This is correctly presented as a sufficient conditional criterion,
   with the upper-bound premise still unproved.

## Verification and dependency scope

I read the completed verifier and its recorded 251,827 exact assertions,
and checked all five receipt source bindings against the available
bytes. I did not rerun or double-count that suite. Its independent
ordered-numerator formula checks the defect recurrence and actual
terminal-odd cylinders. Its abstract chain enumeration checks the
seven-vertex accounting; rational arithmetic checks the effective
constants, cutoffs, and rounding. The actual `r=4` control stops at
the known first barrier failure and is explicitly not a survivor.

The Beukers--Schlickewei bound and the inherited Rhin theorem used for
distinctness remain published mathematical inputs, not outcomes of the
finite code. The support counted is the **union** of primes over all
selected shifted states, not a lower bound for each individual state.
No prime restriction on unselected intermediate states is assumed.
The original source, target, horizon, total, guards, and endpoint contract
are preserved; no hypothetical moving-horizon density substitution is
used. Frozen historical files were not modified by this review.
