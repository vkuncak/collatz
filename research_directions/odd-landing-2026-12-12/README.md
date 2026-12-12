# Odd first-return sources

Keep $S=20+27\mathbb N_0$, $L$ the first positive visit to $S$ or 1
under the shortcut map $T$, and $F(k)=\lfloor L(27k+20)/27\rfloor$.

**Every positive even $k$ either descends or has an odd $j\le144k+115$
with $F(j)=F(k)$.** This applies directly to the remaining class
$2\bmod4$ of guide S38. The same argument works when $4\mid k$, so
the earlier replacements never have to be chained.

* [Even sources](EVEN.md) and [Lean proof](../../lean/Collatz/OddSource.lean).
  The stronger $24k+19$ for multiples of four has an ordinary proof.
* [Sharpness after one halving](ONE_SHARP.md). For $k=142+192m$ the
  image increases and the least odd representative is $144k+115$.
* [Odd sources for every target](ODD.md) and [Lean right inverse](../../lean/Collatz/OddSection.lean).
  Thirteen affine rules reach any specified target in at most 25
  shortcut steps and at most four odd steps.
* [Optimal size as a function of the target](SHARP_ODD.md). A different
  set of 45 rules is optimal in size even compared to paths with
  unlimited time. These optimality claims have ordinary proofs with
  finite certificates.
* [Direct selections in Lean](../../lean/Collatz/Direct.lean). Computing
  a representative by formula avoids a linear search. Choices of
  representative can give different trajectories with the same time
  to zero.

The comparison may use a larger source. These results change the
order of induction and do not exclude even visits on hypothetical
cycles.
