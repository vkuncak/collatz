# Odd first-return sources

Keep $S=20+27\mathbb N_0$, $L$ the first positive visit to $S$ or 1
under the shortcut map $T$, and $F(k)=\lfloor L(27k+20)/27\rfloor$.

**Every positive even $k$ either descends or has an odd $j\le144k+115$
with $F(j)=F(k)$.** This applies directly to the remaining class
$2\bmod4$ of guide S38. The same argument works when $4\mid k$, so
the earlier replacements never have to be chained.

## A single class works for all indices

For every $k>0$,

$$
 F(k)<k \quad\text{or}\quad
 \exists j\equiv83\pmod{128},\qquad j\le192k+147,\qquad F(j)=F(k).
$$

The [proof using the target alone](UNIVERSAL.md) gives the stronger
$144k+115$ for even $k$ in this same class. For example
$F(30)=F(4435)=87$. The [Lean proof](../../lean/Collatz/OddSource.lean)
uses a potential that cannot grow before reaching $26\bmod27$.
At 26, reverse an odd step while the value is $80\bmod81$.
A comparison of two adjacent lengths of the final odd run then
puts the source in the required binary class. There is a separate
short argument for the direct return with parities 101.

The [inverse in Lean](../../lean/Collatz/ClassImage.lean) gives
a bijection from this one class onto the indices $f\not\equiv1\bmod3$.
For an output $f$ in that image start at $t=4f+3$. While $3\mid t$,
replace $t$ by $2t/3$. If the result is $1\bmod3$, halve it once.
The representative is $128\lfloor t/3\rfloor+83$. The code uses the
already computed $f$.

**An exact further reduction.** Keep only representatives of targets
reached by nondecreasing steps from positive indices. The
[111 progressions](TIGHTER.md) have density $131231/47775744$ among
all indices. [Finite windows](WINDOW.md) need only a sublinear number
of extra representatives above the cutoff. For $0\le k<10^6$ there are
2,747 retained starts and the extra list is empty after 252 steps of
testing. These are verification obligations, not a convergence record.

## Which map to run

[SingleClass.lean](../../lean/Collatz/SingleClass.lean) defines three
rules. Keep zero throughout. Follow $F$ over omitted strict descents.
At an omitted nondecreasing input use the unique representative above.
This defines a normalization $N$. One compressed step is $N(F(k))$.

| Lean expression in namespace `Collatz` | Retained positive indices |
|---|---|
| `OddSource.direct.retainedStep` | Every odd index |
| `SingleClass.R` | $83\bmod128$ |
| `Selected.direct.retainedStep` | The subset $H$ in [the exact count](TIGHTER.md) |

The first two use arithmetic tests. The last Lean implementation
decides membership by finite search, so it can be expensive. The
[Python calculation](check_tighter.py) uses the 111 progressions.

`SingleClass.G` numbers zero by zero and $128m+83$ by $m+1$.
For example $339\to1107\to1875$ under `R` reads $3\to9\to15$
under `G`. Lean proves that convergence of this new map is equivalent
to Collatz, and that a positive cycle exists exactly when $F$ has one.
An individual replacement can be off the original orbit. Its successor
under $F$ is on it. The result gives no bound on cycle lengths.

## Size and return-time bounds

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
* [Multiplicity of odd predecessors](SPARSE.md). Each target has
  odd sources with every prescribed odd count at least six and every
  prescribed shortcut duration at least 70, as separate assertions.
  An integer certificate also gives a uniform power lower bound.
  Arbitrarily sparse odd representatives become possible when their
  costs can grow without a linear bound.

The comparison may use a larger source. These results change the
order of induction and do not exclude even visits on hypothetical
cycles.

## Verification

From this directory run the following with Python 3.

```sh
for file in check*.py; do
    echo "$file"
    python3 -B "$file" || exit 1
done
```

[All eight outputs](CHECKS.txt) accompany the ordinary proofs.
Sharpness, multiplicities, exact densities, periods of the residue
tests and asymptotic counts are outside the Lean verification.

From `lean/` run

```sh
lean --version
lake build Collatz Collatz.Sparse Collatz.BinaryCount Collatz.PeriodicBounds Collatz.ThreeHalves Collatz.SingleClass
lake env lean CheckOdd.lean
lake env leanchecker -v Collatz
```

[Examples and axiom audit](../../lean/CheckOdd.lean) ·
[replay log](../../lean/odd_verification.txt). Lean 4.37.0-rc1
verified three kernel examples, 18 executable tests and 45 selected
axiom reports using only `propext`, `Classical.choice` and `Quot.sound`.
The kernel checker replayed all 51 project modules.
