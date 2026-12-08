# Independent review: switches in a prescribed interior carry cell

**PASS for the stated theorem and finite witness claims, 7 December 2026.**
No mathematical gap was found. The result concerns a precisely stated
formal relaxation: it does not prove exact middle membership, full source
matching, or an actual surviving residual trajectory.

## Reviewed versions and executable evidence

| Item | SHA-256 |
| --- | --- |
| `INTERIOR_BLOCKS.md` | `bf435803cb2d946b3e009d4037f266a22c447b3e8dc604e64c7cdb08f86200e9` |
| `check_interior_blocks.py` | `e06e882f2a43f0e3f4de2f68ecaeecc21d75dee419df27ae5205d3ded1c85530` |
| `interior_blocks_receipt.json` | `29ca0f95c026934984d2f53e231e67fe2a807530d4f16c2c2da3e932a950d7b0` |
| `check_block_receipt.py` | `9f9a3c461713d2515bf0c8adffbb97acca0ba41150f39f2625183ac4e6ff8aa3` |
| `block_comparison_receipt.json` | `7cc513c44f76aa433053027fbfc22735bae1365a99945cfad965f342353c34cd` |
| `../../research_report/sections/interior_cell_arithmetic.tex` | `cd91cccbbc7b0c4672ec5acc6abfb9c26f77f5639ef2630ebc1e54d3a473799f` |

Paths above are relative to this review's repository directory,
`research_directions/interior-block-phase-defects/`.
The independent checker is `check_block_receipt.py`, with output
`block_comparison_receipt.json`. It imports no block or benchmark
driver. It independently completed **92,535 exact assertions** over all
**33 cell/modulus controls and 99 saved sample words**. The original
block receipt contains 94,662 assertions. No historical large suite was
rerun.

```sh
python research_directions/interior-block-phase-defects/check_block_receipt.py
```

The command is run from the repository root; the script itself resolves
its inputs relative to its own file and can also be invoked from another
working directory. During integration, only the two input locations were
made portable: `BLOCKS` now uses `Path(__file__).resolve().parent`, and
`SHARED` names the sibling benchmark directory. An independent textual
diff confirms that no checking logic changed. The rerun again passed all
92,535 assertions; its reviewer and receipt hashes are recorded above.
All previously reviewed producer, input, and mathematical-source hashes
remain unchanged.

The six selected cells exactly match the frozen shared benchmark. The
final finite prose has been checked against the updated receipt: tested
moduli are 5,7,11,29 for r=4 and 5,7,11,29,35,77,109 for r=5.

## Hypotheses and source-versus-target checks

The original target remains N=2^L−1; z is the normalized source. The
actual prefix's original-target survival implies its coefficient barriers
by the report's **Exact guarded-source equivalence**, not by survival
alone in an arbitrary Collatz problem. Its range applies here:
r≥4 gives L≥163, and floor(17L/8)≤3L−2. The condition Gamma0>1 is
retained. This dependency is already available in
`residual_carry_pruning.tex` and `residual_bridge_problem.tex`.

For a standalone exposition it would help to name that dependency at
the start. It is not an additional unproved premise. For any subsequent
formal composition satisfying S_i≤U_i, the original-target claim can
also be read directly from

\[
x_i=\Gamma_i(N+1)
 +\frac{c_r3^i}{2^{6+b+S_i}}
 +\frac{B_i}{2^{S_i}}>N.
\]

This proves a real inequality only. It does not assert integrality or
oddness of an unexposed formal checkpoint.

## Reservation, suffix and extremal constants

The pair slots are valid because U_(i+2)−U_i≥3, and initial slack
U_p−t≥1 supplies the possible first valuation 2 in each pair. The total
after q pairs is always t+3q. The inequality
3^(2q+7k)>2^(3q+11k) gives u−m≥q+4k, so the remaining total
u−3q−v is at least its remaining length m−2q−k.

For the exact candidate suffix, every reverse valuation lies in 2,…,5.
The inverse table makes each predecessor positive, odd, nondivisible by
three, and at least its successor. Thus the suffix is an actual integer
orbit from its own source Z. Its reverse totals satisfy 2j≤v_j≤5j and
s−v_j≤U_(n−j). The formal near-completions retain the same suffix
symbols without asserting their suffix start is Z. That distinction is
correctly stated in both the note and manuscript.

The lower-extremum identity is correct:

\[
G_-=5\Lambda(1-\rho)+
\Lambda\rho\bigl(1-(2/3)^\ell\bigr)+F_V<1+5\Lambda,
\quad \rho=(8/9)^q.
\]

Here the pair numerator is 5(9^q−8^q), the minimum middle numerator
is 3^ell−2^ell, and F_V<1 because every suffix valuation is at least
two. W>12Lambda places the lower central-band edge above this minimum.

Reserving the pairs changes only the first 2q noninitial cumulative
coordinates. The suffix can change only the last 7k−1 coordinates:
at distance at least 7k from the endpoint, the original barrier still
fits below the remaining-total cap. The sets are disjoint under
m≥2q+7k+1. Each old maximum summand is below Gamma/3, so

\[
G_+>A-\Gamma(2q+7k-1)/3.
\]

W>2Gamma q places the upper central-band edge below this maximum.
Consequently the extrema bracket the originally prescribed Y, not a
replacement endpoint chosen after the switches.

## Interpolation and exact switch diameter

Only free middle coordinates are lowered, in chronological order.
Lowering a coordinate preserves strict increase from the preceding
coordinate and cannot violate the next one. Every unit lowering changes
the endpoint by less than Gamma/6. The bracketing extrema therefore
give 0≤X0−Y<Gamma/6 while preserving the slots, suffix and total.

The switch increments and their sum are exactly

\[
\Delta_j=2^{t+3j+1}3^{n-p-2j-2},\qquad
2^{-s}\sum_{j=0}^{q-1}\Delta_j
 =2\Lambda\bigl(1-(8/9)^q\bigr).
\]

There is no interaction term because every slot has the same total
under either choice. With Lambda≤1/12 and Gamma<2, the sum of the
interpolation error and switch diameter is strictly below one half.
The result is the prescribed half-open cell [Y,Y+1/2).

## Modulus saturation and the missing dyadic bits

Every increment is a unit modulo M when gcd(M,6)=1. If a proper
nonempty residue set E failed to grow under adjoining a unit a, it would
satisfy E=E+a. Since a generates the additive group modulo M, that
would force E to be the full group. Hence q≥M−1 switches cover all
residues. The conclusion is per modulus; simultaneous constraints
require their least common multiple to satisfy the same budget.

The prescribed prefix includes its terminal oddness bit, so its full
source cylinder is modulo 2^(t+1). Each switch increment is divisible
by that power and by 3^k. The required numerator also has the suffix
congruence because 2^vY=3^kZ+B(V). These assertions impose neither
the remaining source bits nor exact equality with the required numerator.

If two switch patterns first differ at slot j, their numerator difference
has exact dyadic valuation t+3j+1. Later increments have strictly larger
valuation and cannot cancel that bit. Since t+3j+1<s+1, distinct patterns
cannot both satisfy the complete source congruence. This proves both
distinctness and the stated limit on actual source-compatible patterns.

## Growing budget and the infinite residual class

At critical total each noninitial maximum summand exceeds Gamma/6.
The estimates

\[
A>\Lambda/3+\Gamma(m-1)/6,
\quad W>\Gamma(m-14k+1)/6-1-2\Lambda/3,
\]

give W/(2Gamma)>(m−14k−9)/12 using Gamma>1 and
Lambda<Gamma. Under Lambda≤1/12 and m≥14k+12 the same estimate
gives W>1≥12Lambda. The proposed linear modulus range also satisfies
the length budget. The constants 14k+12 and 14k+9 are sufficient;
optimality is not claimed.

For the progression r=4+2^54 j write r=2v. On the even branch,

\[
H(v)=\frac{27\,9^{9^v}+13}{64}.
\]

Two applications of
v2(9^a−9^b)=3+v2(a−b) show
v2(H(v)−H(w))=v2(v−w). Thus v≡2 mod 2^53 preserves H mod
2^53. Since the base checkpoint has b=1, this preserves z modulo
2^52 and the complete actual sixteen-step prefix of total 51.
The dependence on normalization is correctly accounted for; one bit is
lost in dividing H by two.

With fixed prefix and b, every prefix coefficient grows by
(3/2)^(L−163). At checkpoint 16 its base value is
3^181/2^221>24, so Lambda=Gamma/Gamma_p<1/12 throughout the
progression. For fixed k=9, m grows without bound. This certifies the
theorem's hypotheses on an infinite residual parameter class without
claiming that its formal completions are actual long trajectories.

The independent finite checker additionally verifies the retained
checkpoint/source residues for j=0,1,2,3,17 by nested modular powers.
These samples calibrate the exact argument; the infinite conclusion
comes from the valuation identity, not from those samples.

## Finite replay and manuscript scope

The independent replay checks every saved word's exact weighted numerator,
pair switches, complete prefix congruence, suffix ternary congruence,
all cumulative barriers, and every formal checkpoint against the original
N. Every saved word has 0<X−Y<1/2 and fails full source matching. It also
reconstructs the reserved maximum backwards and verifies the saved
chronological interpolation changes and residue-set growth.

The exact q limits are 28 for r=4 and 111 for r=5. Thus the theorem
covers all coprime moduli through 29 and 112 respectively; the finite
receipt constructs only the listed selected moduli. This distinction is
maintained in the updated note and TeX draft.

The manuscript's main theorem, proof, conservative budget and infinite
class agree with the note. The root author has applied the suggested
wording “for each integer 1≤M≤q+1” to make the positivity of the
auxiliary modulus explicit; the hash above records that update.
The manuscript's separate table of
twelve deeper-prefix exclusion calibrations was read for context, but
was **not independently replayed in this review**; it is a separate
component and is not used in the theorem or this finite receipt.

The claimed obstruction is therefore correctly scoped: the conjunction
of the specified real cell, observed prefix, candidate suffix, formal
guards and a coprime modulus in the stated budget cannot exclude all
formal candidates. The exact source-compatible middle problem remains
open.
