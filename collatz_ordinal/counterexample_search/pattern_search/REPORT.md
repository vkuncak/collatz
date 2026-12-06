# Exact searches and uniform exclusions for long binary patterns

## Outcome and scope

No positive Collatz counterexample was found. The useful result is an exact,
finite-certificate reduction of two infinite collections of digit patterns:

| Collection | Checked structural result | Remaining family types |
| --- | --- | --- |
| Every binary motif of width at most 16, repeated any positive number of times | Every positive resulting integer greater than 1 has first descent, except for the all-one motifs excluded from this statement. There are 65,519 checked odd-motif descriptions; even motifs descend immediately. | `2^m - 1` |
| `2^L - c`, for every odd `c` from 1 through 65,535 | Every positive resulting integer greater than 1 has first descent for 32,765 of the 32,768 defects, at every admissible exponent. | `c = 1, 5, 17` |
| Finite exploratory sample of large patterned inputs | All 10,869 distinct inputs at least `2^71` have first descent. The 56 hardest shortlisted inputs were independently replayed all the way to 1. | No unresolved sampled input |

These infinite-family statements establish **first descent**, not convergence
of every member of each infinite family. They exclude a least positive
nonterminating start from the covered sets. A smaller checkpoint could
hypothetically still fail to converge unless a separate argument closes that
obligation. The 56 finite shortlisted inputs have the stronger, directly
verified conclusion that they reach 1.

The exceptional pattern types are **residuals of the specified uniform-prefix
method**, not counterexamples or evidence of divergence. Their long initial
excursions have an exact explanation given below. No literature-priority,
record-size, or universal-coverage claim is made.

All calculations use the shortcut map

```
C(n) = n/2              if n is even,
C(n) = (3*n + 1)/2      if n is odd.
```

## 1. Repeated binary motifs: a finite proof for every repetition count

Let a motif have width `w` and numerical value `a`, with
`1 <= a < 2^w`. Leading zeroes within a stated motif width are allowed.
Repeating it `r` times represents

```
N_r = a * (2^(w*r) - 1) / (2^w - 1).
```

Write `D = 2^w - 1`. Since `D` is odd,

```
D*N_r + a = a * 2^(w*r)
```

shows that the low `w*r` bits of `N_r` agree with the odd-denominator
rational `-a/D`, interpreted modulo powers of two. No claim that this
negative rational is a positive starting integer is involved.

The search follows its parity by keeping the denominator fixed and updating
the integer numerator `z`, initially `-a`:

```
z -> z/2          when z is even,
z -> (3*z + D)/2  when z is odd.
```

For a chronological parity word of length `k`, with `s` odd steps and
nonnegative affine offset `b`, the corresponding shortcut iterate is

```
C^k(n) = (3^s*n + b)/2^k
```

on its parity residue class. As soon as `3^s < 2^k`, the exact cutoff

```
cutoff = max(2, floor(b/(2^k - 3^s)) + 1)
```

makes that word a descent certificate. Choose `r0` so that `w*r0 >= k`
and `N_r0 >= cutoff`. Every `r >= r0` then has the same relevant parity
bits and a larger starting value, so the same word proves descent.
The finitely many `1 <= r < r0` are checked separately by integer replay.

### Stronger suffix interpretation

The same certificate applies with **arbitrary leading binary digits** before
the repeated suffix. Adding any nonnegative multiple of `2^(w*r0)` preserves
the needed parity bits and can only improve the strict affine descent
margin. Thus the large-repetition certificates describe complete dyadic
classes, not isolated giant integers.

### Exhaustive checked scope

`uniform_motifs.py` covers every odd `a` for every `1 <= w <= 16`, except
`a = 2^w - 1`. Its output contains 65,519 motif descriptions. These are
descriptions, not disjoint families: a nonprimitive motif can describe a
subset of a shorter motif's family.

The all-one descriptions all belong to the single family `2^m - 1`.
An even motif gives an even positive `N_r` and descends in one step; the
zero motif produces zero and lies outside the positive-integer problem.
The integer 1 is terminal and is treated separately wherever it occurs.

Recorded bounds:

- Largest uniform certificate length: **180 shortcut steps**.
- Largest repetition threshold: **12**.
- Shorter positive nonterminal inputs checked individually: **7,596**.
- Failed finite checks or unresolved motif descriptions: **zero**.
- Distinct contracting parity words used: **4,688**.

For a concrete example, take width 15 and motif `0x3a9b = 15003`:

```
N_r = 15003 * (2^(15*r) - 1) / 32767.
```

For every `r >= 12`, its recorded 180-step word has 113 odd steps,
`3^113 < 2^180`, and exact cutoff 3. The eleven shorter repetitions
also descend; their first-descent lengths are recorded independently.

## 2. Fixed defects: only three residual types in the checked range

For odd `c > 0`, consider `n_L = 2^L - c`, with `2^L > c` and `n_L > 1`.
For all prefixes of length at most `L`, its parity agrees with the negative
integer `-c`. A contracting affine prefix of that negative center therefore
gives the same kind of uniform positive-integer certificate once `L` is
large enough. All smaller admissible exponents are a finite obligation.

`fixed_defects.py` checks every odd `1 <= c <= 65,535`. It finds a contracting
prefix for **32,765** defects. The maximum prefix length and maximum exponent
threshold are both **130**. All **35,384** shorter positive nonterminal
instances also have first descent. There are no failed or unresolved finite
checks.

The only remaining defects are exactly `1`, `5`, and `17`. Their negative
centers lie on the following explicitly checked cycles:

| Defect | Negative center cycle, listed from its least absolute value | Parity period | Length / odd steps |
| --- | --- | --- | --- |
| 1 | `-1 -> -1` | `1` | 1 / 1 |
| 5 | `-5 -> -7 -> -10 -> -5` | `110` | 3 / 2 |
| 17 | `-17 -> -25 -> -37 -> -55 -> -82 -> -41 -> -61 -> -91 -> -136 -> -68 -> -34 -> -17` | `11110111000` | 11 / 7 |

Every prefix of each infinite periodic parity sequence has multiplier
`3^s/2^k > 1`. Each complete period also has multiplier greater than one.
Therefore repeating the period never produces a contracting prefix.
The independent checker verifies the actual negative transitions, every
prefix comparison, closure of each cycle, and its period multiplier.

This is an exact limitation of this uniform-prefix argument. For any fixed
finite prefix length, sufficiently long positive strings `2^L-c` follow
that prefix without descending. In fact their first descent, if it occurs,
is later than the first `L` shortcut steps. A negative cycle does not give
a cycle of positive integers.

### Closed forms for the forced initial blocks

If one of these cycle periods has length `k`, odd count `s`, and center
`-c`, then for every integer `t` with `0 <= k*t <= L`,

```
C^(k*t)(2^L-c) = 3^(s*t) * 2^(L-k*t) - c.
```

Thus the three periods have expansion ratios `3/2`, `9/8`, and
`2187/2048`, respectively. The formula gives reproducible enormous
excursions and efficient exact test inputs. It supplies no conclusion
about the unprescribed trajectory after the forced prefix.

## 3. Exploratory finite search and independent convergence replay

`search_patterns.py`, with fixed seed `20261206`, evaluated:

| Source | Distinct inputs at least `2^71` |
| --- | ---: |
| Exhaustive leading/trailing-one binary motifs of widths 2 through 12 at specified repetition counts | 8,052 |
| Reproducible wider random motifs of widths 16, 31, 63, 127, and 255 | 1,941 |
| Positive finite lifts of selected expanding parity blocks | 876 |
| Total | **10,869** |

The parity-lift constructor includes clustered, balanced, and shuffled
words whose every prefix has expanding multiplier. For a block with affine
map `(A*n+b)/2^k`, it chooses

```
n = (-b * inverse(A-2^k, modulo 2^L)) mod 2^L + lift * 2^L.
```

This forces the selected repeated block for the recorded precision. These
are positive finite integers, not their negative rational centers.

All sampled inputs produced first descent within the 250,000-step cap.
No cycle or unresolved cap case was reported. The longest observed first
descent was **23,609** shortcut steps for `2^6144 - 1`. This is a property
of this finite sample and is not a record claim.

The search shortlisted 56 distinct inputs using the largest absolute and
bit-length-normalized first-descent lengths. Its accelerated evaluator
first checked entry into the repository's recorded basin at most 100,000.
The separate verifier then replayed every shortlisted input with elementary
one-step arithmetic **all the way to 1**, so this finite convergence result
does not depend on the historical basin check. The longest full replay took
**54,101 shortcut steps**; the corresponding first entry into the small
basin was at step 53,977.

The search evaluator uses exact odd-step acceleration, exact first-crossing
calculations during halving runs, and constant-memory repeated-state
detection. Before the main experiment, its first-descent and time-to-one
results were compared with primitive arithmetic on 999 odd controls, and
396 deliberately truncated runs had their exact endpoints compared.

## 4. Evidence and reproduction

Run from this directory or provide the full script paths:

```
python search_patterns.py
python uniform_motifs.py
python fixed_defects.py
python verify_patterns.py
```

The scripts require only the Python standard library. Their finite caps,
seed, exact construction parameters, and result summaries are saved.

- `results.json`: all finite search descriptors and evaluation records.
- `uniform_motifs_summary.json`: exhaustive motif scope and bounds.
- `uniform_motif_certificates.json.gz`: all uniform motif certificates and
  finite exceptional-input records, with an uncompressed SHA-256 digest.
- `fixed_defects_summary.json`: the exact fixed-defect classification.
- `fixed_defect_certificates.json.gz`: all fixed-defect certificates and
  the three structural residual witnesses, with a digest.
- `verification.json`: independent certificate and trajectory replay.

`verify_patterns.py` does not import the search evaluator or its accelerator.
It reconstructs the relevant integers, replays ordinary shortcut steps,
checks exact affine coefficients and cutoffs, checks the modular argument
supporting all larger parameters, verifies exhaustive motif/defect scope,
and replays every finite exception. It also verifies the three negative
cycles and their noncontracting-prefix property, and replays the 56
shortlisted positive inputs to 1.

The symbolic lifting arguments above and the finite exhaustive certificate
verification together support the stated infinite-family exclusions.
They have not been formalized in Lean. They establish neither universal
first descent nor an improved complete numerical verification interval.
