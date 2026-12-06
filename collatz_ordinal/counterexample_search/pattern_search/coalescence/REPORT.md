# Coalescence filters for the three fixed-defect residual families

## Result

For the three families `n = 2^L - c`, with `c = 1, 5, 17`, the stored
coalescence certificates give necessary congruence conditions on a **least
nonterminating start**. They are uniformly valid for **every `L >= 7`**.
Restricting a large-input experiment to `L >= 75` is therefore sufficient.
The threshold 7 is a common proved threshold; no optimality claim is made
for the smallest threshold needed by each individual congruence.

The exact surviving exponent sets from the stated search have minimal
period **1458**:

| Defect `c` | Surviving classes modulo 1458 | First surviving `L >= 1,000,001` | First surviving `L >= 10,000,001` |
| --- | ---: | ---: | ---: |
| 1 | 438 | 1,000,003 | 10,000,005 |
| 5 | 672 | 1,000,001 | 10,000,001 |
| 17 | 673 | 1,000,003 | 10,000,001 |

The complete residue lists and their explicit merger witnesses are in
`coalescence_filters.json`. A surviving class means only that it passes
these filters. It is not evidence of divergence and is not a proof that
the corresponding number is a least counterexample.

A coarse, easy-to-use consequence is:

- For `c=1`, require odd `L`, reject `L = 5 (mod 6)`, and reject
  `L = 13 (mod 54)`.
- For `c=5`, require odd `L` and reject `L = 31 (mod 54)`.
- For `c=17`, require odd `L` and reject `L = 29 (mod 54)`.

Additional exclusions modulo 486 and 1458 are tabulated below. Increasing
the source-word cap from 18 to 22 added no further residue exclusions within
the stated modulus cap. This finite stabilization is not a completeness
theorem for arbitrary longer words or larger moduli.

## 1. Why coalescence excludes a least nonterminating start

Suppose `m<n` are positive integers and finite actual trajectories from them
reach a common value `y`. Their eventual behavior after that checkpoint is
identical. If `n` failed to reach 1, then `m` would also fail, contradicting
minimality of `n`. The same argument applies to a least start with an
unbounded orbit.

This conclusion differs from first descent. In particular, a smaller input
can enter a nontrivial cycle from outside that cycle. Its existence does
**not** contradict `n` being the minimum *on the cycle*. These filters are
for least nonterminating or least unbounded starts, not an automatic
replacement for minimum-on-cycle constraints in cycle enumeration.

### Existing coalescence result used here

Hercher's Lemma 9 states that when an odd input's maximal initial odd run
has length `k` and the subsequent even run has length at least two, its
trajectory merges with that of `(n-1)/2`:

```
C^(k+2)(n) = C^(k+1)((n-1)/2).
```

His Remark 10 applies this to a smallest unbounded start. The primary source
is [Christian Hercher, *There are no Collatz m-Cycles with m <= 91*,
arXiv:2201.00406v3, Lemma 9 and Remark 10](https://arxiv.org/html/2201.00406v3).
The other affine filters and the bounded classifications below are derived
and checked directly in this directory; no novelty claim is made.

## 2. Immediate exclusions and a limitation of direct preimages

### Mersenne inputs

For `n=2^L-1`, the maximal initial odd run has length `L` and ends at
`3^L-1`. If `L` is odd, the next even run has length one. If `L` is even,
its length is `2 + v2(L)`, hence at least three. Hercher's merger excludes
every even exponent from least-counterexample consideration.

For even `L >= 4`, the merger is explicitly

```
n = 2^L - 1,
m = 2^(L-1) - 1 < n,
C^(L+2)(n) = C^(L+1)(m) = (3^L-1)/4 > 2.
```

### Defects 5 and 17

For `c=5`, the first odd/even run lengths are 2 and 1 when `L>=4`.
For `c=17`, they are 4 and 1 when `L>=6`. Thus the initial-even-run test
alone does not eliminate their large exponents.

For either defect and even `L`, however, `n=2^L-c` is 2 modulo 3, and

```
m = (2*n-1)/3
```

is a positive odd integer smaller than `n`, with `C(m)=n`. This excludes
all even exponents in those two families.

For **odd** `L`, both families have `n=0 (mod 3)`. They have no smaller
positive preimage of any length: an odd shortcut step never outputs a
multiple of three, so the only predecessor of a multiple of three is
twice that number. Iterating backwards shows that every preimage is
`2^j*n >= n`.

Therefore arbitrarily deep direct-preimage searching cannot remove these
odd-exponent cases. Coalescence at a *later* checkpoint remains possible,
and produces the exclusions in the next section.

## 3. Explicit small congruence filters

For a word `Q` of length `h`, with `t` odd bits and affine offset `b`,

```
C^h(m) = (3^t*m+b)/2^h.
```

If `3^t>2^h` and `m=(2^h*n-b)/3^t` is a positive integer, it is smaller
than `n` and reaches `n` along `Q`. Integrality gives the exact parity
guard: the chronological affine numerator determines a unique residue
modulo `2^h` because `3^t` is odd.

Some short filters have particularly simple formulas:

| Defect | Exponent excluded | Smaller start `m` | Word from `n` | Word from `m` |
| --- | --- | --- | --- | --- |
| 1 | `L=5 (mod 6)` | `(8*2^L-13)/9` | empty | `110` |
| 1 | `L=13 (mod 54)` | `(64*2^L-137)/81` | empty | `111010` |
| 5 | `L=31 (mod 54)` | `(64*2^L-353)/81` | `1101` | `1111011100` |
| 17 | `L=29 (mod 54)` | `(64*2^L-1121)/81` | `111101` | `111101111100` |

“Empty” means the smaller input reaches `n` itself. In the last two rows,
the common checkpoints are respectively

```
27*2^(L-4)-7,
243*2^(L-6)-61.
```

For all indicated exponents at least 7, the formulas give positive integers
strictly smaller than `n`. The congruences are exact integrality conditions,
not numerical approximations.

## 4. Complete compact exclusion table from this bounded search

All even exponents are excluded. Among odd exponents, reject the following
residues. The union of these clauses has the exact surviving counts in the
opening table.

| Defect | Modulus | Excluded odd residues |
| --- | ---: | --- |
| 1 | 6 | 5 |
| 1 | 54 | 13 |
| 1 | 486 | 103, 253, 279 |
| 1 | 1458 | 225, 265, 373, 405, 415, 733, 825, 835, 919, 1009, 1389, 1413 |
| 5 | 54 | 31 |
| 5 | 486 | 47, 217, 229, 255 |
| 5 | 1458 | 57, 155, 177, 365, 379, 391, 397, 499, 637, 735, 827, 973, 1173, 1181, 1277, 1345, 1389, 1415 |
| 17 | 54 | 29 |
| 17 | 486 | 173, 223, 287, 345 |
| 17 | 1458 | 7, 35, 105, 263, 291, 385, 449, 451, 507, 509, 577, 727, 821, 1107, 1119, 1253, 1367 |

These clauses are **sufficient exclusion conditions** from a bounded
construction. They are not a classification of every possible coalescence
or every possible first-descent argument for the three families.

## 5. General symbolic construction and exact thresholds

Let `P` be a prefix of the actual negative-center trajectory starting at
`-c`, with length `j`, odd count `s`, and endpoint `z<0`. For `L>=j`, the
corresponding positive trajectory has checkpoint

```
y = 3^s*2^(L-j) + z.
```

For another word `Q`, let its length, odd count, and offset be `h,t,b`.
An input reaching that checkpoint along `Q` must be

```
m = (B*2^(L-j)+E)/a,
a = 3^t,
B = 2^h*3^s,
E = 2^h*z-b.
```

The implemented uniform filters require the positive slope gap

```
G = a*2^j-B > 0.
```

Then `m>0` and `m<n=2^L-c` follow from the exact inequalities

```
B*2^(L-j)+E > 0,
G*2^(L-j)-E-a*c > 0.
```

Each certificate stores a lower exponent at which both inequalities hold.
They remain true at every larger exponent. The common classification uses
`L>=7`, above every required threshold in the saved clauses.

For integrality, first divide by `3^min(s,t)`. If this does not divide `E`,
there is no exponent satisfying that candidate merger. If `t<=s`, the
remaining condition is constant. Otherwise, with `q=t-s`, it becomes

```
2^(L+h-j) = -E/3^s  (mod 3^q).
```

The right side must be a unit. Powers of two have exact order
`2*3^(q-1)` modulo `3^q`, yielding an explicit congruence for `L`.
The script computes the discrete logarithm by exact successive lifting,
testing the three lifts at each power of three. The verifier checks both
the resulting congruence and the asserted order directly.

### Stopped-at-one condition

All stored positive merger checkpoints exceed 2. A trajectory reaching such
a checkpoint cannot previously have reached 1: unrestricted continuation
from 1 remains in `{1,2}`. The elementary verifier also checks that every
state before the common checkpoint is greater than 1. Thus none of the
mergers relies on continuing an already-stopped execution.

## 6. Search and verification scope

The final run uses:

- All eligible source words of length at most **22**.
- Actual negative-center forward prefixes of length at most **44**.
- At most **8** uncancelled inverse odd factors, giving an initial exponent
  modulus cap of `2*3^7 = 4374`.
- Strictly smaller asymptotic source coefficient, as expressed by `G>0`.

Leading even steps of a source word can be removed to obtain an even smaller
source. Since every selected forward prefix has multiplier at least one,
only expanding source words can satisfy the strict coefficient comparison.
Those reductions are used to enumerate the finite search efficiently.

A separate audit checked **596,282** equal-multiplier cases through source
depth 22. None gave a uniform smaller start. It is recorded separately;
this does not assert that arbitrary longer equal-multiplier constructions
are impossible.

The final normalized output has **70 stored symbolic clauses**. Some concern
even exponents already eliminated by the simpler initial filters. Their
union, together with those initial filters, reduces to the period-1458
classification above. Records for depths 14 and 18 are retained for comparison.

`verify_coalescence.py` independently reconstructs affine offsets using the
reverse-sum formula, checks the symbolic positive/smaller inequalities,
checks every modular condition, and performs **140 elementary positive
merger replays**. It also checks **138** even-exponent controls, reproduces
the complete surviving residue sets, and verifies that their minimum
period is 1458. It does not independently repeat the word enumeration.

Reproduction, from this directory:

```
python coalescence_filters.py
python audit_equal_multipliers.py
python verify_coalescence.py
```

The main script defaults to the final bounds above. All arithmetic uses
Python integers. These certificates have not been formalized in Lean.
