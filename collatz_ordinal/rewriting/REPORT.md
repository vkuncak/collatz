# Mixed-base rewriting: checked certificates and exact finite ranks

Research execution, 6 December 2026. The arithmetic map is the shortcut
`C(n)=n/2` for even `n`, and `C(n)=(3n+1)/2` for odd `n`. Computations stop at
1. These results do **not** establish Collatz. They complete the proposed
rewrite-subsystem experiment and give stronger, finite-valued certificates
than the baseline ordinal certificate.

## 1. Deliverables and verification status

- `rules.py` implements the eleven stated rules, exact decoding, binary
  encoding, single-step rewriting, and bounded administrative normalization.
- `certificate.py` checks symbolic affine identities for arbitrary contexts.
  Its checks quantify over context counts through exact coefficient
  inequalities; they are not bounded samples masquerading as universal proofs.
- `test_rewriting.py` contains seven groups of regression tests, including
  malformed inputs, all rule semantics, symbolic formula cross-checks,
  independent schedules, count collisions, disjoint redexes, and long carries.
- `experiments.py` regenerates `results.json` without third-party dependencies.
- The proofs below are mathematical proofs, supported by executable checking.
  They have **not** been checked by a proof-assistant kernel.

Run from the enclosing workspace directory:

```sh
python3 -m unittest collatz_ordinal.rewriting.test_rewriting -v
python3 -m collatz_ordinal.rewriting.experiments
```

All seven test groups passed. The experiments checked 3,906 canonical words
with at most five interior digits and 7,421 applicable rewrites. Separate full
runs from 1 through 200 agreed under leftmost and rightmost schedules; 27 took
367 rewrites and 70 shortcut steps. The largest rewrite count in that finite
range was 407, at 171. These are reproducibility checks, not improved numerical
verification bounds for Collatz.

## 2. Formal vocabulary and semantic identities

A canonical word is `LwR`, with `w` a word over `f,t,0,1,2`. The decoded value
starts at 1. The digit functions are `f(x)=2x`, `t(x)=2x+1`, and
`j(x)=3x+j` for `j=0,1,2`. Every canonical word denotes a positive integer;
the only word denoting 1 is `LR`, because each digit at least doubles its
positive input. Every rule preserves canonical form when applied to a
canonical word.

The nine administrative rules preserve decoded value. For the adjacent
rules this follows from the following affine identities, valid for every
prefix value `x`:

| Rule | Value on each side |
|---|---:|
| `f0 -> 0f` | `6x` |
| `f1 -> 0t` | `6x+1` |
| `f2 -> 1f` | `6x+2` |
| `t0 -> 1t` | `6x+3` |
| `t1 -> 2f` | `6x+4` |
| `t2 -> 2t` | `6x+5` |

The leading conversions `L0 -> Lt`, `L1 -> Lff`, and `L2 -> Lft` preserve
3, 4, and 5 respectively. Equality is preserved after composing any suffix
of digit functions. A trailing `fR -> R` sends `2x` to `x`. A trailing
`tR -> 2R` sends `2x+1` to `3x+2`. These are precisely the two cases of `C`.
A dynamic rule never fires at decoded value 1.

## 3. All-context ordinal certificate and a stronger natural certificate

For arbitrary strings over all seven symbols, write `d` for the ternary
count, `b` for the binary count, and `i` for the number of binary-before-ternary
pairs. Markers `L,R` do not contribute. For a rewrite in context `p _ s`, put
`Dp=d(p)`, `Ds=d(s)`, and `Bp=b(p)`.

The concatenation identity

`i(uv)=i(u)+i(v)+b(u)d(v)`

implies the following exact changes:

| Rule type | Delta d | Delta i | Delta b |
|---|---:|---:|---:|
| Adjacent binary/ternary swap | 0 | -1 | 0 |
| Leading conversion to r binary digits, r=1 or 2 | -1 | -Bp+r Ds | r |
| `fR -> R` | 0 | -Ds | -1 |
| `tR -> 2R` | 1 | Bp-Ds | -1 |

Consequently `omega^2*d+omega*i+b` strictly decreases for the ten rules
excluding `tR -> 2R`, in **every** left and right context. This reproduces
the positive control from the plan.

There is a stronger certificate using only natural numbers:

**Theorem 1.** The total function

`R(w)=d(w)^2+2d(w)+i(w)+b(w)`

strictly decreases, by at least one, on every step of the same ten-rule
system, on arbitrary strings.

**Proof.** Substitute `d=Dp+d(lhs)+Ds` into the polynomial difference. The
exact formulas are:

| Rule type | R(after)-R(before) |
|---|---:|
| Adjacent swap | -1 |
| `L0 -> Lt` | -2Dp-Ds-Bp-2 |
| `L1 -> Lff` or `L2 -> Lft` | -2Dp-Bp-1 |
| `fR -> R` | -Ds-1 |
| Excluded `tR -> 2R` | 2Dp+Ds+Bp+2 |

All context variables are nonnegative. The first four differences are
strictly negative. As `R` is a nonnegative integer, every ten-rule derivation
from `w` has length at most `R(w)`. This proves termination without any
hypothesis about Collatz. QED.

The executable checker derives these formulas from rule strings. More
generally, it checks `a*d^2+c*d+i+b` for nonnegative integer `a,c`. Since the
difference is affine in the independent nonnegative context counts, a
negative constant and nonpositive variable coefficients prove universal
strict decrease. They are also necessary for universal strict negativity
of that affine expression. For `a=1`, the smallest acceptable nonnegative
integer `c` is 2. No member of the linear subfamily `c*d+i+b` works: the
`L1`/`L2` difference contains the unbounded positive term `2Ds`.

This is a quantitative improvement to the planned certificate, not a
claim that the underlying ten-rule termination result is new literature.

## 4. An exact, representation-sensitive natural rank

For a canonical word, consider the decoded prefix value immediately
**before** each ternary digit. Define

`A(LwR) = sum over ternary positions j of bit_length(prefix_j)`.

Here `bit_length(x)=floor(log2(x))+1` for positive `x`. This definition is a
single finite scan of the input word. It contains no Collatz trajectory
search and has an independent totality proof.

**Theorem 2.** Every administrative rewrite decreases `A` by exactly one.
A trailing even rewrite leaves `A` unchanged.

**Proof.** In an adjacent binary/ternary swap, let the value before the
binary digit be `x>=1`, and write that digit as `e in {0,1}`. The ternary
digit's contribution before the rewrite is `bit_length(2x+e)`, and afterward
it is `bit_length(x)`. Their difference is exactly one: appending a binary
digit increases bit length by one. Contributions before the redex do not
change. The affine identity at the redex shows that every later prefix
value, and hence every later contribution, is unchanged. A leading
conversion removes a ternary digit whose prefix is 1 and whose contribution
is therefore one; all later prefix values are again preserved. Finally,
`fR -> R` removes the last binary digit, with no later ternary contribution
to affect. QED.

Let `v2(n)` denote the exponent of 2 in a positive integer. Define

`D(LwR)=A(LwR)+v2(decode(LwR))`.

**Theorem 3.** `D` is the exact derivation rank of a canonical word for the
ten-rule subsystem. Every step decreases it by exactly one, and every
maximal derivation has exactly `D` steps.

**Proof.** Administrative steps preserve the integer and reduce `A` by one.
The even rule halves an even integer, reduces `v2` by one, and leaves `A`
unchanged. Thus every allowed step reduces `D` by one. A canonical word
without an administrative redex contains no ternary digit: its leftmost
ternary digit would either follow `L`, or have a binary digit immediately
to its left. It is therefore binary. Such a word has no even redex exactly
when it is empty or ends in `t`, equivalently when its decoded value is odd.
These are exactly the words with `D=0`. Hence no path can end earlier and no
path can run longer. QED.

In particular `A` is the exact administrative normalization cost. Every
administrative normal form is the unique ordinary binary representation
of the same integer. No strategy choice or confluence assumption is hidden
in this statement.

There is also an elementary quadratic bound. Starting with counts `d,i,b`,
exactly `d` leading conversions occur. A conversion producing `r in {1,2}`
binary digits increases `i` by `r(d_current-1)` on a canonical word. Each
swap reduces `i` by one, and the final inversion count is zero. Summing gives

`i+d(d+1)/2 <= A(LwR) <= i+d^2 <= d(b+d) <= (b+d)^2`.

Thus administrative normalization is total with an explicit quadratic
step bound in the original word length. The quadratic order of growth
cannot in general be improved to linear: words with many ternary digits
already satisfy the quadratic lower bound.

## 5. What the odd rule does, and an exact cost identity

Whenever the odd rule fires, the input ends in `tR` and represents an odd
integer `n>1`; the preceding prefix has value `x=(n-1)/2`. The rule introduces a trailing
ternary digit whose contribution to `A` is `bit_length(x)`. Since
`bit_length(x)=bit_length(n)-1` and `v2(n)=0`, the exact change is

`D(after)-D(before) = g(n)`

where

`g(n)=bit_length(n)-1+v2(C(n)) >= 1`.

The failure is therefore explicit and independent of which representation
of `n` appears before the trailing `t`. It isolates the unproved part of any
attempt to use `D` for the full system: odd arithmetic steps replenish this
finite budget.

Conditionally on a terminating shortcut trajectory from `n`, every maximal
full-system rewrite derivation from a canonical word representing `n` has exactly

`D(initial_word) + sum_{odd n_j>1 on the trajectory} (g(n_j)+1)`

steps. Each non-odd rule consumes one unit of `D`, and each odd rule adds
`g(n_j)` units while itself counting as one step. The final word `LR` has
`D=0`. This formula is a useful audit identity; its trajectory sum must not
be used as a purported independently total measure for arbitrary Collatz
inputs.

## 6. The count-only obstruction and the ordinal lesson

The legal sequence

`L0R -> LtR -> L2R`

has decoded values 3, 3, 5 and feature triples `(1,0,0)`, `(0,0,1)`,
`(1,0,0)`. Any function of `(d,i,b)` alone would have the same value at the
two endpoints. It cannot strictly decrease at both steps into any strict
well-order, no matter how large that order is. The finite budget `D`
escapes this information collision because it uses the actual prefix values,
but it still increases on every odd step as quantified above.

A stronger information obstruction survives distinguishing all digit values
while retaining the inversion count. The valid four-step path

`LttfR -> LttR -> Lt2R -> L2tR -> LfttR`

has decoded values 14, 7, 11, 11, 11. Both endpoint words contain one `L`,
one `R`, one `f`, two `t`, no ternary digits, and zero inversions. Hence no
function of **all seven individual symbol frequencies together with `i`**
can strictly orient the full system. This is a stronger restriction than
the `(d,i,b)` collision because it still fails after distinguishing `f`
from `t` and `0` from `1` from `2`. Pure frequency-only measures already
fail on the single swap `f0 -> 0f`; the extra inversion count is why the
four-step witness matters.

Also, the full finite-rule string relation is finitely branching. If it
terminates from a given word, its derivation tree has finite height by
König's lemma. Its exact rank there is a natural number. Under global
termination, the height of all states is precisely `omega`: it is at most
`omega`, and the words `Lf^kR` have paths of arbitrarily large finite length.
A transfinite certificate may still be easier to define or prove correct.
Its ordinal range would be a proof device, not an intrinsic lower bound on
the ranks of individual finite rewrite states. The infinitely branching
copy construction in the plan is different and can have larger exact ranks.

## 7. Schedule independence and transfer to all strings

All eleven left sides have length two. Their first symbols belong to
`{L,f,t}` and their last symbols belong to `{0,1,2,R}`; these sets are disjoint.
No two distinct redexes overlap. Each left side has only one right side.
Rewriting disjoint redexes commutes: applying both in either order gives
the same result. Therefore the full one-step relation has the diamond
property.

For completeness, diamond implies random descent here. Induct on the length
`k` of a known path to a normal form. If `k=0`, there is no next step. For
`k>0`, compare any next step to the first step of the known path. If the
successors differ, the diamond joins them after one further step. By the
induction hypothesis on the known successor, this join has normal-form
distance `k-2`, so the alternative successor has distance `k-1`. If the
successors coincide the same statement is immediate. For `k=1`, distinct
successors would force a further step out of the known normal form, which
is impossible. This proves that every maximal reduction path terminates in exactly
`k` steps whenever one normalizing path exists.

The full-system equivalence can also be proved directly without this lemma.
Administrative steps preserve the decoded integer; dynamic steps perform
`C`. Every administrative-only segment is finite. Thus an infinite canonical
rewrite sequence yields an infinite stopped shortcut orbit. Conversely,
normalize administratively to binary and then perform the trailing dynamic
rule. This is a total next-step schedule for every nonterminal input, so an
infinite stopped shortcut orbit gives an infinite canonical derivation.

To transfer from canonical words to arbitrary strings, retain the ordered
skeleton of `L,R` markers and split the intervening digits into blocks. Every
rule affects exactly one block; neither marker count nor marker order changes.
An infinite whole-string derivation must contain an infinite derivation of
one of its finitely many blocks. Blocks not followed by `R` have only
administrative moves and therefore terminate by Theorem 1. A block followed
by `R` embeds in a canonical word by placing an `L` before it. Its existing
moves remain valid; the embedding may offer extra moves, which do not
invalidate the embedded infinite sequence. Therefore global canonical
termination implies termination on all strings. The reverse direction is
immediate.

This reproduces the known equivalence with all quantifiers and simulation
directions visible. The published block-decomposition argument already
appears in Yolcu, Aaronson, and Heule, *An Automated Approach to the Collatz
Conjecture*, CADE 2021, Section 3.2, Theorem 3:
https://link.springer.com/chapter/10.1007/978-3-030-79876-5_27 .
The expanded journal paper is *Journal of Automated Reasoning* 67, article
15 (2023), DOI https://doi.org/10.1007/s10817-022-09658-8 ; author-hosted text:
https://emreyolcu.com/research/rewriting-collatz.pdf . These primary sources
were consulted for attribution; the ASCII-rule calculations and stronger
finite-potential derivations above are presented explicitly for checking.

## 8. The remaining obligation

The subsystem and normalization problems are settled by independently total
natural-valued measures. No larger ordinal is required for them. A possible
next construction may combine an arithmetic certificate budget with one of
these finite administrative ranks in a lexicographic ordinal product. It
must still establish coverage of **every** original positive integer by
successful arithmetic certificates, or supply a separate well-founded
checkpoint argument. None of the identities, tests, or transfer results
above supplies that missing global theorem.
