# Cycle 2: transport certificates that retain the original descent target

Executed 6 December 2026. This module extends the first research cycle without
changing its files. All arithmetic uses the shortcut map C, on positive
integers, with 1 terminal. Affine identities use unrestricted iteration;
reaching 1 earlier already settles the stopping obligation.

The results below are mathematical proofs with exact executable checks.
They are not claimed to be new literature, and are not yet kernel-checked
theorems in the Jech project's internal set universe.

## Main outcomes

1. A compositional checker validates a list of affine parity blocks and tests
   their combined endpoint against the **original** starting integer.
2. A proved, independently bounded family of words `1^h 01 0^q` handles
   arbitrary h>=2. Its classes are disjoint from the first-cycle structural
   selector. It includes 11 mod 32, 7 mod 128, and 175 mod 256.
3. Any finite parity prefix has a certified descent extension obtained by
   appending at most its length plus one even steps. This proves abundant
   possible extensions, not coverage of a prescribed input.
4. A prefix-free family of pumped words `(110)^t V 0^q_t` has a total
   constructor. Its first instance certifies 27 mod 2^59, including 27.
5. The total selector returns `certified`, `terminal`, or `coverage_gap`.
   Optional finite fallback search retains its explicit budget and reports
   `coverage_gap` upon exhaustion.

The extended compact structural selector has natural density approximately
0.90122549767589126, compared with approximately 0.85686274883794563 before.
This is an extension of that specific uniform selector. The first cycle's
finite depth-20 sieve already certified density 15957/16384, approximately
0.97394. The new number is therefore **not** an improved best finite-sieve
density bound or a numerical verification record. The mathematical additions
are compositional target control and independently total families with
unbounded block lengths.

## 1. Composition with a fixed original target

Suppose a valid parity block p of length k has affine data

\[
F(n)=\frac{A n+b}{2^k},\qquad A=3^s,
\]

and a subsequent valid block q of length j has

\[
G(y)=\frac{M y+c}{2^j},\qquad M=3^u.
\]

Then

\[
G(F(n))=\frac{MA n+Mb+2^k c}{2^{k+j}}.
\]

This is an identity obtained by substitution. Iterating it gives, for blocks
indexed from 1 through r,

\[
K=\sum_j k_j,\qquad S=\sum_j s_j,
\]

\[
B=\sum_{j=1}^r b_j\,
2^{\sum_{i<j}k_i}\,
3^{\sum_{i>j}s_i}.
\]

The combined affine expression is `(3^S n+B)/2^K`.

**Transport soundness theorem.** Let a starting cylinder have modulus
2^ell, residue r, lower bound L, and least eligible representative m. Assume
the concatenated parity word has length K<=ell and is compatible with that
cylinder. If

\[
2^K>3^S,\qquad (2^K-3^S)m>B,
\]

then the concatenated blocks descend below the original n for every eligible
member of the cylinder.

**Proof.** Compatibility supplies the combined affine identity. Every
eligible n satisfies n>=m, and the positive coefficient `2^K-3^S` gives

\[
(2^K-3^S)n\ge(2^K-3^S)m>B.
\]

Rearrange and divide by 2^K. The individual blocks need not contract; their
intermediate endpoints may exceed n. The target used in the final inequality
remains n throughout. QED.

The checker recomputes each block from its word, composes the constants, and
checks their equality with the full certificate. It then invokes the original
residue, least-representative, and strict-endpoint checker. Its certificate
format explicitly records `target="original_start"` and rejects a different
target. Concatenated-word compatibility checks all intermediate parity
requirements; local block conditions are not simply assumed.

### Negative control: downstream descent is insufficient

The four-step prefix from 7 gives

\[
7\to11\to17\to26\to13.
\]

The known `10` certificate at 13 gives `13 -> 20 -> 10`. This is a valid
descent below 13, but 10 is still above the original 7. The composite word
`111010` has affine map `(81n+73)/64`, and the transport checker rejects it.
Adding one even step gives `1110100`, with affine map `(81n+73)/128`, which
does strictly descend on the class 7 mod 128.

### Negative control: contraction alone is insufficient

The eight-step path

\[
7\to11\to17\to26\to13\to20\to10\to5\to8
\]

has word `11101001` and affine map

\[
\frac{243n+347}{256}.
\]

Its slope is less than one, but its endpoint at 7 is 8. The exact strict
inequality margin at the least representative is

\[
(256-243)\cdot7-347=-256.
\]

The checker rejects this certificate. This is a positive-input endpoint
failure, in addition to the earlier equality-at-1 regression test. It also
shows why adding a block after a successful descent does not automatically
preserve descent below the original start.

## 2. A disjoint family with an interrupted odd run

Fix h>=2. For each trial q in the finite range `1 <= q <= h`, set

\[
r_{h,q}=(3^{h+1})^{-1}\pmod{2^{q+2}},
\qquad 1\le r_{h,q}<2^{q+2},
\]

\[
\Delta_{h,q}=2^{h+q+2}-3^{h+1}.
\]

Choose the least q in that range such that

\[
\Delta_{h,q}>0,\qquad
\Delta_{h,q}r_{h,q}>2^{q+2}-1.
\]

Call this q(h), and abbreviate r=r_(h,q(h)).

**Theorem.** The choice exists independently of Collatz. Every integer in

\[
n\equiv2^h r-1\pmod{2^{h+q(h)+2}}
\]

has the parity block `1^h 01 0^q(h)` and satisfies

\[
C^{h+q(h)+2}(n)
=\frac{3^{h+1}n+(3^{h+1}-2^h)}{2^{h+q(h)+2}}<n.
\]

**Proof of the parity block.** Write `n=2^h a-1`, where
`a=r+2^(q+2)t`, t>=0. The inverse residue is odd. The first h values follow
the identity

\[
C^j(n)=3^j2^{h-j}a-1\quad(0\le j\le h).
\]

The first h steps are odd. Since `3^(h+1)a == 1 mod 4`, we have
`3^h a == 3 mod 4`. Thus `3^h a-1` has **exactly one** factor of 2. The next
step is even and the following step is odd. After those two steps the value
is `(3^(h+1)a-1)/4`. The inverse congruence makes its numerator divisible by
2^(q+2), so q further even steps are valid. The endpoint is

\[
\frac{3^{h+1}a-1}{2^{q+2}}.
\]

The selected inequality `Delta*r>2^(q+2)-1` remains true with a>=r in place
of r, and rearranges to endpoint `< 2^h a-1=n`.

**Proof of independent totality.** At q=h,

\[
\Delta=4^{h+1}-3^{h+1}
=\sum_{j=0}^{h}4^{h-j}3^j
\ge4^h\ge2^{h+2}>2^{h+2}-1.
\]

The middle inequality holds for h>=2. Since r>=1, the test succeeds at this
trial. Hence the constructor uses at most h finite arithmetic trials and
does not search an orbit. QED.

### First instances

| h | q(h) | Certified class | Block length |
|---:|---:|---|---:|
| 2 | 1 | 11 mod 32 | 5 |
| 3 | 2 | 7 mod 128 | 7 |
| 4 | 2 | 175 mod 256 | 8 |
| 5 | 3 | 287 mod 1024 | 10 |
| 6 | 4 | 2239 mod 4096 | 12 |
| 7 | 4 | 4223 mod 8192 | 13 |
| 8 | 5 | 19199 mod 32768 | 15 |
| 9 | 5 | 12799 mod 65536 | 16 |

For h=3, writing `n=128a+7`, a>=0, the final value is `81a+5`, which is
strictly smaller for every a. This is a symbolic family, not just the
observed trajectory of 7.

### Disjointness from the previous families

Every member has `v2(n+1)=h`, so different h are disjoint and no member is
even or 1 mod 4. After its first h odd steps, the new family has exactly one
even step before the next odd step. The first-cycle h-family requires at
least two consecutive even steps there: its q_h>=2 for every h>=2, since
`2(2^h-1)<=3^h-1`. Thus the new family is disjoint from all old structural
classes, not just from the old family with the same least representative.

Its density contribution is exactly

\[
\sum_{h=2}^{\infty}2^{-(h+q(h)+2)}.
\]

## 3. A universally available finite extension of any prefix

**Even-extension theorem.** Let p be any nonempty parity word of length K.
There exists an integer `0 <= q <= K+1` such that the word `p0^q`, on its
unique dyadic cylinder, is an accepted production descent certificate.
The least such q can be found by a bounded arithmetic calculation.

**Proof.** Write the affine constants of p as A=3^s and b. The recurrences
imply

\[
A\le3^K,\qquad 0\le b\le3^K-2^K.
\]

For the upper bound on b, an odd extension takes the previous upper bound to
`3(3^k-2^k)+2^k=3^(k+1)-2^(k+1)`, and an even extension leaves b unchanged,
below the next upper bound. Appending q zeroes leaves A and b unchanged and
changes the denominator to 2^(K+q). At q=K+1,

\[
2^{K+q}=2\cdot4^K>2\cdot3^K,
\]

so `2^(K+q)-A>3^K>b`. In particular, the strict endpoint test succeeds for
every least eligible representative m>=2. Compatibility supplies the unique
finer cylinder, contained in the original cylinder of p. QED.

### What the theorem does not establish

Every parity cylinder, equivalently every dyadic starting-input cylinder,
therefore contains a certified subcylinder. The union of certificate
cylinders is open and dense in the 2-adic topology. This is not a coverage
theorem for a given positive input. Its later parity bits are fixed by its
arithmetic trajectory; one cannot choose the appended zeroes for that input.

The all-odd branch gives an explicit obstruction to the inference from dense
available extensions to well-foundedness of the whole refinement tree.
Each all-odd prefix has a certified extension by this theorem, yet the
infinite all-odd branch itself has none: every initial all-odd block has
multiplier 3^K greater than denominator 2^K. It represents the 2-adic fixed
point -1. The theorem does not exclude other unresolved branches that could
correspond to positive inputs.

## 4. A prefix-free pumped family including 27

Let U=`110`, and let V be the fixed 56-symbol word

```text
11111010110111011110100111011011111100111100010101000100
```

For every t>=1, apply the even-extension constructor to `U^t V`. Let q_t be
the first accepted extension length and c_t its certificate. This gives

\[
0\le q_t\le3t+57,
\qquad
\operatorname{word}(c_t)=U^tV0^{q_t}.
\]

This constructor is total by the preceding theorem and performs no orbit
search. Every resulting class descends below its own original start by the
composition checker. The fixed V was extracted from a finite trace; its
subsequent use and every pumped extension are checked symbolically.

At t=1, q_1=0, and the certificate has

\[
k=59,\quad s=37,\quad
b=1100931843921811423,\quad r=27\pmod{2^{59}}.
\]

Thus

\[
C^{59}(n)=\frac{3^{37}n+1100931843921811423}{2^{59}}<n
\quad\text{for }n\equiv27\pmod{2^{59}}.
\]

Its endpoint at 27 is 23. Later t give distinct symbolic cylinders; for
example t=2 has q_2=0 and residue 4099276460824344827 modulo 2^62.

### Finite identification of the pump parameter

The affine map of U is

\[
F(n)=\frac{9n+5}{8},\qquad F(n)+5=\frac98(n+5).
\]

After t copies, if the next word begins V, its first three parities are 111.
The intermediate value x therefore satisfies `x == 7 mod 8`, so
`v2(x+5)=2`. The affine identity implies

\[
v_2(n+5)=3t+2.
\]

Consequently a starting n can match at most one pump parameter, recovered
directly as `t=(v2(n+5)-2)/3` when the numerator is a positive multiple of 3.
This proves the cylinders pairwise disjoint and makes selection independently
total. The selector does not try infinitely many t.

The companion `../obligations/RESULTS.md` proves the general local-progress
version: for any expanding parity block `(An+b)/d`, the positive defect
`(A-d)n+b` loses exactly `log2(d)` factors of 2 on each complete repetition.
Its finite valuation ranks a run of that fixed block. The result above is
the `110` instance, with defect n+5. The separate obligation at changes of
block remains necessary.

The same disjointness is visible syntactically: U starts `110` whereas V
starts `111`. For two different t, the first position at which one word
enters V and the other continues U separates their cylinders.

All pumped words start `11011`, so they are also disjoint from the old h=2
family, which starts `1100`, and the new h=2 family, which starts `11010`.
Their starting inputs have `v2(n+1)=2`, so they cannot overlap either family
at another h. They are odd and not 1 mod 4.

The exact density contribution is

\[
\sum_{t=1}^{\infty}2^{-(3t+56+q_t)}.
\]

This contribution is about `1.98e-18`. Its purpose is to exercise a total
composition family that includes the previously uncovered 27, rather than
to drive the reported density percentage. No finite database extension is
being treated as a global coverage argument.

## 5. Exact density accounting and remaining gaps

Let q_h^(A) denote the first-cycle safe odd-run parameter. Pairwise
disjointness proves that the extended structural selector's natural density
is exactly

\[
\frac34
+\sum_{h=2}^{\infty}2^{-(h+q_h^{(A)})}
+\sum_{h=2}^{\infty}2^{-(h+q(h)+2)}
+\sum_{t=1}^{\infty}2^{-(3t+56+q_t)}.
\]

This density exists. Both h-family tails with h>H lie in the same cylinder
`n == -1 mod 2^(H+1)`, whose density is 2^(-H-1). The pump tail with t>T lies
in `n == -5 mod 2^(3T+5)`, so its upper density tends to zero. Once existence
is established, its series tail also has the sharper bound

\[
\sum_{t>T}2^{-(3t+56+q_t)}
\le\frac{1}{7\cdot2^{3T+56}}.
\]

The exact partial sums through H=T=64 give:

| Portion | Rounded decimal of the exact partial sum |
|---|---:|
| First-cycle selector | 0.8568627488379456290161686 |
| New interrupted-odd-run family | 0.0443627488379456290161686 |
| Pumped family | 0.00000000000000000198060501055183434 |
| Extended selector | 0.9012254976758912600129422 |

The error bound for the **exact rational combined partial sum** is

\[
2^{-65}+\frac{1}{7\cdot2^{248}}.
\]

The displayed decimals are rounded; their own rounding errors must be added
if they are used as numerical endpoints. Exact fractions, including an exact
upper bound, are preserved in `results.json`.

An independent finite residue-overlap check confirms that all 192 stored
cylinders are disjoint. The general disjointness proofs above, not this
finite check, justify the infinite series.

The selector still reports a gap for 31. Its first uncovered inputs are
31, 39, 47, 59, 63, 71, 79, and 91. Nothing here implies they diverge; they
simply lie outside the currently proved structural families.

## 6. API and reproducibility

Run from the research bundle root:

```bash
python -m unittest collatz_ordinal.transport.test_transport -v
python -m collatz_ordinal.transport.experiments
```

Seven test groups pass. They check composition against direct arithmetic,
both negative transport controls, malformed/tampered certificates, every
parity prefix of length 1 through 8, four members of each new h-family through
h=100, two members of each pumped family through t=20, and selector results
through 10,000. These are tests of the implementation; the all-parameter
proofs are given above.

The finite selector audit from 2 through 100,000, with fallback disabled,
records:

| Source | Inputs selected |
|---|---:|
| Previous structural families | 85,689 |
| New interrupted-odd-run family | 4,437 |
| Pumped family | 1 |
| Explicit coverage gaps | 9,872 |

The finite counts are not used to infer the density formula or global
termination. The selector constructs certificates for 7 and 27 without
performing trajectory search. Optional fallback with budget 1 leaves 31 a
gap; budget 100 supplies a checked certificate and labels it
`bounded_fallback`.

The primary API is

```python
selection = select_certificate(n, fallback_steps=0)
selection.status       # certified, terminal, or coverage_gap
selection.source       # the family, or the explicit failure category
selection.certificate  # original Certificate, or None
selection.transport    # block composition certificate, or None
```

`check_transport` accepts the dataclass or its JSON mapping and returns an
exact check result. `contains(certificate,n)` checks both the lower bound and
residue membership. A caller consuming a supplied certificate must perform
that membership check as well as validating the certificate itself.

The next missing theorem is still coverage or a separate well-founded
progress argument for gaps such as 31. Unbounded *possible* certificate
extensions, exact handling of a repeated local pattern, and the finite
existence of a block constructor do not by themselves rule out an infinite
execution that keeps switching among unresolved patterns.
