# Arithmetic descent certificates: executed results

Date: 6 December 2026. These results concern the shortcut map

\[
C(n)=\begin{cases}n/2&n\equiv0\pmod2,\\(3n+1)/2&n\equiv1\pmod2.\end{cases}
\]

The carrier is the positive integers. A descent certificate starts at an
integer at least two and proves that a finite iterate is strictly below its
original start. If an execution reaches 1 earlier, its termination obligation
is already discharged. Algebraic identities use the unrestricted map.

## What has been completed

1. An exact integer checker recomputes the affine data, parity residue,
   least eligible representative, and strict endpoint inequality.
2. A proof of soundness and pointwise completeness is supplied below.
3. An independently bounded, infinite family of certificates handles
   arbitrarily long initial odd blocks. It extends the three baseline classes
   in the supplied plan. No novelty claim relative to the Collatz literature
   is made.
4. Eight regression tests pass. They include independent orbit calculations,
   exhaustive parity words through length 10, malformed certificates, the
   strict endpoint at 1, and the all-odd obstruction through length 256.
5. Every start from 2 through 100,000 produced a checked first-descent
   certificate. A prefix-cover experiment through depth 20 left its uncovered
   cylinders explicit.

These are executable checks and mathematical proofs on ordinary integers.
They are not Lean-kernel proofs about the Jech project's internal omega.
Universal coverage of positive integers remains open.

## 1. Certificate format and checker

The fields are:

| Field | Meaning |
|---|---|
| `depth` | The dyadic modulus exponent ell |
| `residue` | The normalized residue r, with 0 <= r < 2^ell |
| `word` | Chronological parities, `0` even and `1` odd |
| `steps` | The word length k, with 1 <= k <= ell |
| `odd_steps` | The claimed number s of odd steps |
| `offset` | The claimed affine constant b |
| `least` | The claimed least eligible class representative m |
| `lower_bound` | The domain lower bound; production certificates use 2 |

For a certificate with lower bound L, the claim concerns exactly the integers
`n >= L` and `n % 2**ell == r`. The checker verifies that m is the least such
integer. A supplied larger m cannot silently discard a failing endpoint.
Supporting L=1 allows the required negative endpoint test; it does not change
the production positive carrier or stopping convention.

Starting with k=s=b=0, recomputation uses

\[
(k,s,b)\mapsto(k+1,s,b)\quad\text{for 0},
\]

\[
(k,s,b)\mapsto(k+1,s+1,3b+2^k)\quad\text{for 1}.
\]

It accepts only when the claimed fields agree, the word is compatible with
the residue, and

\[
2^k>3^s,\qquad (2^k-3^s)m>b.
\]

The parser rejects Boolean values used as integers, malformed words, missing
or unknown fields, inconsistent step counts, incorrect affine constants,
non-normalized residues, and incorrect least representatives.

### Parity-residue lemma

For every binary word p of length k there is exactly one residue r modulo
2^k whose first k orbit parities are p. On that residue,

\[
C^k(n)=\frac{3^s n+b}{2^k}.
\]

**Proof.** The empty word has the unique residue modulo 1 and affine map n.
Assume the claim at length k. The two lifts of r modulo 2^(k+1) are r and
r+2^k. Their k-th affine values differ by 3^s, which is odd. Exactly one lift
therefore has the requested next parity. Applying the relevant even or odd
branch gives the displayed recurrences and the length-(k+1) identity.
This simultaneously proves existence, uniqueness, and the affine formula.

This computation permits the representative r=0 internally; its affine
value is used only to decide residue parities. User-facing orbit operations
have positive inputs. The identical parity argument can alternatively be
carried out using the positive lifts r+2^k and r+2^(k+1).

### Soundness theorem

Every accepted certificate proves `C^k(n) < n` for every eligible n in its
class.

**Proof.** Compatibility gives the affine identity. Write
delta=2^k-3^s. Since delta>0 and n>=m,

\[
\delta n\ge\delta m>b.
\]

Rearranging gives `3^s n+b < 2^k n`, and division by positive 2^k gives the
conclusion. No orbit termination assumption appears.

### Pointwise completeness theorem

For a fixed n>1, an accepted production certificate containing n exists if
and only if n has a finite first descent.

**Proof.** Soundness is one direction. Conversely, suppose `C^k(n)<n` for
some k>=1. Take its parity word and computed nonnegative b. The affine
identity implies

\[
(2^k-3^s)n>b\ge0,
\]

so the slope contracts. Choose ell>=k with 2^ell>n. The residue r=n modulo
2^ell then has n itself as its least eligible representative above 1. Both
checker inequalities hold. This is a finite construction from a supplied
descent witness; it is not a proof that a witness can be found for every n.

The implementation `certify_input` performs a bounded search and returns
`None` when the bound is exhausted. It does not label exhaustion a proof of
nontermination.

### First descent and termination

If every n>1 has a first descent, strong induction proves that every positive
integer reaches 1: follow the finite witness from n to m<n, then use the
induction hypothesis at m. Conversely, reaching 1 gives a descent witness
for n>1. Thus the missing universal certificate coverage statement is
precisely the first-descent formulation of Collatz.

## 2. A uniform infinite family with arbitrarily long odd blocks

For every integer h>=2, define

\[
q_h=\min\{q\ge1:2^q(2^h-1)>3^h-1\}.
\]

Let r_h be the unique inverse of 3^h modulo 2^q_h, chosen in
`1 <= r_h < 2^q_h`, and put

\[
N_h=2^h r_h-1,\qquad D_h=2^{h+q_h}.
\]

**Theorem.** Every positive integer

\[
n\equiv N_h\pmod{D_h}
\]

has h consecutive odd shortcut steps, followed by at least q_h consecutive
even shortcut steps, and

\[
C^{h+q_h}(n)
=\frac{3^h n+(3^h-2^h)}{2^{h+q_h}}<n.
\]

The defining computations are total independently of Collatz, and
`1 <= q_h <= h`. Consequently this is a finite algorithm producing a
symbolic certificate for every h>=2, with unbounded block lengths.

**Proof of totality.** For h>=2,

\[
4^h-3^h
=\sum_{j=0}^{h-1}4^{h-1-j}3^j
\ge4^{h-1}\ge2^h>2^h-1.
\]

Rearranging gives `2^h(2^h-1)>3^h-1`. Thus q=h is always admissible, and the
minimum can be found in at most h trials. Since 3^h is odd, its inverse
modulo 2^q exists and is odd. The extended Euclidean algorithm obtains it
without evaluating a Collatz orbit.

**Proof of the trajectory.** Write `n=2^h a-1`, where
`a=r_h+2^q_h t` for some integer t>=0. In particular a is positive and odd.
For every `0 <= j <= h`, induction gives

\[
C^j(n)=3^j2^{h-j}a-1.
\]

For j<h these values are odd, and their next step is the odd branch.
At j=h the value is `3^h a-1`, divisible by 2^q_h by the choice of a.
The next q_h steps are therefore even. Their endpoint is

\[
\frac{3^h a-1}{2^{q_h}}.
\]

Let `delta=2^(h+q_h)-3^h`. The defining inequality for q_h is exactly

\[
\delta>2^{q_h}-1.
\]

Since a>=1, it follows that `delta*a>2^q_h-1`. This rearranges to

\[
\frac{3^h a-1}{2^{q_h}}<2^h a-1=n.
\]

Substituting `a=(n+1)/2^h` also gives the stated affine expression.

### Concrete new classes

| h | q_h | Class | Certified shortcut steps |
|---:|---:|---|---:|
| 2 | 2 | 3 mod 16 | 4 |
| 3 | 2 | 23 mod 32 | 5 |
| 4 | 3 | 15 mod 128 | 7 |
| 5 | 3 | 95 mod 256 | 8 |
| 6 | 4 | 575 mod 1024 | 10 |
| 7 | 5 | 383 mod 4096 | 12 |
| 8 | 5 | 255 mod 8192 | 13 |
| 9 | 6 | 5631 mod 32768 | 15 |
| 10 | 6 | 25599 mod 65536 | 16 |

For example, the h=3 row proves for every a>=0 that

\[
32a+23\longmapsto48a+35\longmapsto72a+53
\longmapsto108a+80\longmapsto54a+40
\longmapsto27a+20<32a+23.
\]

This is a family not covered by the baseline even, 1 mod 4, and 3 mod 16
classes. The same is true of every h>=3 row: every member has
`v_2(n+1)=h`, whereas the odd baseline classes have h=1 or h=2.

### Exact density of this explicit union

Different h classes are disjoint because their `v_2(n+1)` values differ.
They are also disjoint from the even class and the 1 mod 4 class. Hence the
natural density of the explicit union is

\[
\frac34+\sum_{h=2}^{\infty}2^{-(h+q_h)}.
\]

The density exists: all terms with h>H lie in the single cylinder
`n == -1 mod 2^(H+1)`, so the upper density of the omitted union is at most
2^(-H-1). The partial sum through h=64 equals

\[
\frac{4344810311510529406887311142253}
{5070602400912917605986812821504}
\approx0.8568627488379457,
\]

The error of this **exact rational partial sum** is at most `2^-65`; the
displayed decimal is rounded and is not asserted to have that error bound.
The three baseline classes have density
`13/16=0.8125`. This comparison concerns these explicit certificates only;
it is not a new record for known stopping-time density results.

### A total selector and its coverage gap

`select_known_certificate(n)` handles an even input immediately, handles
`n == 1 mod 4` above 1 with the two-step certificate, and otherwise computes
`h=v_2(n+1)` and checks the corresponding h-family residue. It performs no
Collatz search. It returns `None` for uncovered inputs such as 7 and 27;
1 is terminal and likewise needs no descent certificate.

Repeatedly applying this selector and its certified blocks terminates as a
partial simplifier: each successful block lowers its starting integer, and
the process stops at 1 or an uncovered input. It does not follow that an
uncovered input diverges or that repeated application always reaches 1.

## 3. Obstructions preserved as negative results

### Strictness cannot be replaced by slope contraction

The word `10` on 1 mod 4 has affine map `(3n+1)/4`. With lower bound 1,
the least representative is 1 and the endpoint equals the start. The checker
therefore rejects this certificate with exact strict-inequality margin zero.
With production lower bound 2, the least representative is 5 and it accepts.

### No bounded collection of block lengths can cover all inputs

For every h>=2 and `n=2^h-1`,

\[
C^j(n)=3^j2^{h-j}-1\qquad(0\le j\le h).
\]

Each of the first h steps is odd and strictly increases the current value.
Therefore no first descent occurs in those h steps. In particular, any
finite list of certificates has a largest block length K and fails to cover
`2^(K+1)-1`. Increasing the residue modulus without increasing the maximum
block length cannot fix this obstruction.

The new h-family permits unbounded block lengths, but does not establish
coverage of all these all-odd starts. Its additional divisibility condition
on a is essential. For example, 7 has h=3 and a=1, while the h=3 family
requires `a == 3 mod 4`.

### Minimal slope contraction is not the proved selection rule

The definition of q_h uses the full endpoint inequality for a=1, not merely
`2^(h+q)>3^h`. The latter can leave the least admissible a to check. We do not
silently infer the strict endpoint inequality from slope contraction, and
make no claim here that the two minimum-q rules coincide for every h.

There is nevertheless a useful exact boundary lemma. Suppose h,q>=1,
`delta=2^(h+q)-3^h>0`, a>=1, and `3^h*a == 1 mod 2^q`. Define

\[
E=\delta a-(2^q-1).
\]

Then E is divisible by 2^q and E>−2^q. Hence E>=0, so this congruence block
is always nonincreasing. It fails strict descent exactly when

\[
\delta a=2^q-1.
\]

The latter is an arithmetic cycle equation, not an inequality that can be
discarded. Write a=r+2^q*t with r the least positive inverse residue and
t>=0. Then `E(a)=E(r)+delta*2^q*t`, so every t>=1 strictly descends whether
or not the least representative does. This boundary lemma is an additional
proved refinement; the main implemented family deliberately uses the
stronger q_h condition to certify the entire class, including its least
representative, without a separate cycle-exclusion theorem.

## 4. Reproducible computation

Run from this directory with Python 3.10 or newer (the executed environment
used Python 3.12.16):

```bash
python -m unittest -v test_certificates.py
python run_experiments.py --limit 100000 --depth 20 --family-max-h 64 --step-limit 10000
```

The eight test groups all pass. They check 2,046 parity words of lengths
1 through 10 against four independently simulated positive lifts each;
test individual-input witness conversion for 2 through 5,000; test four
members of each h-family for 2<=h<=100; and test the all-odd algebra for
2<=h<=256. The prefix-cover count at depth 10 is also compared with direct
first-descent computation on every least representative modulo 1024.

The experiment records:

| Experiment | Exact result |
|---|---|
| Individual inputs | 99,999 certificates for every n from 2 through 100,000 |
| Per-input search limit | 10,000 shortcut steps |
| Unresolved tested inputs | 0 |
| Largest observed first-descent time | 135 shortcut steps |
| Input attaining that maximum in this range | 35,655 |
| Prefix cover depth | 20 |
| Unresolved depth-20 cylinders | 27,328 of 1,048,576 |
| Certified covered density | 1,021,248 / 1,048,576 = 15,957 / 16,384 |
| Certified covered density, decimal | 0.97393798828125 |
| All-odd depth-20 cylinder | Unresolved |

The prefix algorithm carries earlier contracting prefixes forward during
refinement, so a later cylinder may close with a shorter word. No such
carried-prefix closures occurred within the executed depth-20 run; retaining
the mechanism makes the intended refinement rule explicit.

`experiment_results.json` records all depth counts, the observed first-descent
histogram, exact density fractions, and h-family certificates through h=64.
`certificate_examples.json` records the positive controls, the expected
negative endpoint, and the first 100 accepted prefix certificates. The
generator recomputes and validates every proposed prefix certificate; it
does not equate a numerical trajectory sample with an entire residue-class
proof.

## 5. What this contributes to the ordinal program

These blocks supply explicit checkpoint transitions with natural-number
descent and independently bounded progress. A larger ordinal can combine
the checkpoint value, a finite step budget, and the termination measure for
administrative rewrites. It cannot supply the missing arithmetic coverage
by itself.

The universal obligation remains:

> For every n>1, produce a finite checked certificate containing n, or prove
> progress to a checkpoint whose independently defined well-founded measure
> decreases relative to the original obligation.

The total selector above is concrete and reviewable, and its uncovered inputs
are explicit. It is a suitable positive control for a later formalized
ordinal interpreter, while the all-odd family remains a negative control for
any proposed bounded-depth universal argument.
