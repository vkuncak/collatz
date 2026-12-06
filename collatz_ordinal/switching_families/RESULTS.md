# Cycle 3: uniform guarded transfers between actual Collatz phases

Executed 6 December 2026. The arithmetic map is the shortcut C. Inputs are
positive integers, 1 is terminal, and unrestricted affine identities are
used only with the convention that an earlier visit to 1 already finishes
the termination obligation.

The results are mathematical proofs with exact executable checking. They
are not claimed to be new literature or kernel-checked internal Jech
theorems. Earlier cycles remain unchanged.

## 1. What has advanced

This cycle supplies two uniform families that **switch into fixed, already
proved descent classes**. Their variable even run occurs before the fixed
tail. The constructor does not obtain its result by appending an arbitrary
number of final zeroes to a chosen prefix.

The two known tails are:

| Tail class | Word | Affine endpoint |
|---|---|---|
| 1 mod 4, above 1 | `10` | `(3y+1)/4` |
| 3 mod 16 | `1100` | `(9y+5)/16` |

For every h>=2, each new family has an independently bounded choice of
`1 <= e <= h`. Every admitted input has an actual maximal initial odd run
of length h, an actual maximal following even run of length e, and a landing
value in the specified tail class. The **whole** composite is proved to
descend below its original start.

There is also a generic symbolic suffix-transfer rule. Applied uniformly to
every expanding prefix of the existing class certificate containing 27, it
supplies entire guarded classes containing 31, 47, 71, and 91. The selector
can then transfer one actual maximal odd/even phase into these sources.

All eight requested examples are now supported without new unbounded or
individual-orbit searches:

| Start | Mechanism | Certified endpoint |
|---:|---|---:|
| 31 | Symbolic suffix transfer | 23 |
| 39 | Pullback to 3 mod 16 | 38 |
| 47 | Symbolic suffix transfer | 23 |
| 59 | Pullback to 3 mod 16 | 38 |
| 63 | Actual maximal phase to 91, then a suffix certificate | 23 |
| 71 | Symbolic suffix transfer | 23 |
| 79 | Pullback to 1 mod 4 | 76 |
| 91 | Symbolic suffix transfer | 23 |

These are certified endpoints, not claims of minimal first-descent times.
The extended selector still exposes a complement; its first remaining gap
is 159.

## 2. Exact actual-phase guards

For an odd input n>1, put

\[
h=v_2(n+1),\qquad a=(n+1)/2^h,
\]

\[
x=3^h a-1,\qquad e=v_2(x),\qquad y=x/2^e.
\]

The value a is positive and odd. The familiar identity

\[
C^j(n)=3^j2^{h-j}a-1\quad(0\le j\le h)
\]

shows that the initial odd run has exactly h steps and ends at the positive
even x. The following even run has exactly e steps and ends at the odd y.
Thus the actual phase word is `1^h 0^e`.

This phase is computed using finite arithmetic and valuations. It contains
no search for eventual descent. In particular y may exceed n. The original
target must remain visible when choosing what to do next.

### A general fixed-tail pullback identity

Suppose a known tail has word length k, odd residue R modulo 2^k, and affine
map

\[
H(y)=\frac{My+b}{2^k}.
\]

If

\[
3^h a\equiv R2^e+1\pmod{2^{e+k}},
\]

then the phase lands in `y == R mod 2^k`. Since R is odd, its even run really
has exactly e steps. Any additional lower-bound guard of the tail certificate
must also be checked; the residue condition alone does not imply it.
The composite endpoint is

\[
H(y)=\frac{M3^h a+b2^e-M}{2^{e+k}}.
\]

Let

\[
\Delta=2^{h+e+k}-M3^h.
\]

The exact original-target inequality is

\[
H(y)<2^h a-1
\quad\Longleftrightarrow\quad
\Delta a>(2^k+b)2^e-M.
\]

This derives the guard used below. The fact that H(y)<y is not substituted
for this required comparison with the original `2^h a-1`.

## 3. Uniform transfer into 1 mod 4

For h>=2 and each trial `1 <= e <= h`, choose the normalized odd residue

\[
r=(2^e+1)(3^h)^{-1}\pmod{2^{e+2}},
\qquad 1\le r<2^{e+2},
\]

and put

\[
\Delta=2^{h+e+2}-3^{h+1}.
\]

Select the least e in this range satisfying

\[
\Delta>0,\qquad \Delta r>5\cdot2^e-3.
\]

**Theorem A.** Such an e always exists. Every positive integer

\[
n\equiv2^h r-1\pmod{2^{h+e+2}}
\]

has actual maximal phase `1^h 0^e`, lands in 1 mod 4 above 1, and then
follows the fixed tail `10`. Its full endpoint is strictly below n.

**Proof.** Write `n=2^h a-1`, where `a=r+2^(e+2)t`, t>=0. The residue is odd,
so h is the actual initial odd-run length. Its defining congruence gives

\[
3^h a-1\equiv2^e\pmod{2^{e+2}}.
\]

Thus the next even run has exactly e steps, and its endpoint y is 1 mod 4.
Because e<=h and h>=2,

\[
y\ge\frac{3^h-1}{2^h}>1,
\]

so the existing tail certificate is applicable; it is not being used at its
excluded endpoint 1. The full endpoint is

\[
\frac{3^{h+1}a+2^e-3}{2^{e+2}}.
\]

The chosen positive Delta and a>=r give
`Delta*a >= Delta*r > 5*2^e-3`, exactly the required original-target test.

For independent totality, use the trial e=h. Here

\[
\Delta=4^{h+1}-3^{h+1}
\ge4^h+3\cdot4^{h-1}
=7\cdot4^{h-1}
\ge7\cdot2^h>5\cdot2^h-3.
\]

The penultimate inequality holds for h>=2. Since r>=1, this trial succeeds.
There are therefore at most h finite arithmetic trials. QED.

First examples include:

| h | Selected e | Certified class |
|---:|---:|---|
| 2 | 1 | 11 mod 32 |
| 3 | 2 | 119 mod 128 |
| 4 | 2 | 79 mod 256 |
| 5 | 3 | 607 mod 1024 |
| 6 | 4 | 3647 mod 4096 |
| 7 | 4 | 2431 mod 8192 |

The h=4 example gives the uniform switch

\[
256t+79\xrightarrow{111100}324t+101
\xrightarrow{10}243t+76<256t+79
\qquad(t\ge0).
\]

The first phase increases the starting value, so the tail's comparison with
the original target is essential. Some other rows overlap old classes; for
example 119 mod 128 lies inside the old 23 mod 32 class. Their densities must
not simply be added to the old density.

## 4. Uniform transfer into 3 mod 16

For h>=2 and each `1 <= e <= h`, define

\[
r=(3\cdot2^e+1)(3^h)^{-1}\pmod{2^{e+4}},
\qquad 1\le r<2^{e+4},
\]

\[
\Delta=2^{h+e+4}-3^{h+2}.
\]

Choose the least trial satisfying

\[
\Delta>0,\qquad\Delta r>21\cdot2^e-9.
\]

**Theorem B.** Such an e exists. Every positive integer in

\[
n\equiv2^h r-1\pmod{2^{h+e+4}}
\]

has actual phase `1^h 0^e`, lands in 3 mod 16, and follows the fixed tail
`1100` to a value strictly below its original start.

**Proof.** The congruence gives

\[
3^h a-1\equiv3\cdot2^e\pmod{2^{e+4}},
\]

so e is exactly the next even-run length and y is in the tail class. The
composite endpoint is

\[
\frac{3^{h+2}a+5\cdot2^e-9}{2^{e+4}}.
\]

The chosen inequality is precisely its comparison with `2^h a-1`, and it
persists for a>=r.

At the trial e=h,

\[
\Delta=4^{h+2}-3^{h+2}
\ge4^{h+1}+3\cdot4^h
=7\cdot4^h
\ge28\cdot2^h>21\cdot2^h-9.
\]

Thus e=h succeeds for every h>=2, proving totality independently of any
Collatz trajectory. QED.

Some initial classes are:

| h | Selected e | Certified class |
|---:|---:|---|
| 2 | 1 | 59 mod 128 |
| 3 | 1 | 39 mod 256 |
| 4 | 2 | 975 mod 1024 |
| 5 | 3 | 2143 mod 4096 |
| 6 | 3 | 4159 mod 8192 |
| 7 | 4 | 22911 mod 32768 |

In particular, for every t>=0,

\[
256t+39\xrightarrow{1110}432t+67
\xrightarrow{1100}243t+38<256t+39,
\]

\[
128t+59\xrightarrow{110}144t+67
\xrightarrow{1100}81t+38<128t+59.
\]

These are infinite arithmetic families with a proved switch into an
existing class. Neither argument relies on a list of separately simulated
point trajectories.

## 5. Symbolic suffix transfer from a source certificate

**Theorem C.** Let a valid certificate cover a dyadic class with exponent
ell, parity word w of length k<=ell, and least eligible source m. Split
`w=pv`, where p has length `1 <= j < k`. Suppose the affine multiplier of p
is greater than its denominator, so p is strictly expanding on every positive
input. Let u be the prefix image of m and z its full certified endpoint.

Then v is a valid descent certificate on the dyadic class

\[
y\equiv u\pmod{2^{\ell-j}},\qquad y\ge u.
\]

The lower bound u is part of the certificate.

**Proof.** The source and prefix inequalities give `z<m<u`. The suffix's
affine slope equals the full slope divided by the prefix slope. The full
slope is below one, and the prefix slope is above one, so the suffix slope
is below one. The suffix word has the stated compatible residue because the
source cylinder's affine prefix images differ by multiples of `2^(ell-j)`.
Its least eligible representative with lower bound u is exactly u. Its
endpoint there is z<u. The original checker therefore certifies the whole
new cylinder above u. This conclusion includes values not arising as exact
prefix images of source integers; the suffix affine inequality extends to
all larger values in its dyadic class. QED.

The implementation computes the source endpoint and prefix image directly
from the word's affine data. It tests all 58 nonempty proper prefix cuts of
the **existing** 59-step class certificate containing 27. In this particular
source, every such prefix has expanding slope. It produces 58 checked suffix
certificates, with their actual lower bounds retained.

This is uniform symbolic proof reuse. The input is one already proved
residue-class certificate, and the output is a class certificate for every
admissible cut. No list of target point values or newly searched point orbits
is supplied. Its finite instantiation alone is not a global coverage result.

For example, prefix cuts at positions 3, 4, 5, and 11 have least images 31,
47, 71, and 91, respectively. Every resulting suffix reaches 23 at that least
image and has a checked all-class strict inequality. At later cuts a lower
bound can exclude smaller positive members of the same residue; callers
must not discard that guard.

## 6. One actual phase followed by a checked known source

The full selector can also compute one actual phase from its input n and
seek a known certificate covering its actual odd endpoint y. The source
grammar consists of:

1. The previous cycle's independently total structural selector.
2. The two new h-families, using the h determined by the candidate source.
3. The fixed finite set of 58 symbolic suffix transfers.

It does **not** recursively apply the phase-switch rule while looking for a
source. At most one previous-selector result, two pullback results, and 58
suffix certificates are considered. This finite nonrecursive grammar is
why the selector's totality does not assume that repeated switches terminate.

For each matching source, concatenate the actual phase and the tail word,
and recheck the original-target inequality. To preserve all guards when
turning this into an entire starting class, choose

\[
\ell_{\rm new}\ge(h+e)+\ell_{\rm tail},
\qquad 2^{\ell_{\rm new}}>n.
\]

Use residue n and least representative n. An added period `2^ell_new`
changes the phase endpoint by a positive multiple of `2^ell_tail`, so its
source residue and lower bound persist. The phase's maximal h and e also
persist. The concatenated checker then proves descent for every member of
the resulting class, not just the starting point that selected it.

### Positive switch at 63

The actual phase has h=6 and e=3:

\[
63\xrightarrow{111111000}91.
\]

The suffix certificate at 91 has endpoint 23. The composite therefore
passes the original-target test `23<63`, despite the intermediate increase
`91>63`.

### Negative switch at 31

The actual phase from 31 lands at 121. The known 1 mod 4 tail sends 121 to
91. Although `91<121`, the original target fails because `91>31`. The
selector rejects that composite. Its separate suffix-source rule is what
supplies a valid certificate for 31.

### Unbounded reset control

The root's switching-geometry module supplies the diagnostic family

\[
n_j=\frac{2^{6j+2}-13}{9},\qquad j\ge1.
\]

Its actual phase has h=2 and e=1 and lands at `2^(6j-1)-1`, still above the
original n_j. The next odd-run budget is 6j-1. The tests retain this family
as a guard against treating an arbitrary phase exit or budget reset as
descent. The current selector handles its first case 27 through earlier
certificates, but its second case 1819 remains an explicit gap.

## 7. A fixed independently total selector, with an exposed complement

`select_certificate(n, fallback_steps=0)` first considers the direct source
grammar. If none applies, it computes one actual maximal phase and tries
the same nonrecursive source grammar at the endpoint, retaining n as target.
Failure returns `coverage_gap`. An optional fallback uses exactly the supplied
finite search budget and is labeled `bounded_fallback`; exhausted searches
remain gaps.

The h-family searches are bounded by the finite h of the given input. The
actual phase uses finite valuations and integer arithmetic. The suffix bank
is a fixed finite construction, and downstream lookup does not recurse.
Consequently this selector is total independently of Collatz. It is suitable
for the existing compressed ordinal/natural ranking machine without changing
that machine's missing coverage premise.

## 8. Overlap-aware quantitative evidence

The new families overlap old ones, so their individual densities have not
been added. The executable union checker builds a tree of residue bits read
least-significant first. A closed prefix subsumes its descendants; remaining
terminal prefixes are disjoint. Their weights `2^(-depth)` give the exact
finite union density. A separate test compares the result with all residues
at a common finite modulus.

For the **direct source grammar only**, truncated at h,t<=64, the exact
fractions give these rounded values:

| Direct classes included | Rounded exact partial density |
|---|---:|
| Previous cycle's structural classes | 0.9012254976758912600129422 |
| Also the two new pullback families | 0.9181372750039577579425112 |
| Also the finite symbolic suffix bank | 0.9181373815240661445743511 |

The calculation processes 376 cylinders, including overlaps. The finitely
many lower bounds on the finite suffix bank remove only finitely many
integers and therefore do not change this direct grammar's density.

The direct grammar has a natural density. Every omitted h-family class with
h>H lies in `n == -1 mod 2^(H+1)`. The old pumped-family tail has the bounds
proved in cycle 2, and the suffix bank has no omitted tail. Thus the error
bound for the **exact rational partial union** is

\[
2^{-65}+\frac{1}{7\cdot2^{248}}.
\]

This bound is not a rounding bound on the displayed decimals. The exact
fraction and exact upper bound are in `results.json`.

The actual-phase transfer rule can cover additional inputs. For the **full
selector including that rule**, only a finite audit is asserted here; no
exact density or existence-of-density claim is inferred from that audit.

With fallback disabled on every input from 2 through 100,000:

| Selected source | Count |
|---|---:|
| Previous cycle's structural selector | 90,127 |
| Pullback to 3 mod 16 | 1,285 |
| Pullback to 1 mod 4 | 405 |
| Symbolic suffix transfer | 12 |
| Actual phase followed by a retained-target source | 1,407 |
| Explicit coverage gap | 6,763 |

Thus 93,236 of the 99,999 tested starts obtain structural certificates. The
first gaps are 159, 199, 231, 239, 303, 327, 359, 367, 411, 415, 423, and 447.
They are uncovered inputs, not asserted divergent trajectories.

The first cycle's finite depth-20 sieve already certified density
15957/16384, approximately 0.97394. The present density is an extension of
the compact uniform source grammar, not a better finite-sieve record. The
substantive additions are the parameter-uniform actual-phase guards, proof
of a successful switch into a fixed tail, and reusable suffix-transfer rule.

## 9. Reproduction and interface

From the bundle root:

```bash
python -m unittest collatz_ordinal.switching_families.test_families -v
python -m collatz_ordinal.switching_families.experiments
```

Seven test groups pass. They independently check actual phase parities,
the unbounded reset diagnostic through j=20, four members of each new family
for every 2<=h<=100, all symbolic suffixes on multiple class members, positive
and negative original-target switches, exact overlap-aware union counts,
and selector soundness through 10,000.

The exported selector returns the existing cycle-2 `Selection` type, so
integration can use `.status`, `.source`, `.certificate`, and `.transport`
without changing its certificate-consumption contract. Other APIs are
`maximal_odd_even_phase`, `pullback_family`, `suffix_transfer`,
`seed_suffix_transfers`, and `try_phase_transfer`.

This cycle proves nontrivial guarded switches on explicit uniform domains.
It does not prove that every uncovered input eventually reaches one of
those domains, or that an unbounded sequence of admissible phase changes
has a decreasing global priority. Those are still the missing coverage and
switching obligations.
