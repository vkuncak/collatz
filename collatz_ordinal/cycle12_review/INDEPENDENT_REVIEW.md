# Cycle 12 independent review

Reviewed on 2026-12-06 by the formal cycle 11 worker. This directory
contains new review artifacts only. No prior formal source, audit,
build log, or receipt is changed.

## Result and scope

The reviewed extension allows an empty second expanding-phase list
after a maximal even connector, followed by a nonempty alternating
tail. Its original-target checks, stopped-execution guard, connector
precision, and finite recognition argument are consistent. The fresh
source exclusion supports the named direct-tail theorem without the
old four-final-pair hypothesis. The arbitrary-phase density calculation
and the separate variable-connector theorem also pass independent
algebraic and implementation review.

All 31 implementation test groups were rerun together and passed:
12 parser/program groups, 10 arithmetic groups, and 9 density groups.
The output is saved in `test_replay.log`. A separately written finite
catalogue probe checks all 58 frozen bank words and a complete set of
65 length-eleven pumped-word windows. That probe is separate evidence,
not an additional trajectory experiment or a claim of global coverage.

## 1. A necessary new stopped-execution guard

An empty second expanding list exposes an edge case that the older
nonempty list excluded by parity. A connector can reach one. The
unrestricted shortcut map then admits arbitrarily many formal `10`
repetitions through 1, 2, 1, but the repository's execution stops at one.
Such repetitions would invalidate the strict tail-growth estimate
and the claimed input-derived length bound.

The new constructor explicitly requires the bare second-tail entry
v to exceed one. If the complete prefix through the connector has
affine action

\[
v=(A n+c)/d,
\]

the exact original-input cutoff is

\[
n\ge\left\lfloor\frac{d-c}{A}\right\rfloor+1.
\]

The implementation combines this with the ordinary nonterminal-input,
strict-descent, and connector-cap lower bounds. It computes this cutoff
from the prefix's executed length, independent of its guard precision.
The family checker reconstructs it, so an affine certificate alone
cannot silently omit the stopped-entry condition.

The negative control is concrete. Input 13,256,071 follows
P_3 T_1 0^24 to one in 30 steps. Appending T_1000 is algebraically
compatible with the unrestricted map and passes the generic affine
checker, but does not describe stopped execution. The new family
requires lower bound 13,256,072 and excludes that input. The operational
parser instead returns its immediate connector success at one, with
30 executed steps and guard depth 31. It returns before evaluating
the valuation of v-1. A later eligible cylinder lift supports the long
word and satisfies the length bound.

This is a semantic guard added by the new wrapper. The frozen affine
kernel continues to establish its existing unrestricted affine claim.

## 2. Connector maximality, targets, and complete recognition

The complete even connector is retained. Its length b is bounded by
the ORIGINAL input's bit length B, encoded in the class cutoff
n>=2^(b-1). Later larger checkpoints cannot enlarge this allowance.
All successful endpoint comparisons retain the original n.

If execution stops immediately after the connector, an additional
odd endpoint bit remains necessary: K executed steps use depth K+1.
If a second tail follows, its first odd chronological bit already
guards the connector endpoint. A bare second tail begins `10`, so
it additionally forces that odd endpoint to be 1 modulo 4. Its separate
entry>1 cutoff excludes the terminal instance of that residue.

The 39B bound survives the empty expanding list. If x_1 is the first
tail endpoint, v=x_1/2^b the connector endpoint, u_2 the second tail
entry, and x_2<n the final endpoint, the relevant estimate is

\[
x_1^3=2^{3b}v^3\le2^{3b}u_2^3<2^{3b}x_2^4.
\]

The first comparison becomes equality when there are no second
expanding phases; the strict tail inequality still supplies the needed
strictness. Combining it with the complete-word slope inequality gives
the same 19Q<12b+28B and K<39B estimates. Immediate connector success
retains K<31B. All these inequalities count executed steps, not the
extra endpoint guard bit.

The completeness argument respects maximality. A nonfinal unexhausted
tail would leave a value 1 modulo 4, which is neither even for a
connector nor suitable for a nonempty expanding list. An empty second
list is allowed only after a nonempty connector. Therefore nonfinal
tails are still forced maximal. A final compatible tail may be
extended to its maximum, decreasing the value further while preserving
the retained target. Because its entry exceeds one, the strict length
proof applies to this extended word as well.

The parser's bare-tail branch can execute only the second tail and
then return success or a grammar gap. Every continuing phase consumes
at least three units of the same finite natural budget. The complete
cycle 11 public selector remains the fallback. Generic fixed-word
families can succeed earlier, and the parser correctly returns that
earlier certificate. The named theorem below supplies stronger uniform
first-tail and connector failure statements only for its own classes.

## 3. Fresh source exclusion for every compatible q>=1

Write P_a=1^a0, T_q=(10)^q, and A=P_5T_1 0=111110100. The named
direct-tail word is

\[
\left(\prod_{i=1}^{m}P_{a_i}\right)A T_q,
\qquad a_i\ge2,\quad q\ge1,
\]

with contracting full slope and the exact affine descent cutoff.

The older four-pair argument cannot justify all these parameters.
The independently audited replacement is the eleven-bit marker

\[
M=11111010010.
\]

Every named word contains M. None of the 58 frozen bank words contains
it. The independent probe also constructs every possible length-eleven
window of the entire pumped family `(110)^v SEED_TAIL 0^e`, for arbitrary
nonnegative v,e. Such a window is periodic, internal to the seed,
across one of its two boundaries, or all zeros. The seed is longer
than eleven bits, so a window cannot cross both boundaries. There
are 65 distinct windows in this finite reduction, and M is absent.

This excludes a named word being a prefix of a bank or pumped word.
For the opposite prefix direction, every odd bank word ends in `00`
and has strictly contracting slope. The named word has only one `00`,
at the end of its expanding bridge prefix. A bank prefix would end
there and would have expanding slope, a contradiction. A complete
pumped word has at least two separated multiple-zero blocks, whereas
the named word has only one; it cannot be a prefix either.

At the P_5 phase's child, the guarded suffix begins `10010`. The finite
audit finds exactly one prefix-comparable bank word: `100`. Together
with the elementary `10` source, these are the only compatible direct
sources requiring attention there. Their composite parent prefixes
have slopes 729/512 and 729/256, both above one, so neither closes
the retained original target in the frozen base selector.

The other direct-source exclusions and preliminary-phase induction
are consistent with the frozen selector: each preliminary phase expands,
its child begins another run of length at least two, and removing the
phase preserves the named suffix and its exact descent cutoff. At the
bridge, tier one drains the elementary `10`, the connector's `0`, and
subsequent guarded `10` sources until the original target closes. This
gives exact frozen minimum tier m+1. A source that only crosses its
local checkpoint does not discharge the retained parent target;
remaining final-tail sources continue that obligation.

For m>=3 the frozen S_3 fallback fails, while the cycle 11 raw parser
reaches the still-open connector endpoint in residue 1 modulo 4 and
cannot begin its required expanding second list. Hence these are
whole-class gains over the previous public selector. For m<=2, raw
failure alone does not imply a public gap; the old S_3 fallback already
supplies the named class.

The compact example P_2^3 A T_3 has residue 7,571,451 modulo 2^24,
cutoff 17, 15 odd steps, and endpoint map

\[
\frac{3^{15}n+40,690,711}{2^{24}}.
\]

Its least member reaches 6,475,573 along that fixed word. The greedy
parser can extend the final tail: at that least input it uses 26 steps
and reaches 4,856,680. These are compatible certificates with different
returned prefix lengths, not conflicting endpoint claims.

## 4. Density of the named new subset

For m preliminary runs with total S, the number of lists is
N(S,m)=binomial(S-m-1,m-1) when m>=1 and S>=2m. The empty list is
the separate case N(0,0)=1. The least contracting final tail satisfies

\[
3^{S+6+q_0}<2^{S+m+9+2q_0},\qquad q_0\le2S+2.
\]

The stated upper bound follows from the multiplier
(6561/8192)2^(-m)(27/32)^S at q=2S+2. The code's binary search uses
this proved upper endpoint and a noncontracting q=0 lower endpoint.
Different preliminary lists have incompatible parity cylinders.
For a fixed list, longer tails have nested cylinders, though their
exact-cutoff admitted sets can add finitely many points below the
canonical cutoff. The report correctly distinguishes these claims.

Density existence is justified independently of formal word summation.
If S>L, the first L preliminary bits avoid `00`. Their union lies in
a finite prefix cover of mass at most (3/4)^floor(L/2), tending to zero.
This also controls all infinitely many cutoff exceptions. The finite
groups S<=L contribute their ordinary cylinder densities.

The weighted tail bound also checks. From 3^12>2^19 and contraction,
5q>7S-12m+6>=S+6. Therefore omitted S>L requires
Q_L=max(1,floor((L+7)/5)+1). At z=4/3, the phase generating function
has value 2/3, giving prefix moment

\[
J_{m_0}=\frac3{512}(2/3)^{m_0},\qquad J_3=1/576.
\]

Thus the omitted mass is at most
J_(m_0)(3/4)^(L+1)4^(-Q_L). The exact finite sum and rational enclosure
implementation agree with these formulas. For m>=3, the recorded
density is approximately 9.279408135690534 times 10^-8. This is the
density of the proved named subset; it supplies a lower bound for
the lower natural density of the entire public gain.

The P_2-only subset, approximately 6.731819774039925 times 10^-8,
and its q=k+2 subunion of density 1/(31*2^23) are already contained
in the broader count. They must not be added to it.

## 5. Variable-length bridges strengthen an existing domain

The separate family has H=2b+3, b>=1, k=t+u, h>=k+b+2, and word

\[
P_2^t\,(P_H T_1 0^b)\,P_2^u P_h T_{2h}.
\]

Let nu=9/8 and mu=nu^(b+2). The bridge's exact map is
mu(x+1)-2^(-b-3), and its shifted value is below mu(x+5).
Together with P_2(x)+5=nu(x+5), the terminal coefficient
beta=(1/2)(27/32)^h is bounded by

\[
\beta\mu\nu^k<1/2.
\]

The complete endpoint is below (n+7)/2, so guarded n>=7 descends.
After only h final pairs, the full slope is
(1/2)nu^(k+b+2+h)>1, with positive offset. Those h pairs still leave
the original target open. The final endpoint exceeds 3^(2h), forcing
n>3^(2h)>2^b and making the connector cap automatic.

There is one contiguous multiple-zero block of length b+1, containing
b overlapping `00` occurrences. Bank-prefix arguments must use that
block, rather than the false assertion of a single `00` occurrence.
Every prefix ending inside it has slope at least the full expanding
bridge's slope. The final 2h pairs include four pairs and supply the
separate reverse-prefix exclusion. The exact frozen tier is t+u+2.

These words were already admitted by cycle 11. Their new contribution
is the uniform theorem and density calculation, not additional cycle 12
public coverage. Their lengths are K=3k+3b+5h+7. Independent summation
gives density 16/(31*255^3) over all k>=0, or
383/(31*255^3*2^19) for k>=2. The latter is 256/255 times the older
b=1 uniform-family density. Neither quantity belongs in the newly
admitted direct-tail density.

The variable-family density proof also has uniform cutoff control.
Its affine descent cutoff is at most seven, and its connector cutoff
2^(b-1) is below the modulus 2^K. Each cylinder therefore loses at most
one positive representative to its cutoff. The bound n>3^(2h) leaves
only O((log X)^4) parameter tuples that can contribute below X, giving
o(X) total counting error; the remaining geometric series tail tends
to zero.

## 6. A precise remaining infinite raw obstruction

The final parser report proves a further residual for the earlier
reset inputs n_j=(2^(6j+2)-13)/9 with j congruent to 6 modulo 32.
Writing j=2k gives k congruent to 3 modulo 16. The existing first
connector ends at Y=(3^(12k)-1)/16. Since 3^12 is congruent to
1-16 modulo 256, Y is congruent to -k, hence to 13 modulo 16.
Its new maximal alternating tail therefore has exactly one pair.

The resulting endpoint is

\[
X=\frac{3^{6j+1}+13}{64}\equiv2\pmod4.
\]

Its next maximal connector would have length one. Moreover X/2>n_j
is exactly equivalent to

\[
3^{6j+3}+1781>2^{6j+9}.
\]

The stronger inequality without the positive constant holds at j=2
and propagates because the sides grow by factors 729 and 64. Thus
both the second tail and its next connector endpoint stay above the
retained original target for the entire stated infinite subfamily.
The new grammar stops after that second tail. This establishes an
infinite raw residual; it does not establish a universal public gap
for those inputs. The extra regression covering this result brought
the final independently rerun suite to 31 groups.

## 7. Verification boundary

The successful combined test invocation was:

```sh
python3 -m unittest -v collatz_ordinal.connector_tails.test_connector_tails collatz_ordinal.connector_tail_arithmetic.test_arithmetic collatz_ordinal.connector_tail_density.test_density
```

The separate catalogue audit is reproduced by:

```sh
python3 -m collatz_ordinal.cycle12_review.catalogue_probe
```

The component authors' experiment scripts and their larger example
tables are additional saved artifacts. Their counts are not presented
as independent reruns by this reviewer. The rerun evidence here is
exactly the 31 test groups and the separately recorded finite catalogue
audit.

No new Lean declaration is added in this checkpoint. The grammar,
39B recognition proof, marker/source exclusion, minimum tiers, and
density results are not claimed as Lean kernel theorems. The frozen
cycle 11 internal phase-clipping development does not establish a
concrete refinement of these Python functions or their serialized
certificates. Universal first descent and Collatz termination remain
open.

## 8. Reviewed file hashes

These SHA-256 hashes identify the reviewed stable artifacts. The three
experiment drivers and saved outputs were inspected; their full example
runs remain the component authors' evidence, as distinguished above.

| File relative to `collatz_ordinal/` | SHA-256 |
|---|---|
| `connector_tails/program.py` | `854384d50631bfe58536a70b43a49a58f95b42b338b86d6ec5f8dfaffa3491a1` |
| `connector_tails/parser.py` | `10249dde3d5706d9d52f0e0a0a1432fc777eead4105a38027f59a542e8f650d3` |
| `connector_tails/test_connector_tails.py` | `53b682a9f215032fe7ca5a29a7e73d6d44195e4d3aaf319e64c3254e2c1d89ab` |
| `connector_tails/experiments.py` | `cce492b74345c4ffba5389902a0ec5a2f5006a5b91dfcd0b90023da38882e456` |
| `connector_tails/results.json` | `08850c0223f8cefe74e45aa9eeba7cf001229ddd263ef434282d758a680603f5` |
| `connector_tails/REPORT.md` | `7ed3e95c0f8f6dd363e5b0169956e525cf55a459631e73e88fe820bf7b5ea531` |
| `connector_tail_arithmetic/arithmetic.py` | `a78048c977e74aa7451ab887ab4ee624fd7064f71413559ce3a9620760a97ef9` |
| `connector_tail_arithmetic/test_arithmetic.py` | `15d8cf7e10ce368183957b55f550e4602561eb450e95b0ab7030acf1bcdb4ad4` |
| `connector_tail_arithmetic/experiments.py` | `21c87a2f0adc7c1f5249cb3f6accef6fa6593c3134176f14234717b92c697598` |
| `connector_tail_arithmetic/results.json` | `1845a6dba02557534e54bbac4ae25dc81738617689893b9deae31d3bfdfcfa2f` |
| `connector_tail_arithmetic/RESULTS.md` | `23b227f4598fe10eebc582dc778e278ae130f89cffb1e8b6c5dec06d41bc2be1` |
| `connector_tail_density/density.py` | `eb9f6337a86c97fc26ea330db19df80db6291240fa5cde59bcd89b99f7d5ec55` |
| `connector_tail_density/test_density.py` | `881f1c4ad219b7cfcb8aa4d5fde5e9918b9069bf27ac3dec6d92b29fe4b3acfe` |
| `connector_tail_density/experiments.py` | `b6bbe141c17d03a025cbb205c16f8b3f100f26421f51891d2f167a48e3c59117` |
| `connector_tail_density/results.json` | `9e0f6c11b8696e17936b44855fbf172a04a186f453ef1520725324e66361b057` |
| `connector_tail_density/DENSITY.md` | `36b012b308dddf6d2f979879f6ac0b7a3a7d2afd09644f4b581e6141774572cc` |
