# Cycle 11: exact descent through a maximal even connector

## 1. Result and scope

This extension admits a maximal even run after an insufficient first
alternating tail. The full original input remains the descent target.
The connector length b is explicitly required to satisfy

\[
b\le B=\operatorname{bitlength}(n).
\]

This is an admission guard, not a universal assertion about Collatz
trajectories. A family below shows that actual connectors can exceed B.

The generic language permits one or two expanding-phase/tail bursts,
with an optional connector after the first tail. A connector may itself
close the target, or its odd endpoint may start the second burst. Every
admitted successful word has length below 39B. Immediate connector
success has the stronger bound below 31B. The independent flat constructor
agrees with the separate compressed implementation, including the extra
endpoint bit needed when a certificate stops at a maximal connector.

A new named bridge family has a separately proved exact frozen tier.
It supplies complete classes missed by the cycle-10 adaptive public
selector and accepted by the new extension. The proof redoes the frozen
source exclusion because the connector introduces 00; the older no-00
argument is not applicable. Universal coverage is not established.

## 2. Exact generic guards and the complete length bound

Write P_a=1^a0, a>=2, for a maximal expanding odd run followed by one
even step, and T_q=(10)^q, q>=1, for a compatible alternating tail.
Every burst has a nonempty list of P_a phases and then a tail.

The word is either one burst, two bursts, one burst followed by 0^b,
or two bursts separated by 0^b. For b>0 the connector is required to
be the full maximal even run. Each displayed phase's following odd
bit makes its even suffix exactly one step. A following burst forces
the connector endpoint to be odd with odd run at least two.

### Immediate connector success needs an extra bit

If a word of K steps ends at the connector, no following executed bit
fixes the endpoint parity. The certificate therefore uses depth K+1
and the unique residue r satisfying

\[
3^s r+c\equiv2^K\pmod{2^{K+1}},
\]

where (3^s n+c)/2^K is the full affine action. This proves the endpoint
odd and the connector maximal on the entire cylinder. The additional
guard bit is not an executed shortcut step.

For example, n=7 has the seven-step word 1110100 and endpoint five.
The connector length is one, but its maximality requires depth eight.
The seven-bit lift n=135 has the same seven executed parities and an
even endpoint; it must not be included in this maximal-connector class.
The eight-bit class excludes it. This negative control is tested.

### Exact cutoff and original-input connector guard

Let delta=2^K-3^s. A noncontracting slope cannot produce descent because
the offset is positive. Otherwise the class lower bound is

\[
L=\max\left(2,\left\lfloor c/\delta\right\rfloor+1,
                 2^{b-1}\right)
\quad(b>0).
\]

For b=0 the last term is omitted. The inequality n>=2^(b-1) is exactly
equivalent to b<=bitlength(n) for positive n. Thus this input-relative
condition is retained in every cylinder, including lifted members.

A generic full word may contain members that already descend at its
first tail. Their shorter success is valid and the parser returns it.
Only the named family below is claimed to require its first tail and
connector to remain above the original target uniformly.

### Complete word bound

Let ell count all expanding-phase bits and Q all tail pairs. Each phase
multiplier lambda_a=3^a/2^(a+1) satisfies

\[
\lambda_a^3\ge(9/8)^{a+1}.
\]

Positive offsets and full descent imply

\[
(9/8)^\ell<(4/3)^{3Q}2^{3b}.
\]

The exact inequalities (9/8)^5>(4/3)^2 and (9/8)^6>2 follow from
3^12>2^19. Squaring gives

\[
2\ell<15Q+36b.
\tag{1}
\]

At a tail entry u=1+4^q d with d>=1, the endpoint is x=1+3^q d,
and u^3<x^4. If x_1 is the first tail endpoint and x_2<n the second,
the second burst begins at x_1/2^b and has an expanding prefix. Hence

\[
3^{3Q}<x_1^3x_2^3<2^{3b}n^7,
\qquad19Q<12b+28B.
\tag{2}
\]

Since K=ell+2Q+b, equations (1)–(2) imply

\[
K<19Q/2+19b<14B+25b\le39B.
\tag{3}
\]

If the connector itself closes the target, 3^Q<x_1<2^b n instead
gives 19Q<12b+12B and

\[
K<6B+25b\le31B.
\tag{4}
\]

The zero-connector cases retain the earlier 6B and 14B bounds.
The independent replay checks (1)–(4) with exact integers. The separate
parser charges all executed bits to 39B and has a proved explicit gap
outcome. Its endpoint-parity precision is tracked separately.

## 3. A named expanding bridge

The bridge

\[
A=P_5T_1\,0=111110100
\]

has affine action

\[
A(x)=\frac{729x+697}{512}>x.
\tag{5}
\]

For arbitrary finite lists a_1,...,a_t and b_1,...,b_s, all entries
at least two, take

\[
W=\left(\prod_{i=1}^{t}P_{a_i}\right)
 A\left(\prod_{i=1}^{s}P_{b_i}\right)P_hT_q,
\quad h\ge3,\quad q\ge4,
\tag{6}
\]

with its full exact cutoff. This constructor is `bridge_family`.
It does not assert that every parameter tuple has contracting slope;
noncontracting tuples are rejected. A sufficient uniform subfamily
that always contracts is provided in Section 6.

Every expanding phase raises its checkpoint. Both the first tail
endpoint and the connector endpoint remain above the original n:
the latter follows from (5), and the former is twice the latter.
The complete word forces the first maximal tail to have exactly one
pair and the connector exactly one even step.

Therefore every member is outside every raw pure-burst language,
regardless of its finite count or input-derived adaptive cap. Its
first maximal tail ends even while the original target remains open.
Public nonmembership additionally requires exclusion of the S_3
fallback. The exact-tier theorem below supplies that exclusion when
t+s>=2.

## 4. A fresh and complete frozen-base exclusion

Let S_0 be the unchanged cycle-3 selector with bounded fallback disabled.
The suffix bank and pumped family are not modified.

### Suffix bank: a single 00 block at an expanding prefix

Every word in (6) has exactly one occurrence of 00, at the end of A.
It also contains four successive 10 pairs in its final tail.

The finite bank audit verifies all 58 words and the following premises:

- All 36 odd-starting bank words end in 00.
- Every such bank word has strictly contracting affine slope.
- No bank word contains 10101010.

If an odd bank word were a prefix of (6), it would end at the only
00 occurrence. That prefix is the initial phase list followed by A.
Its multiplier is

\[
\left(\prod_i\frac{3^{a_i}}{2^{a_i+1}}\right)\frac{729}{512}>1,
\]

contradicting the bank word's contracting slope. Conversely, (6)
cannot prefix a bank word because it contains 10101010. Two parity
words realized by one input must be comparable by prefix, so these
two exclusions rule out every bank cylinder on the whole class.

This argument also applies after removing any initial preliminary
phase. It uses an expanding prefix at the sole 00 block, not the
false assertion that the new word has no 00.

### The entire pumped family

Every pumped word has the form (110)^v SEED_TAIL 0^e. The fixed seed
contains at least two separated blocks of consecutive zeros, so no
whole pumped word can prefix a word with only one such block. The
finite periodic/boundary audit also verifies that every pumped word
avoids 10101010. Thus (6) cannot prefix it either. This excludes all
pump counts, including prefixes whose first non-two run is five.

### Other direct sources

At a preliminary phase the input is odd with run at least two, its
even run has length one, and its child again has odd run at least two.
The even and one-mod-four elementary sources do not apply. The plain
odd-run source needs more than one even step. The interrupted source
and one-mod-four pullback require the following odd run to have length
one. The three-mod-sixteen pullback requires child prefix1100, whereas
the actual child begins111 or1101. Hence all these direct patterns fail.

At the bridge's P_5 start, the interrupted source would need at least
three even steps after its intervening odd step: using only two gives
the expanding map (5). The actual run has two even steps and then
another odd phase, so that source cannot match. A pullback to10 with
the actual single first even step has slope729/256>1; any accepted
version needs a different initial even run and mismatches the guard.
The pullback to1100 fails at its one-mod-four child.

### S_0's one-phase alternative

After a preliminary phase, the next suffix has no direct source by
the preceding exclusions, so the one-phase alternative fails.

After P_5, its child begins100 followed by the second expanding list.
The elementary10 source is compatible. An odd bank prefix must end
at the only00, so its sole possible word is100; the reverse-prefix
case is again excluded by the eventual four alternating pairs.
There are no pullbacks at this one-mod-four child. The two possible
composite words P_5T_1 and P_5T_1 0 have slopes729/256 and729/512,
both greater than one and positive offsets. Neither closes the
bridge's original input. Thus S_0 fails at the bridge start as well.

The final second-burst group has the independently proved cycle-7
terminal-ladder exclusion, including every h>=3 and the h=5 edge.
These arguments exhaust the frozen base's direct and one-phase rules.

## 5. Exact frozen tier and retained-target induction

**Theorem.** Every admitted member of (6) has exact minimum frozen
hierarchy tier

\[
\boxed{M=t+s+2.}
\]

At a preliminary first-burst phase, its actual endpoint has the suffix
family with one fewer preliminary phase. That endpoint exceeds n,
and the full endpoint is below n, so the suffix satisfies its own
exact descent cutoff. A lower-tier source request fails until the
suffix's exact minimum tier is available.

At the bridge start, the first maximal phase reaches a one-mod-four
input. Every tier inherits its elementary10 source, reaching an even
value still above the retained original target. The following source
inherits the elementary0 certificate, reaching the connector's odd
endpoint, still above that target. The remaining second group has
s+1 expanding phases and exact minimum source tier s+1 by the frozen
terminal-ladder theorem. Thus the bridge start requires tier s+2.

Adding the t preliminary first-burst phases increases this requirement
one at a time, yielding t+s+2. At every lower tier, the required source
call encounters the corresponding lower-tier gap. At tier M, each
required source is available.

The successful source may cross its own input before it crosses the
parent's retained original input. Every prefix before the final tail
lies above its starting checkpoint, so such a clipped return is inside
the final alternating tail. If it is still above the parent's target,
it is a proper tail endpoint with a remaining10 source guard. Those
sources continue until the original target closes. The displayed full
endpoint below n guarantees closure within the supplied word.

This proves success and failure of smaller tiers together, with the
strong invariant that returned witnesses are prefixes of the guarded
word and cross only at final-tail pair endpoints. Generic connector
certificates do not inherit this tier statement.

## 6. Uniform parameters, exact endpoint, and unbounded final work

For t,s>=0 and h>=t+s+3, define

\[
V_{t,s,h}=P_2^t\,A\,P_2^s\,P_hT_{2h}.
\]

This family always has original-target descent. Put

\[
\nu=9/8,\quad\mu=729/512=\nu^3,\quad
\beta_h=\tfrac12(27/32)^h,\quad\gamma_h=(3/4)^{2h}.
\]

The identities P_2(x)+5=nu(x+5) and
A(x)+5=mu(x+5)-97/128 give the exact full endpoint

\[
\boxed{z=\beta_h\mu\nu^{t+s}(n+5)+1
 -\beta_h\big((97/128)\nu^s+4\big)-\tfrac32\gamma_h.}
\tag{7}
\]

Its leading coefficient is below one half because

\[
\nu(27/32)=243/256<1,
\qquad\mu(27/32)^3=3^{15}/2^{24}<1,
\]

and h>=t+s+3. Every guarded input is at least seven, so
z<(n+7)/2<=n. The exact counts are

\[
K=3(t+s)+5h+10,\qquad
\text{odd steps}=2(t+s)+3h+6,
\]

and the exact frozen tier is t+s+2.

After only h of the final2h pairs, the full composite multiplier is
at least (1/2)nu^(t+s+h+3), which exceeds one because its exponent is
at least six and nu^6>2. Its offset is positive. Thus the original
target is still open after those h pairs. Required final-tail work
is unbounded in this uniformly successful family.

### Exact subfamily density

The classes with t+s>=2 are all outside the old S_3 fallback and the
old adaptive raw grammar. They are prefix-disjoint: the sole00 block
locates A and determines the split, and the final run h>=3 ends the
second P_2 list unambiguously. Their natural density is

\[
\sum_{k\ge2}(k+1)\sum_{h\ge k+3}2^{-3k-5h-10}
=\frac{383}{31\cdot65025\cdot2^{27}}
=\frac{383}{270552740659200}.
\]

Every member exceeds3^(2h), so only O((log X)^3) parameter triples
can contribute below X. Their counting errors are o(X), and the
convergent omitted cylinder mass tends to zero. This establishes
natural-density existence as well as the formal geometric sum.

The more general exact-cutoff class density is counted separately in
`../even_connector_density/`. The uniform subfamily is contained in
that broader set and must not be added to its density again.

## 7. Three compact complete classes outside cycle 10

Taking h=3,q=4 and two P_2 preliminary phases yields three distinct
27-bit classes. All have seventeen odd steps and exact frozen tier four.

| First prefix | Second prefix | Least/residue | Cutoff | Full endpoint |
|---|---|---:|---:|---:|
| empty | (2,2) | 77,304,607 | 72 | 74,380,114 |
| (2) | (2) | 112,449,563 | 73 | 108,195,508 |
| (2,2) | empty | 128,776,443 | 74 | 123,904,729 |

Each row denotes every n congruent to its residue modulo2^27 above
the cutoff, not just its least member. The old raw selector fails at
the even first-tail endpoint, and S_3 fails by the exact tier theorem.
The new connector selector accepts the whole class. Their union has
density3/2^27. No global minimum-new-input claim is made.

The parser can use a longer maximal final tail on some lifts. For
the third least representative it uses five final pairs and29 steps,
while the uniform27-bit certificate above remains independently valid.

## 8. Two precise remaining obstructions

### A residual infinite family after an admissible connector

For even j>=2, the earlier reset family

\[
n_j=(2^{6j+2}-13)/9
\]

has first expanding runs2 and6j-1, maximal first tail length one,
and tail endpoint

\[
E_j=(3^{6j}-1)/8.
\]

Its following maximal connector has b=v_2(j), and B=6j-1, so b<=B.
Its odd endpoint is Y_j=E_j/2^b and still exceeds n_j. One direct
bound is

\[
Y_j\ge\frac{729^j-1}{8j}
\ge91\,64^{j-1}
>\frac49\,64^j>n_j,
\]

using2^(v_2(j))<=j,729/64>2, and2^(j-1)>=j.

For j congruent to6 modulo8, write j=2k with k congruent to3 modulo4.
Then b=1 and

\[
Y_j=(3^{12k}-1)/16\equiv3k\equiv1\pmod4,
\]

because3^12 is49 modulo64. Its next odd run therefore has length one.
The second burst requires an odd run at least two, so this entire
infinite subfamily still lies outside the new raw grammar even after
the connector is admitted.

This is not a uniform public-gap or divergence claim. The experiment
records raw and public outcomes separately; j=2 gives n=1819, which
the unchanged structural fallback already accepts.

### The connector cap is genuinely restrictive

For every integer a>=5, set

\[
k=3^a,\quad b=k-3,\quad
n=\frac{2^a(2^k+1)}{3^{a+1}}-1.
\]

The integer identity v_3(2^(3^a)+1)=a+1 follows by induction from
x^3+1=(x+1)(x^2-x+1): when x is-1 modulo3, the second factor has
valuation exactly one. The quotient is odd, so v_2(n+1)=a.

The actual P_a endpoint is (2^(b+2)-1)/3. Its maximal alternating
tail has exactly one pair, reaching2^b, and its maximal even connector
of length b reaches one. However,

\[
\frac{n+1}{2^{b-1}}
=\frac{2^{a+4}(1+2^{-k})}{3^{a+1}}
<\frac{640}{729}(2/3)^{a-5}\le\frac{640}{729}<1.
\]

Therefore bitlength(n)<b. These are valid descending executions that
fail the new explicit connector-length guard. The constructor's
lower bound2^(b-1) correctly excludes them from a purported class
with that bounded connector.

The old interrupted odd/even/odd family nevertheless accepts each of
these inputs: its required final even count is at most a, whereas the
actual run has b+1 even steps after the intervening odd step. Thus this
is a raw admission obstruction, not a public gap. It demonstrates why
the cap must be stated rather than assumed universally.

## 9. Verification and exact scope

Run from repository root:

```sh
python3 -m unittest -v collatz_ordinal.even_connector_arithmetic.test_arithmetic
python3 -m collatz_ordinal.even_connector_arithmetic.experiments
```

Nine test groups pass. The reproducible experiment records nine lifts
of the three fixed classes, fourteen uniform-family lifts, eight reset
indices, and three long-connector cap exceptions. It independently
checks compressed/flat agreement, exact retained-target endpoints,
the extra parity bit, source-tier boundaries, source-bank exclusions,
unbounded final-tail work, and the distinct raw/public outcomes.

The source, tests, experiment script, exact results, and this report
are new cycle-11 artifacts. Earlier source files are unchanged. The
parameter-wide results rely on the written proofs; finite replay is
implementation evidence. These arithmetic and grammar results are
not claimed as Lean theorems. The separate formal development handles
actual phase clipping and its natural rank interface.

Universal successful certificate production remains open.
