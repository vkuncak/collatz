# A bounded maximal even connector after a failed tail

## 1. Result and scope

The new raw certificate language permits at most two expanding bursts,
with one optional maximal even connector after the first tail. Its
length b must satisfy b<=B, where B is the ORIGINAL input's bit length.
The connector can itself close the original target, or its odd endpoint
can begin the second burst. The complete recognition bound is

\[
K<39B.
\]

Every continued parse reduces this finite natural budget. Recognition
is complete for this explicitly guarded language and does not assume
Collatz termination. The public wrapper retains the entire cycle-10
adaptive selector as fallback.

The extension has a proved strict gain. The three complete classes

\[
n\equiv 77{,}304{,}607,
\quad 112{,}449{,}563,
\quad 128{,}776{,}443\pmod{2^{27}}
\]

have exact frozen minimum tier four and are all outside the previous
adaptive public selector. They are disjoint and give a strict-gain
natural-density lower bound 3/2^27. Their least members are examples,
not a claim of global minimality. A broader uniform family has
unbounded exact tiers and unbounded necessary final-tail work.

The extra connector removes the former even-endpoint syntax blocker
for the even-j reset family. It does not prove those resets successful.
The infinite subfamily j congruent to 6 modulo 8 still cannot start the
required next expanding run. A separate explicit family shows that
the connector guard b<=B genuinely excludes some actual terminating
prefixes. Neither fact implies a public gap or divergence.

## 2. Grammar, guards, and exact certificates

Use the shortcut map C(n)=n/2 on even n and C(n)=(3n+1)/2 on odd n,
with execution stopping at one. Let P_a=1^a 0, a>=2, be a maximal odd
run followed by exactly one even step. A burst is a nonempty list of
such phases followed by T_q=(10)^q, q>=1.

The admitted forms are:

- One burst, ending after its tail.
- Two bursts with no even connector, retaining the cycle-9 grammar.
- One burst followed by a maximal even run 0^b, ending at its odd value.
- Two bursts separated by a maximal even run 0^b.

In the last two cases 1<=b<=bit_length(original input). No connector
after the second burst is part of this language. A fixed whole-word
class can already descend after its first tail; the operational parser
then returns that earlier proof. Uniform first-tail failure is asserted
only for the separately proved bridge subclass.

For the full word, write its affine action as

\[
F(n)=(3^s n+c)/2^K.
\]

Positive descent requires delta=2^K-3^s>0. The exact affine threshold
and the connector's input-relative guard are combined in

\[
L=\max\left(2,\left\lfloor c/\delta\right\rfloor+1,
2^{b-1}\right),
\]

where the last term is omitted when b=0. The condition n>=2^(b-1)
is exactly b<=bit_length(n). The class uses the unique chronological
parity cylinder and this lower bound, with one refinement when needed.

### A terminal maximal connector needs an extra endpoint bit

When the word stops immediately after its connector, the maximality
guard says that the endpoint is odd. K chronological parity bits do
not determine the endpoint parity. The constructor therefore uses
depth K+1 and residue

\[
r=(2^K-c)(3^s)^{-1}\pmod{2^{K+1}}.
\]

This proves the whole K-bit prefix and an odd endpoint. If a second
burst follows, its next odd bits already encode that connector guard,
so depth K suffices. Certificate depth and actual step length are
kept separate throughout the implementation and budget proof.

For example,7 follows 1110100 to 5. The claimed one-step connector is
maximal on the depth-eight class n congruent to 7 modulo 256. Input 135
has the same seven chronological bits but ends at 86, which is even.
Its actual connector has length two and ends at 43. A seven-bit affine
descent certificate remains valid, but it does not preserve the claimed
maximal connector. The family checker rejects that lost endpoint bit.

### The compressed program extension

The new module adds an even(b) leaf with summary(b,0,0), representing
0^b. It keeps phase, sequence, and repetition nodes. Every dependency
must point to an earlier array index, giving an independent finite
acyclic checker. Existing cycle-5 through cycle-10 files are unchanged.

The checker recomputes exact affine summaries, integrality residue,
least eligible representative, strict original-target inequality, and
any explicit endpoint parity. The outer affine multiplier of every
suffix is odd, including an even-only suffix whose multiplier is one.
Thus endpoint integrality still forces the required intermediate
parities, as in the earlier program proof. Materialization is optional
interoperability and is separately checked by the original flat checker.

The generic Family has no minimum-tier metadata. The family checker
reconstructs the grammar, connector guard, and cutoff exactly; a valid
affine certificate alone is not silently upgraded to a maximal-phase
or hierarchy claim.

## 3. Complete input-derived length bounds

Let ell count all expanding-phase bits, Q all alternating pairs, and b
the optional connector length. Every phase has multiplier
lambda_a=3^a/2^(a+1), with

\[
\lambda_a^3\ge(9/8)^{a+1}.
\]

All non-even affine offsets are positive. Final descent therefore
implies the complete slope is below one, giving

\[
(9/8)^\ell<(4/3)^{3Q}2^{3b}.
\]

Put A=9/8 and D=4/3. The exact comparison 3^12>2^19 gives A^5>D^2
and A^6>2. Squaring the previous inequality yields

\[
A^{2\ell}<D^{6Q}2^{6b}<A^{15Q+36b},
\qquad 2\ell<15Q+36b.
\tag{1}
\]

At any compatible tail, u=1+4^q c with c>=1 and x=1+3^q c. Direct
comparison gives u^3<x^4 and 3^q<x. Let x_1 be the first tail endpoint,
v=x_1/2^b the next burst start, and x_2<n the final tail endpoint.
Because the second expanding list increases v,

\[
3^{3Q}<x_1^3x_2^3<2^{3b}x_2^7<2^{3b}n^7.
\]

Raising to the fourth power and using 3^12>2^19 and n<2^B gives

\[
19Q<12b+28B.
\tag{2}
\]

The full executed length is K=ell+2Q+b. Combining (1) and (2),

\[
K<19Q/2+19b<14B+25b\le 39B.
\tag{3}
\]

If the connector itself is the final successful stage,3^Q<x_1<2^b n
instead gives 19Q<12b+12B, so

\[
K<6B+25b\le 31B.
\tag{4}
\]

The ordinary one- and two-burst no-connector branches retain their 6B
and 14B bounds. A single 39B budget therefore suffices for every branch.
These inequalities count actual steps K. The extra endpoint guard bit
in a terminal connector certificate is not an executed Collatz step.

## 4. Total and complete greedy recognition

The parser stores original n and the natural budget 39B. It reads the
actual odd-run length a=v_2(current+1), requires a>=2, and checks that
a+1 fits before computing the closed phase endpoint. That endpoint
must be odd, since an alternating tail or another one-even phase
must follow. A second consecutive even step at this position is an
explicit grammar gap.

At a tail entry u it takes q_max=floor(v_2(u-1)/2). If q_max=0,
the expanding list continues. Otherwise all 2q_max tail bits are charged
before its closed endpoint is computed. Strict descent below original
n returns a certificate immediately.

After a failed first tail, an odd endpoint can start the second burst.
For an even endpoint x, the parser computes b=v_2(x), checks b<=B and
the remaining step budget, and takes the full connector x/2^b. If it
is below n, the parser returns the terminal-connector certificate with
its extra endpoint bit. Otherwise its next odd run must be at least
two to start burst two. A failed second tail ends recognition.

Every continuing phase consumes at least three budget units. Tail and
connector consumption also strictly decrease the same natural measure.
At most floor(39B/3)+1 phase reads occur, including a possible final
failing read. Closed integer arithmetic and valuation computations are
finite and do not search an orbit for a presumed future delimiter.

For completeness, take any admitted successful whole word. Its phase
runs are forced by actual parity. Every nonfinal tail is maximal:
a shorter tail leaves a value 1 modulo 4, which is neither even for a
connector nor suitable for an expanding run of length at least two.
The connector must be the actual maximal even run because its endpoint
is guarded odd. These forced prefixes match the parser.

If the final stage is a tail, extending it to q_max only decreases
further and preserves the original target and connector guard. The
extended word obeys (3), or the stronger earlier no-connector bound.
If the final stage is a connector, it obeys (4). Consequently every
prefix of the successful greedy word fits the 39B budget. The parser
finds that descent or an earlier successful tail. Its gap outcome
therefore means this stated grammar supplied no certificate, not that
the orbit diverges.

The public selector falls back to cycle 10 select_adaptive on every
raw gap, preserving all its earlier accepted inputs. The raw 39B bound
does not replace the separate, larger bound of that fallback.

## 5. Fresh bridge-class exclusion and strict public gain

Let A=P_5T_1 0. Its exact affine action is

\[
A(n)=(729n+697)/512>n.
\]

The named bridge subclass has word

\[
\left(\prod_{i=1}^tP_{a_i}\right)
A
\left(\prod_{i=1}^sP_{b_i}\right)P_hT_q,
\quad a_i,b_i\ge 2,\ h\ge 3,\ q\ge 4,
\tag{5}
\]

and the full exact affine cutoff. The first maximal tail has one pair
and ends even above the original input. The maximal connector has
length one and still ends above that input. Thus every raw pure-burst
selector, including the previous adaptive one, stops at that first
tail on every member of this class.

A fresh frozen-base proof is necessary because (5) contains 00. Its only
00 block is at the bridge. Any word prefix ending there has expanding
slope greater than one, so it cannot be one of the contracting suffix
bank certificates. Reverse prefix comparability is excluded by the
four final 10 pairs, absent from every bank word. Pumped seed words
contain separated 00 blocks, whereas (5) has only one; the reverse
comparison is again excluded by four alternating pairs. Direct base
families, both pullbacks, and the actual phase-transfer attempt are
checked separately in the arithmetic report.

At the bridge's first phase endpoint, an inherited 10 source reaches
the even failed-tail checkpoint. A possible 100 bank source includes
the connector, but its composite endpoint is still above original n.
The source drain must continue into the terminal group. Structural
induction across the preliminary phases and this failed bridge gives
the exact minimum frozen tier

\[
t+s+2.
\tag{6}
\]

This is a theorem for (5), not for every generic connector family.
All claimed source returns remain prefixes of the guarded word; any
source that first descends only below its local checkpoint is followed
by further guarded 10 sources until the ORIGINAL target closes.

Taking h=3,q=4 and distributing two P_2 phases before and after A
gives three distinct depth 27 classes:

| Preliminary counts(t,s) | Least member | Exact cutoff | Full endpoint |
|---|---:|---:|---:|
| (0,2) | 77,304,607 | 72 | 74,380,114 |
| (1,1) | 112,449,563 | 73 | 108,195,508 |
| (2,0) | 128,776,443 | 74 | 123,904,729 |

All have 17 odd steps and exact frozen tier four. The prior adaptive
raw grammar fails, and its S_3 fallback fails by (6), so every member
is a new public success. The three residue cylinders are disjoint,
giving a rigorous strict-gain density lower bound 3/2^27. The maximal
parser sometimes returns a longer final tail; for the third least
member it uses 29 steps and reaches 92,928,547. The fixed 27-bit proof
remains valid on the entire class.

The uniform specialization

\[
P_2^t A P_2^sP_hT_{2h},\qquad h\ge t+s+3,
\]

has exact tier t+s+2 and a universally contracting shifted bound.
Even after h final pairs its multiplier is
(1/2)(9/8)^(t+s+h+3)>1, so those h pairs still do not close the
original input. This gives unbounded necessary tail work. The exact
endpoint identity and uniform parameter proof are independently
recorded in [the arithmetic report](../even_connector_arithmetic/RESULTS.md).

## 6. Explicit remaining raw obstructions

### The old even-endpoint blocker is admitted, but some resets still fail

For n_j=(2^(6j+2)-13)/9 and even j>=2, the maximal connector after the
first tail has length b=v_2(j)<=B. Its endpoint still exceeds n_j.
The new parser consumes this connector instead of rejecting the first
even tail endpoint immediately.

If j=2k with k congruent to 3 modulo 4, then b=1 and the connector
endpoint is

\[
Y=(3^{12k}-1)/16.
\]

Since 3^12 is congruent to 49 modulo 64, Y is congruent to 3k, hence to 1
modulo 4. Its next odd run therefore has length one. The required
second expanding burst cannot start. Also Y>n_j, directly from
9*3^(6j)>64*2^(6j) for j>=1. Thus every j congruent to 6 modulo 8
is a remaining raw gap. This is not a universal public-gap theorem.
For example the different index j=2 gives 1819, already accepted by S_3.

### The cap b<=B cannot be treated as a universal trajectory fact

For a>=5 put k=3^a, b=k-3, and

\[
n=\frac{2^a(2^k+1)}{3^{a+1}}-1.
\]

The exact divisibility v_3(2^(3^a)+1)=a+1 makes this an integer whose
n+1 has exact two-adic valuation a. Its first burst P_aT_1 ends at
2^b, and the full maximal even connector reaches one in b steps.
However

\[
\frac{n+1}{2^{b-1}}
=\frac{2^{a+4}(1+2^{-3^a})}{3^{a+1}}<1,
\]

first at a=5 and then decreasing by a factor below 2/3 at each increment.
Hence bit_length(n)<b. The new raw grammar correctly excludes these
inputs by its explicit admission guard despite their known descent.
For a=5 the connector length is 240 and the original bit length is 239.
The preceding public selector still certifies the checked examples,
and the new public fallback preserves them. This is a guard-limit
negative control, not a divergence claim.

## 7. Verification and boundaries

Reproduce from the repository root:

```sh
python3 -m unittest -v collatz_ordinal.even_connector.test_connector
python3 -m collatz_ordinal.even_connector.experiments
```

Eight test groups cover the extended acyclic checker, independent flat
arithmetic and actual parity replay, terminal endpoint precision, the
real connector cap, whole-class strict gains on lifts, earlier-success
semantics, no-connector conservativity, fallback preservation, raw
reset gaps, and natural-budget edges. Tampering with the connector,
residue, cutoff, endpoint precision, or dependency order is rejected.

The exact experiments record nine fixed-class lifts, six uniform
families, immediate-connector examples, two cap-boundary negative
controls, eight reset connectors, and twelve retained public results.
Finite runs support the implementation; the written parameter proofs
establish the uniform claims. The files do not claim a complete Lean
refinement of this parser or any universal Collatz coverage theorem.
