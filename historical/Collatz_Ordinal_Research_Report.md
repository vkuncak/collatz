# Collatz from the viewpoint of ordinals: research through cycle 12

Date: 6 December 2026. This report consolidates the executed research in
cycles 1–12. Previous reports, source files, and execution receipts remain
available. Statements below distinguish paper proofs, executable checks,
and kernel-checked internal theorems.

## Outcome and exact scope

The four original structural obligations have now been met for an explicit
recursive certificate system and growing infinite families: retain the
original descent target, preserve every arithmetic guard, accommodate
finite valuation resets, and make recursive dependencies decrease without
assuming Collatz. The call relation has an internal, kernel-checked rank
below omega squared. An adaptive parser derives successful recursive tiers
directly from its input on a proved grammar.

The ordinal accounting is now exact. The full call abstraction that
allows arbitrary positive setup resets has intrinsic height omega
squared. Restricting setup to the quantitative bound y<=n², which actual
phases satisfy, gives exact natural-valued ranks and intrinsic height
omega. Both abstract rank equalities and minimality theorems are kernel
checked. The larger height comes from permitting arbitrary resets at a
fixed input; it is not a necessity theorem for the concrete selector or
for Collatz.

**Universal coverage remains unproved.** A selector that always returns a
certificate or a gap is total, but it does not establish that every input
gets a certificate. The frozen hierarchy is strictly incomplete at every
fixed finite level. The adaptive grammar covers classes requiring
arbitrarily high levels, while an explicit reset family remains outside
that grammar. These distinctions are part of the results, not omitted
premises.

The newest arithmetic extension allows an alternating tail immediately
after a maximal even connector. Its complete recognition bound remains
K<39B, where B is the original input's bit length, and the full earlier
public selector is retained as fallback. Arbitrary preliminary expanding
phases yield whole new classes with exact frozen tier m+1. A named
strict-gain subset has natural density approximately 9.27940813569e-8.
An infinite raw reset obstruction now explicitly requires a further
connector whose endpoint still exceeds the original target. Universal
coverage and a density for the entire selector remain unproved.

The internal phase theorem now includes original-target clipping. Lean
constructs the least crossing of any positive retained target N<=n when
the actual maximal phase crosses it, and otherwise keeps the full phase.
The selected endpoint remains positive and below n², with the full
maximality guards retained. For N=n, its setup edge decreases the
verified natural call rank. An independent executable clipping formula
uses integer division and bit length. Identifying that implementation
with the internal definitions remains a separate refinement obligation.
[Direct post-connector tails](collatz_ordinal/connector_tails/REPORT.md)
[Internal clipping theorem](collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md)

## 1. Conventions and the four obligations

We use the shortcut map

\[
C(n)=\begin{cases}n/2&n\text{ even},\\(3n+1)/2&n\text{ odd}.\end{cases}
\]

Executions stop at 1. A first-descent certificate for n>1 supplies a
positive finite number of actual steps reaching an integer below n.
Unrestricted affine word identities are used with the explicit convention
that an earlier visit to 1 has already supplied descent. Universal
first descent would imply universal termination by strong induction on n.
No argument below assumes universal first descent.

| Obligation | Established contract | Remaining global question |
|---|---|---|
| Original target | A recursive drain retains its initial n; it may compose several locally descending sources before closing n | Does a suitable source chain exist for every input? |
| Guards | Residues, least eligible inputs, lower bounds, actual parity words, and maximal-phase endpoint bits are retained and independently checked | Complete formal refinement of the executable record format |
| Resets | A new finite phase size or valuation may be arbitrarily large when a higher rank component decreases | Coverage through arbitrary sequences of unresolved resets |
| Dependencies | Source lookup decreases a tier; continuing drains decrease their integer checkpoint; grammar parsing consumes a proved finite budget | A universally successful input-derived tier or another coverage theorem |

The mechanism succeeds because these are separate obligations. A smaller
source endpoint is sufficient for the local drain counter, while the
original target is a distinct condition that must still be checked.

## 2. The guarded recursive selector hierarchy

### The base is fixed

S_0 is the unchanged cycle-3 structural selector with its bounded fallback
disabled. It includes the earlier elementary and pumped families, two
actual-phase pullbacks, 58 proper suffix certificates from the 27-source
word, and one actual maximal phase followed by a lookup in a finite direct
source grammar. Every hierarchy comparison in this report uses exactly
that base. Adding the new direct families to S_0 would change the
comparison and invalidate the stated meaning of minimum tier.

For r>0, S_r first inherits any S_(r-1) certificate for n. Otherwise it
computes the actual maximal odd run and subsequent maximal even run in
closed arithmetic. The resulting checkpoint may be larger than n. A drain
then repeatedly asks the lower selector S_(r-1) for a source at its current
checkpoint y, keeping n unchanged.

A supplied finite source word is replayed only for its known finite
length, and is clipped at its first visit below n. If it ends at z with
n<=z<y, the drain continues. If the source selector reports a gap, the
drain reports a gap. No loop searches indefinitely for an assumed descent.
[Implementation and proof](collatz_ordinal/repeated_transfer/RESULTS.md)

### Why each tier is independently total

The typed call ranks are

\[
\rho(R(r,n))=\omega(2r+1)+n,
\qquad
\rho(D(r,N,y))=\omega(2r)+y.
\]

All ranks are below omega squared. Inheritance lowers the tier; setup
lowers the ordinal stage even if the new finite y is arbitrarily large;
a source lookup lowers the tier; a continuing drain lowers its current
integer. These are ranks of recursive dependencies. Returning from a
function is not required to lower the same displayed rank.

For a fixed tier and initial drain value y_0>=n, a direct finite bound is
y_0-n+1 source calls before success or a gap. The ordinal formulation
organizes both levels of dependence without requiring a uniform bound on
the setup reset. A stack implementation avoids using the host language's
recursion limit as a mathematical bound.

### The hierarchy is strictly incomplete at every fixed level

Let A_r be the accepted input set of S_r. The selector functions themselves
are total. The accepted sets satisfy A_r subset A_(r+1).

Cycle 4 constructed entire guarded classes with exact minimum tier t+1
for every finite t, using

\[
(110)^t1^h0(10)^{2h},\qquad h\ge\max(59,t).
\]

Thus every fixed finite tier misses inputs that a later tier certifies.
Cycle 6 substantially broadens the separating classes below.

There is also relative completeness: if n has a supplied T-step witness
to first descent, S_T accepts n. The proof inducts on a known finite
witness and uses clipping to avoid skipping an earlier crossing of the
original target. Consequently the union of all A_r equals the set of
inputs with first descent. This equality supplies no terminating search
for a successful tier on an arbitrary input, and that union has not been
proved to contain every integer greater than one.

## 3. Exact guards survive recursive transport

A parity word of length k has a unique cylinder modulo 2^k and an affine
action

\[
F(n)=\frac{3^s n+b}{2^k}.
\]

An accepted certificate also carries a lower bound and its least eligible
representative. It must prove strict descent there with a contracting
slope. Monotonicity then proves descent on the entire guarded class.

For a prefix with action (An+b)/2^k, pulling back a source condition
x congruent to c modulo 2^d gives

\[
n\equiv A^{-1}(2^kc-b)\pmod{2^{k+d}},
\]

and a source lower bound x>=u gives

\[
n\ge\left\lceil\frac{2^ku-b}{A}\right\rceil.
\]

The compiler intersects these guards exactly. A public witness checker
also verifies that the supplied source actually comes from the claimed
lower-level selector; arithmetic validity alone does not establish
membership in that specific hierarchy.

Preserving a word's k parity tests and preserving the parity at its
endpoint are different requirements. Exact maximality of an even run
needs the additional endpoint bit. A regression example uses n=3: a
depth-five class can preserve the clipped descent word while allowing the
full maximal phase to change at another class member; depth six preserves
the required phase. This is why recursive class lifting retains the full
phase's endpoint precision even when the returned word is clipped earlier.
[Guard compiler](collatz_ordinal/recursive_dependencies/REPORT.md)

## 4. Arbitrary expanding phase lists and the sharp threshold

For a finite list a=(a_1,...,a_t), with a_i>=2, put

\[
A=\sum_i a_i,\qquad
\Lambda=\frac{3^A}{2^{A+t}},\qquad
W_{\mathbf a,h}=\left(\prod_i1^{a_i}0\right)1^h0(10)^{2h}.
\]

The sharpened parameter conditions are

\[
\boxed{h\ge3,\qquad 3^{A+3h}<2^{A+t+5h}.}
\]

Every positive input in the word's exact cylinder has descent below its
original value and has exact minimum frozen-hierarchy tier t+1. The
returned hierarchy certificate is a prefix of the displayed word.

### Original-target closure

A phase P_a=1^a0 acts as

\[
F_a(x)=\lambda_a x+\lambda_a-\tfrac12,
\qquad\lambda_a=3^a/2^{a+1}>1.
\]

Although different phases have different fixed-point shifts, the common
bound

\[
F_a(x)+5\le\lambda_a(x+5)
\]

holds for every a>=2. Thus the checkpoint x before the final h phase
satisfies x+5<=Lambda(n+5).

The terminal tail begins at u=1+4^(2h)b with b>=1. Its guarded source
10 transforms (r,b) into (r-1,3b). The finite r counter decreases while b
can grow. The complete endpoint is

\[
z=\tfrac12(27/32)^h(x+1)+1-\tfrac32(3/4)^{2h}.
\]

The exact amplitude inequality gives z<(n+7)/2<=n. Every family input is
at least seven, as its initial parity guards show. This proves descent
below the retained n, not merely below the enlarged checkpoint u.

### Why three suffices, and two does not

The complete frozen-bank audit gives 58 suffix words, 36 beginning odd.
Every odd-starting bank word ends in 00; no bank word contains 10101010.
Every new family word avoids 00 and contains that alternating block.
Neither word can therefore be a prefix of the other. Since intersecting
parity cylinders must have prefix-compatible words, their entire
cylinders are disjoint. This argument also excludes bank words longer
than a new short family word.

The other base patterns are excluded by the actual next odd-run length
and even-run length. At a terminal h>=3 phase, one following 10 source
still has expanding composite slope 3^(h+1)/2^(h+3)>1. The pumped seed's
small edge case h=5 is separated by the prefixes 1111101011 and 1111101010.
These exclusions cover the whole unchanged S_0 grammar.

At h=2 the family instead has prefix 11010, an existing base certificate
with endpoint (27n+23)/32<n for the eligible inputs. The entire h=2
terminal class is already accepted at level zero. Thus three is sharp
for this exact minimum-tier statement.

The induction on t now has both parts: lower tiers cannot start the
necessary source drain, while tier t+1 obtains a suffix certificate.
If that suffix has not yet crossed the parent's original target, a proper
remaining tail checkpoint is still 1 modulo 4 and supports another known
10 source. The proved final endpoint ensures success within the finite
tail. [Full theorem and base exclusion](collatz_ordinal/sharpened_families/RESULTS.md)

## 5. Adaptive selection without searching levels

For an admitted input, the terminal guard and amplitude inequality imply

\[
n+5>2\cdot9^h,\qquad t<2h,\qquad
A+t<6h<2\operatorname{bitlength}(n+5).
\]

The parser initializes the last quantity as a budget from the original
input. It computes each actual phase by valuation and closed arithmetic,
checks its one-even-step guard, and consumes a_i+1 budget units. Every
continuing edge decreases the remaining natural budget by at least three.
The first subsequent odd run of length one delimits the final phase.
Every admitted input is found within the proved budget; other inputs
return explicit gaps.

The successful level t+1 is strictly below bitlength(n) on this grammar.
The public selector tries the parser and otherwise returns the unchanged
S_3 result. Its accepted set is exactly A_3 union G, where G is the
sharpened grammar. It preserves all earlier adaptive successes and accepts
explicit classes requiring arbitrarily high original tiers. This does not
assert that it contains every higher tier's whole accepted set.

The same families have acyclic compressed programs with phase,
composition, and repetition nodes. Every dependency points to an earlier
node. Exact affine summaries and odd-multiplier divisibility prove all
intermediate guards without expanding the full parity word. Six nodes
can represent a checked 6,401-step example. The large exact integers still
carry their ordinary bit cost; structural compression does not imply
constant-cost checking. [Parser, compiler, and density proof](collatz_ordinal/sharpened_dependencies/REPORT.md)

## 6. Coverage accounting and finite evidence

The least sharpened-grammar input outside A_3 is

\[
23{,}379{,}963,
\qquad \mathbf a=(2,2,2,2),\quad h=3.
\]

Its exact tier is five. The hierarchy reaches 19,995,985 in 24 shortcut
steps; the complete displayed 28-step family word ends at 11,247,742.
Minimality within this grammar follows from enumerating 63 parameter
families with h=3,...,7 and using n+5>2*9^h to exclude all h>=8 from
improving the candidate. This is not the least general S_3 gap; that is
already 703 in the recorded finite audit.

Distinct grammar words are prefix-free. Every omitted word beyond a
length cutoff K has a no-00 prefix of length K. A finite union of such
prefix cylinders has density at most (3/4)^floor(K/2), tending to zero.
This proves existence of the grammar's natural density and justifies the
countable cylinder sum.

Exact ordered-composition counts and rational remainder bounds give

\[
d(G)\approx1.8039133003732842\times10^{-5},
\qquad
d(G\setminus A_3)\approx3.4669615799120780\times10^{-8}.
\]

The latter set consists exactly of classes with t>=3. The gain over the
cycle-5 public selector is a finite exact rational sum, restricted to
3<=h<=58 and t>=3. No density of A_3 itself is assumed. Exact fractions
and outward-rounded enclosures are recorded in the component results.

The earlier hierarchy audit on n=2,...,100000 accepted cumulatively
93,236, 97,326, 98,927, and 99,546 inputs at tiers zero through three.
Its 453 remaining tier-three gaps are finite experimental outcomes, not
a density theorem. The separate integrated S_3 machine replay recorded
10,226 events across 34 schedules, with 30 runs reaching one and four
explicit gaps. [Cycle-4 evidence](CHECKPOINT_CYCLE4.md)

## 6A. General terminal ladders and a logarithmic witness bound

Cycle 7 removes the sufficient amplitude restriction and the choice q=2h.
The new words are

\[
W=\left(\prod_i1^{a_i}0\right)1^h0(10)^q,
\qquad a_i\ge2,\quad h\ge3,\quad q\ge4.
\]

Their affine map is (An+b)/2^k. If D=2^k-A>0, its exact cutoff is

\[
L=\max(2,\lfloor b/D\rfloor+1).
\]

Every eligible member of the exact residue class above this cutoff has
strict descent below its original input. This is the maximal descending
tail of that class; a noncontracting word has no positive descent. The
compressed constructor and an independent flat constructor agree on the
word, residue, cutoff, least member, and affine summary.

### A bound follows from the syntax and actual descent

Let m=t+1 count all expanding phases, including the terminal h phase.
Let s be their odd-step total and ell=s+m their total length. Put
Lambda=3^s/2^(s+m). The positive affine offsets imply that the tail entry
u exceeds Lambda*n. Its guard is u=1+4^q b with b>=1, so the endpoint is
z=1+3^q b. If z<n, then

\[
\Lambda<(4/3)^q,\qquad 3^q<n.
\]

Each phase satisfies lambda_a^3>= (9/8)^(a+1). Thus
(9/8)^ell<(4/3)^(3q). The exact comparison 3^12>2^19 yields, for
B=bitlength(n),

\[
2\ell<15q,\qquad19q<12B,
\qquad\boxed{\ell<5B},\qquad\boxed{k=\ell+2q<6B}.
\]

The phase count also gives t+1<2B. These are bounds on this specified
language, not universal Collatz bounds.

The parser spends a fixed 5B budget on expanding phases. At a possible
tail entry it computes q_max=floor(v_2(u-1)/2), the largest compatible
number of 10 pairs, and tests its exact endpoint against n. The endpoints
decrease with q, so this maximal-tail test is complete for every compatible
shorter tail. A positive tail marks an odd-run-one delimiter, which cannot
be skipped as another permitted preliminary phase. Every continuing
iteration consumes at least three budget units; recognition is total on
all inputs and complete on the admitted language.

### Exact tiers and preservation

The complete frozen-base exclusion uses h>=3, q>=4, and the parity
patterns, so it survives removal of the old multiplier budget. Hereditary
success now follows from the actual final inequality: an endpoint below
the first input is below every expanding-prefix checkpoint. The source
induction retains the original target and proves exact minimum tier t+1
on the entire cutoff class.

Every cycle-6 class is included with q=2h. The new public selector retains
the same S_3 fallback, so its entire accepted set contains the preceding
public accepted set. For this extended language the exact least newly
covered input is

\[
\boxed{305{,}147},\qquad
\mathbf a=(2,2,2),\quad h=4,\quad q=5.
\]

Its expanding checkpoints are 343291, 386203, 434479, and 1099777. The
five known-source endpoints are 824833, 618625, 463969, 347977, and
260983. The first four source endpoints remain above the original
305147; the fifth closes it. The full certificate uses 24 shortcut steps
and has exact tier four. Its maximal tail is only five pairs, so the
previous requirement of eight pairs fails.

Minimality follows from checking 7,582 contracting parameter classes
with q=4,...,11 and excluding all q>=12 by n>3^q>=531441. Independent
composition counts confirm the enumerated classes. The raw language's
least member is 303, already accepted at tier one.
[Independent minimum proof](collatz_ordinal/terminal_ladder_arithmetic/RESULTS.md)

### Density with nested cylinders and cutoff exceptions

For a fixed preliminary list and final h, all longer-tail cylinders are
nested inside the first contracting one. The exact cutoff removes only
finitely many points from that group's cylinder. The union of all such
finite exceptions is not assumed negligible: the uniform no-00 prefix
bound proves its upper natural density is zero.

Counting the resulting disjoint groups gives rigorous rational intervals
around the following scoped quantities:

| Quantity | Natural density, rounded |
|---|---:|
| Entire generalized raw grammar | 0.0004513453034365605 |
| Its accepted portion outside S_3 | 9.069968726582341e-7 |
| Gain over the full cycle-6 public selector | 8.723272568591133e-7 |

The sums use ordered compositions and a proved generating-function tail;
they do not sample positive inputs. No density of S_3 itself is needed.
Density-zero cutoff exceptions are not thereby declared resolved.
[Exact density proof and intervals](collatz_ordinal/terminal_ladders/DENSITY.md)

The raw reset-family complement also survives, with a fresh proof. If
n_j=(2^(6j+2)-13)/9, even the maximal compatible tail after its first two
phases satisfies

\[
z>\frac19(6561/16)^j>\frac49\,64^j>n_j.
\]

This remains an original-target failure even when four or more tail
sources are available. The old failure of q=2h alone would not have
established this result after that restriction was removed.

## 6B. Continuing beyond a failed first tail

Write P_a=1^a0 for a maximal odd run followed by exactly one even step,
and T_q=(10)^q for an alternating contracting tail. A burst consists of
a nonempty list of P_a phases, each a>=2, followed by T_q with q>=1.
Cycle 9 admits at most two bursts and retains the original input n as
the target through both of them. Its public wrapper retains the entire
cycle-7 selector as fallback.

The full word has affine action (3^s n+b)/2^k. It is admitted only if
delta=2^k-3^s>0, with the exact strict cutoff

\[
L=\max(2,\lfloor b/\delta\rfloor+1).
\]

The parity cylinder and cutoff prove class-wide final descent. A fixed
two-burst word can contain lifts that already descend in its first
burst; the parser returns that earlier success. Uniform first-tail
failure is claimed only for the separately proved families below.

### A complete parser with a proved 14B budget

Let ell count all expanding-phase bits, Q all alternating tail pairs,
and B be the bit length of the original input. Each phase multiplier
lambda_a=3^a/2^(a+1) satisfies lambda_a^3>=(9/8)^(a+1).
All affine offsets are positive, so final descent forces the total
multiplier below one. Combining these facts with 3^12>2^19 gives

\[
2\ell<15Q.
\]

At a tail entry u=1+4^q b with b>=1, its endpoint is x=1+3^q b.
The inequalities u<(4/3)^q x and (4/3)^(3q)<3^q<x imply u^3<x^4.
The expanding phases strictly increase the value before that tail.
For two bursts with endpoints x_1 and x_2<n, this yields

\[
3^{3Q}<x_1^3x_2^3<x_2^7<n^7.
\]

Raising to the fourth power and again using 3^12>2^19 gives
19Q<28B. Therefore the entire word length satisfies

\[
2k=2\ell+4Q<19Q<28B,\qquad k<14B.
\]

For one burst the same argument gives k<6B. The implemented recognizer
charges every phase and every tail pair to a finite 14B budget. Every
continuing operation strictly reduces the remaining budget; a failed
parse returns an explicit gap. This termination argument does not
assume that the input has a successful burst decomposition.

Greedy maximal tails preserve completeness for this language. A
nonfinal shorter tail would leave a value congruent to one modulo four,
whose next odd run has length one and cannot start the required next
burst. A final maximal tail only decreases further, preserving a
shorter successful descent and satisfying the same proved word bound.
An even maximal-tail endpoint cannot start another admitted burst.
[Parser proof and independent review](collatz_ordinal/formal_cycle9/PEER_REVIEW_TWO_BURST.md)

### A complete new residue class

The word

\[
P_3T_1P_2P_2P_3T_4
\]

has 24 bits, 15 odd steps, affine offset 42,601,555, strict cutoff 18,
and residue 9,709,639 modulo 2^24. Its least member therefore has

\[
C^{24}(9{,}709{,}639)=8{,}304{,}283<9{,}709{,}639.
\]

The first burst maps n to (81n+73)/64, which exceeds n for every
positive n. Its maximal tail has just one pair. Thus the previous raw
terminal-ladder recognizer always fails on this entire cylinder.
The second group has exact frozen minimum tier three. A separate
base-exclusion and retained-target proof gives exact minimum tier four
for the whole class, so S_3 also fails. Every member is a new public
success, not merely the displayed least member.

This single cylinder has natural density 2^-24. The maximal-tail parser
can return a longer word on some lifts; the uniform 24-bit certificate
remains valid. No claim that 9,709,639 is the globally least new input
is made.

### Uniform new classes and unbounded required second-tail work

For h>=max(3,t), let

\[
V_{t,h}=(110)^t\,1^h0\;10\;110\;(10)^{2h}.
\]

Every member of its guarded cylinder descends below its original input.
Its first maximal tail has exactly one pair and remains above that
input. Put alpha_h=(27/64)(27/32)^h and
alpha=alpha_h(9/8)^t. The exact full endpoint is

\[
z=\alpha(n+5)+1-4\alpha_h-(33/64)(3/4)^{2h}.
\]

The parameter condition gives alpha<1/2, hence
z<(n+7)/2<=n; the guards exclude n<7. A new frozen-base exclusion
and source induction prove exact minimum tier t+1 on the entire class.
The proof checks the h=5 pumped-seed discrepancy at bit 13, where
reusing the earlier terminal-ladder comparison would have been wrong.
For h>=8, even h pairs of the second tail still remain above the
original target. The required second-tail work is therefore unbounded.

The classes with t>=3 and h>=t are all new public successes. They are
prefix-disjoint and have lengths 3t+5h+6, giving exact density

\[
\sum_{t\ge3}\sum_{h\ge t}2^{-(3t+5h+6)}
=\frac1{7905\cdot2^{17}}.
\]

Natural-density existence is justified as well as the formal sum:
every class member exceeds 3^(2h), so at most O((log X)^2) parameter
cylinders contribute below X. Their floor-count errors are o(X), and
the convergent remaining cylinder mass tends to zero. This family
starts with 110 and is disjoint from the preceding 1110 cylinder.
Consequently the lower natural density of all new public successes is
at least

\[
2^{-24}+\frac1{7905\cdot2^{17}}
=\frac{8033}{132623892480}.
\]

This is a rigorous lower bound; existence of a natural density for the
entire two-burst accepted set or its full gain is not asserted.
[Independent arithmetic and density proof](collatz_ordinal/two_burst_arithmetic/RESULTS.md)

### An obstruction that more bursts alone cannot remove

For the earlier reset family n_j=(2^(6j+2)-13)/9, the first maximal
tail remains above the original target for every j. If v_2(3j-1) is
even, its endpoint is even and cannot begin another admitted P_a phase.
This excludes those inputs from every finite pure-burst grammar, not
only from the two-burst parser. In particular it holds for every even j.
For even j the endpoint is (3^(6j)-1)/8 and has exact valuation v_2(j).
An explicit even connector is necessary to continue this language.

This is a raw-language obstruction. Some members, including j=2
(n=1819), are accepted by the S_3 fallback. It is neither a universal
public-gap theorem nor evidence of a divergent Collatz trajectory.

## 6C. Finite burst counts and an input-derived adaptive selector

### The complete bound for any supplied finite count

The two-burst language extends to any fixed positive count R. The
same syntax, exact full-word cutoff, maximal-tail guards, and original
target are retained. Let x_i be successive tail endpoints and suppose
the last endpoint is below n. Each preceding burst start is below its
tail entry, so the earlier tail inequality gives

\[
x_{i-1}^3<x_i^4,\qquad
3^Q<\prod_{i=1}^R x_i
<n^{3((4/3)^R-1)}.
\]

Combining this with 2ell<15Q and 3^12>2^19 yields

\[
\boxed{K<18\big((4/3)^R-1\big)B.}
\]

The implementation computes the rational right side with integers,
uses its floor as a finite parity budget, and checks strictness by
cross multiplication. It never searches for a supposedly successful
R. Greedy recognition remains complete for the stated finite-count
language, and its first successful tail gives the minimum raw burst
count. The earlier public selector is retained as a common fallback.

### A broad subclass with exact counts and a bounded successful tier

Consider R nonempty phase lists. Every phase has run length at least
two, and each list's last run is at least three. Each nonfinal tail
has one 10 pair; the final tail has q>=4 pairs. Impose the full exact
affine cutoff. Write M for the total number of expanding phases.

Every proper burst has multiplier at least 81/64>1, so every proper
tail remains above the original input. A complete frozen-base audit
and induction across preliminary phases and failed single-pair tails
prove, on every admitted class member,

\[
\text{minimum raw bursts}=R,\qquad
\text{minimum frozen tier}=M.
\]

These metadata belong to the proved named subclass. Generic burst
certificates do not carry an unsupported tier claim.

There is also an original-input bound on both quantities. Each extra
phase beyond the R terminal phases contributes a multiplier at least
9/8. Cubing the necessary contraction inequality and using
(81/64)^3>2 and (9/8)^6>2 gives

\[
n>2^{(M+R)/2+1},\qquad
\boxed{M+R\le2B-3.}
\]

Since M>=R, this implies B>=R+2. Consequently the separate adaptive
recognizer with cap R(n)=max(3,B) accepts the entire named subclass.
It uses the same independently finite budget, which grows exponentially
in B. This is not an efficiency claim or a general stopping-time bound.

The adaptive public selector preserves the fixed-three selector and
has a strict gain over it. It is not proved to contain the union of all
generic fixed-R languages: a successful generic word with R>B is not
covered by the named-subclass bound.

### Strictness at every fixed count

Let Q=P_3T_1. For every fixed positive cap r, set
t=max(0,3-r) and q=r+t+2. The full exact-cutoff class for

\[
Q^rP_2^tP_3T_q
\]

contracts, since 81/64<4/3, 9/8<4/3, and 27/16<(4/3)^2.
It has minimum raw burst count r+1 and exact frozen tier r+t+1>=4.
It is therefore outside the public cap-r selector, including the
common cycle-7/S_3 fallback, and inside cap r+1. The adaptive selector
also accepts it by the proved input bound.

Thus the public fixed-cap accepted sets strictly increase at every
finite count, and the adaptive set is not contained in any fixed-cap
set. This does not assert the reverse inclusion for all large caps.

As a concrete new class above cycle 9, phase lists ((2,3),(3),(3))
with final q=4 give

\[
n\equiv10{,}444{,}635\pmod{2^{27}},\qquad n\ge79.
\]

Every member has minimum three bursts and exact frozen tier four.
The least member reaches 10,049,509 after 27 shortcut steps. Two other
placements of the preliminary P_2 give distinct 27-bit classes, with
least members 57,393,223 and 46,435,143. These are certified examples;
no global least-new-input theorem is claimed.
[Independent arithmetic and family proofs](collatz_ordinal/multi_burst_arithmetic/RESULTS.md)

### Exact densities for proved new subsets

Let S be the total odd steps in the expanding phases. There are

\[
\binom{M-1}{R-1}\binom{S-M-R-1}{M-1}
\]

groups with these parameters, provided M>=R and S>=2M+R. Their first
contracting final-tail length is the least q>=4 satisfying

\[
3^{S+R-1+q}<2^{S+M+2R-2+2q}.
\]

Canonical cylinders are disjoint across the phase groups and burst
counts. The uniform no-00 prefix estimate proves natural-density
existence and makes all cutoff exceptions negligible. Exact parameter
sums with rigorously bounded infinite tails give:

| Proved subset | Natural density, approximately | Consequence |
|---|---:|---|
| R=2, M>=4 | 3.1587563046196673e-7 | A stronger lower bound for the cycle-9 gain over the one-burst public selector |
| R=3, M>=4 | 2.8886411399834086e-8 | Strict new fixed-three coverage above cycle 9 |
| All R>=4 | 5.3244501422175414e-10 | Strict adaptive coverage above the fixed-three public selector |

The recorded rational enclosures use S<=256, with explicitly bounded
infinite remainders. These values are densities of the proved subsets,
and hence lower bounds on the corresponding lower natural densities
of public gains. The complete generic accepted sets' densities are
not being asserted. No orbit sampling estimates these numbers.
[Exact counting, tail bounds, and receipts](collatz_ordinal/multi_burst_density/DENSITY.md)

The even-endpoint reset obstruction from Section 6B survives every
finite pure-burst count and the adaptive selector's raw grammar.
Cycle 11 adds a guarded connector, as described in Section 6D.

## 6D. A guarded even connector and exact original-target clipping

### A complete extension with an explicit connector cap

Write P_a=1^a0 for an expanding one-even phase (a>=2), and
T_q=(10)^q for a nonempty alternating tail. The new grammar permits
at most two nonempty expanding-phase lists, each followed by a tail.
After the first tail, it may take a full maximal even connector 0^b,
with 1<=b<=B and B=bitlength(n) for the retained original input n.
It may succeed at that connector's endpoint, or continue from its odd
endpoint into a second expanding list and tail. A missing connector
retains the earlier at-most-two-burst language.

The connector cap is part of the admitted grammar. It is not a theorem
about every Collatz trajectory. The public wrapper retains the entire
cycle-10 adaptive selector as fallback. Generic connector certificates
carry no unsupported minimum-tier annotation.

Let ell count all expanding-phase bits, Q all tail pairs, and b all
connector bits. Positive offsets and final original-target descent give

\[
(9/8)^\ell<(4/3)^{3Q}2^{3b}.
\]

The integer comparisons (9/8)^5>(4/3)^2 and (9/8)^6>2 imply
2ell<15Q+36b. The actual two-tail endpoint inequalities give
19Q<12b+28B. Thus

\[
K=\ell+2Q+b<14B+25b\le39B.
\]

If the connector itself closes the target, the sharper one-tail
calculation gives K<6B+25b<=31B. Greedy recognition is complete for
the stated grammar; every operation consumes the independently supplied
finite budget. Exhaustion or syntax failure returns a gap. It does not
search for an assumed eventual descent.
[Complete parser proof](collatz_ordinal/even_connector/REPORT.md)

### The endpoint bit is distinct from executed length

If the returned word ends at the maximal connector, its K chronological
parity tests do not determine the endpoint's oddness. Its guard therefore
has depth K+1. In affine notation the extra bit enforces

\[
3^s r+\beta\equiv2^K\pmod{2^{K+1}}.
\]

A following expanding phase already supplies that endpoint bit. The
budget counts K executed steps; guard depth is recorded separately.
The full connector cap is transported class-wide by the lower bound
n>=2^(b-1), equivalent to b<=bitlength(n).

For example, 7 has the word 1110100 and reaches 5. The input 135 has
the same seven chronological parity bits but ends at 86, whose next
step is even. A seven-bit class cannot claim the same maximal connector;
the eighth guard bit excludes this mismatch.

### New complete classes and an exact frozen tier theorem

The fixed bridge

\[
A=P_5T_1\,0=111110100,\qquad
A(x)=\frac{729x+697}{512}>x
\]

contains the new even connector. Consider

\[
\left(\prod_{i=1}^tP_{a_i}\right)
A
\left(\prod_{j=1}^uP_{b_j}\right)P_hT_q,
\quad a_i,b_j\ge2,\ h\ge3,\ q\ge4,
\]

with contracting affine slope and its full exact cutoff. Its first
maximal tail ends even above the original input, and its connector
still ends above that input. Every member lies outside the previous
raw pure-burst grammars, regardless of their burst cap.

A fresh frozen-base audit proves the exact minimum hierarchy tier

\[
M=t+u+2.
\]

The earlier no-00 argument does not apply here. The new proof uses the
unique 00 block: a compatible suffix-bank prefix would have to end
there, but every such complete bridge prefix expands, whereas each
bank certificate contracts. The final four alternating pairs exclude
the reverse prefix direction. The pumped source has separated 00
blocks. All other base families and both actual pullbacks are checked
separately. The hierarchy then resolves the first tail, even connector,
and final block while retaining the original target.

When t+u>=2, M>=4 excludes the S_3 fallback too. These are strict
public gains over the entire cycle-10 adaptive selector. Three
depth-27 cylinders already supply explicit examples:

| Preliminary list before A | Preliminary list after A | Residue modulo 2^27 | Exact cutoff | Endpoint after 27 steps at the least member |
|---|---|---:|---:|---:|
| Empty | (2,2) | 77,304,607 | 72 | 74,380,114 |
| (2) | (2) | 112,449,563 | 73 | 108,195,508 |
| (2,2) | Empty | 128,776,443 | 74 | 123,904,729 |

All three have exact frozen tier four and 17 odd steps. Every member
of each cylinder exceeds its displayed cutoff. The parser may retain
a longer maximal final tail; the uniform 27-step certificates remain
valid. No least-new-input theorem is claimed.

The simpler uniform subfamily P_2^t A P_2^u P_h T_(2h), with
h>=t+u+3, contracts for every admitted member and still needs more
than h final tail pairs to close the original target. It gives unbounded
necessary tail work even at a fixed tier.
[Independent arithmetic and complete base audit](collatz_ordinal/even_connector_arithmetic/RESULTS.md)

### Density of the named new subset

Put m=t+u+1 and let S count regular phase odd steps, excluding A.
For S>=2m+1 the exact number of phase groups is

\[
m\binom{S-m-2}{m-1}.
\]

Let q_0 be the least q>=4 for which
3^(S+6+q)<2^(S+m+9+2q). The independent bound q_0<=2S
makes its computation finite. Distinct canonical groups have disjoint
cylinders; longer final tails in one group give nested cylinders.

A new uniform prefix estimate replaces the old no-00 estimate.
A word with at most one overlapping 00 occurrence has a length-k
prefix in a union of cylinders of density at most

\[
\left(1+\frac{\lfloor k/2\rfloor}{3}\right)
(3/4)^{\lfloor k/2\rfloor}.
\]

This tends to zero, proving natural-density existence and controlling
the infinitely many finite-cutoff exceptions. Exact rational sums
through S=256, with explicit infinite-tail bounds, give

\[
D_{\mathrm{all}}\approx7.21449225871633405\times10^{-7},
\qquad
D_{\mathrm{new}}\approx2.66417771982504398\times10^{-8}.
\]

The new subset uses m>=3, hence exact tier m+1>=4. Its density is a
rigorous lower bound for the lower natural density of the full public
gain. The simpler uniform subfamily is already included and must not
be counted again. These values come from exact combinatorial counting,
not trajectory samples.
[Density proof and rational enclosures](collatz_ordinal/even_connector_density/DENSITY.md)

### Residual reset obstructions remain explicit

For even j>=2 in the earlier family
n_j=(2^(6j+2)-13)/9, the first failed tail ends at
E_j=(3^(6j)-1)/8. Its maximal connector has b=v_2(j)<=B=6j-1,
but its odd endpoint Y_j=E_j/2^b still exceeds n_j.

When j is congruent to 6 modulo 8, b=1 and Y_j is congruent to 1
modulo 4. The next odd run has length one, so the required second
expanding phase cannot start. This proves an infinite raw grammar
gap. It does not prove an infinite public gap or a divergent orbit.

There are also actual connectors longer than B. For a>=5, put
k=3^a, b=k-3, and n=2^a(2^k+1)/3^(a+1)-1. This is an integer;
its P_a T_1 tail ends at 2^b, whose full connector reaches 1.
Nevertheless b>B. The new raw grammar rejects it, while an unchanged
older interrupted family certifies it. The admission cap is therefore
genuinely restrictive and the fallback matters.

### Closed clipping without replaying the unused even suffix

For a retained target N>=1 and an even checkpoint x>=N, let b=v_2(x).
The first possible strict crossing index is exactly

\[
j_*=\operatorname{bitlength}(\lfloor x/N\rfloor).
\]

Indeed N2^(j_*-1)<=x<N2^j_*. A crossing exists in this even run
if and only if j_*<=b; the selected endpoint is
x/2^min(j_*,b). Equality with N does not count as descent.
For an odd phase start n>1, put h=v_2(n+1), a=(n+1)/2^h,
and x=3^h a-1 before applying this formula. Odd steps increase,
so they cannot cross any N<=n.

The returned record keeps the original target, full maximal run,
used prefix, endpoint, and full endpoint guard separately. The phase
at 15 ends at 5 and therefore leaves a retained target 4 open.
The phase at 3 has full word 11000 but first descends along 1100;
the complete phase guard still has depth six. General-target records
are pointwise; successful own-input certificates lift to infinite
guarded classes without claiming identical first-crossing indices
for every lift.

An exhaustive local comparison checks 2,098,175 odd-phase/even-run
and retained-target pairs with zero mismatches. This is finite
implementation evidence. The formula has a uniform arithmetic proof,
and the independent internal Lean construction proves the least-crossing
specification and rank consequences. Equivalence of the Python bit-length
implementation with that internal definition is still open.
[Executable clipping specification](collatz_ordinal/phase_clipping/REPORT.md)

## 6E. Direct post-connector tails and longer guarded bridges

### The second expanding list may be empty

The new grammar admits an alternating tail immediately after a positive
maximal even connector. It retains the original target, at most two
tails, the cap b<=B, and the full cycle-11 public fallback.

The complete bound remains K<39B. At the second tail, removing the
expanding list changes v<u_2 to v=u_2. The strict tail inequality
u_2^3<x_2^4 still gives the same v^3<x_2^4 estimate.

This extension exposes a necessary stopped-execution condition. A bare
tail must start above 1. If the connector prefix is v=(A n+c)/d,
the class requires n>=floor((d-c)/A)+1, in addition to its full
descent cutoff and cap. The operational parser returns immediate
success if a connector reaches 1.

Without this guard, input 13,256,071 follows P_3 T_1 0^24 to 1,
then an unrestricted affine word could append T_1000 after execution
has stopped. Its 2030 formal steps exceed 39B=936. The new lower
bound 13,256,072 excludes that input from the longer family, while
the parser retains its valid 30-step connector certificate.
[Full grammar and complete bound](collatz_ordinal/connector_tails/REPORT.md)

### Arbitrary preliminary phases and exact tier m+1

With A=P_5 T_1 0, consider

\[
\left(\prod_{i=1}^{m}P_{a_i}\right)A T_q,
\qquad a_i\ge2,\ q\ge1,
\]

with contracting slope and full affine cutoff. Its connector endpoint
still exceeds the original input and immediately enters a tail. The
exact frozen minimum tier is m+1.

A fresh catalog argument permits q>=1. The marker 11111010010,
consisting of A and one final pair, occurs in none of the 58 frozen
bank words or in any pumped word. A compatible bank prefix would
end at the unique 00 block, but the full prefix through that block
expands. The marker excludes the reverse prefix direction. The
bridge child beginning 10010 has only the short compatible bank
source 100, whose parent composite still expands. All other direct
families and both actual pullbacks are separately checked.

For m>=3 the S_3 fallback fails. The old adaptive raw parser fails
at the even first-tail endpoint; the cycle-11 raw parser fails at
the odd-run-one connector endpoint. These are therefore strict new
whole-class public successes.

The class P_2^3 A T_3 has

\[
n\equiv7{,}571{,}451\pmod{2^{24}},\qquad n\ge17,
\]

and endpoint map

\[
C^{24}(n)=\frac{3^{15}n+40{,}690{,}711}{2^{24}}<n.
\]

Its least member reaches 6,475,573. The greedy parser takes an extra
maximal final pair there and reaches 4,856,680 in 26 steps. Every
positive member exceeds the cutoff. No global minimum-new-input
theorem is claimed.

The uniform P_2^t A T_(t+2) family, t>=3, has length 5t+13,
exact tier t+1, and multiplier (6561/8192)(27/32)^t<1.
It demonstrates unbounded required frozen tiers within the new domain.
[Independent arithmetic and catalog proof](collatz_ordinal/connector_tail_arithmetic/RESULTS.md)

### Exact density of a broad strict-gain subset

Put S=sum a_i. For S>=2m and m>=1, there are
binomial(S-m-1,m-1) preliminary lists. The least contracting q>=1
satisfies 3^(S+6+q)<2^(S+m+9+2q) and has an independent bound
q<=2S+2. Distinct lists yield disjoint canonical cylinders.
Longer tails within one list are nested; differences from its
canonical admitted class are confined to finitely many cutoff exceptions.

When S>L, the first L bits lie in the preliminary list and avoid 00.
Their union has density at most (3/4)^floor(L/2), which tends to
zero. This establishes natural-density existence and controls the
infinite union of finite exceptions. A prefix moment J_3=1/576
and 5q>S+6 yield a rigorous bound on the omitted infinite sum.

For m>=3, exact rational counting through S=256 gives

\[
D_{\mathrm{new}}=
9.27940813569053382473075217894136205\ldots\times10^{-8},
\]

with enclosure width approximately 1.664e-67. This is a subset
density and a lower bound for the lower natural density of the whole
public gain. The P_2-only subdensity 6.73181977403992529e-8 and
the uniform-tail subdensity 1/(31*2^23) are already included.
[Exact counts and enclosures](collatz_ordinal/connector_tail_density/DENSITY.md)

### Unbounded connector lengths within already admitted classes

A separate theorem extends the proved named classes already covered
by cycle 11. Put A_(H,b)=P_H T_1 0^b and H=2b+3. Its multiplier
is (9/8)^(b+2)>1. For

\[
P_2^t A_{2b+3,b}P_2^uP_hT_{2h},
\qquad b\ge1,\quad h\ge t+u+b+2,
\]

uniform shifted arithmetic proves contraction and more than h necessary
final pairs. The exact frozen tier is t+u+2, independent of b.
The final tail implies n>3^(2h), hence b<=B. Connector lengths and
required tail work can therefore be unbounded at a fixed tier.

The source audit now considers every possible stop within the one
contiguous multi-zero block. All such composite prefixes still expand.
This result strengthens analysis of the existing cycle-11 domain;
its uniform-family density is not added to the new direct-tail gain.

### A further infinite residual and the next finite-bound lemma

For the reset family n_j=(2^(6j+2)-13)/9, take j congruent to 6
modulo 32. Its first connector ends at Y=(3^(6j)-1)/16, with
Y congruent to 13 modulo 16. The newly admitted direct tail has
exactly one pair and ends at

\[
X=(3^{6j+1}+13)/64\equiv2\pmod4.
\]

Both X and X/2 exceed n_j. Thus another one-step maximal connector
is needed, and even it does not close the target. This is a proved
infinite raw grammar gap, without an infinite public-gap or divergence
claim.

A separately reviewed next-step lemma supplies a finite bound for R
tails with connectors b_j<=B:

\[
K<18((4/3)^R-1)B+
\sum_{j=1}^{R}\bigl(18(4/3)^j+1\bigr)b_j
\le \bigl[90((4/3)^R-1)+R\bigr]B.
\]

Set b_R=0 for final-tail success; including it allows a terminal
connector. Continued tail entries must remain above one. This is
a paper lemma with two independent reviews, not an implemented
cycle-13 parser or a successful input-derived tail-count theorem.
[Precise handoff](NEXT_CYCLE13_NOTES.md)

## 7. What is actually kernel checked

The formal developments use the pinned Jech companion and Lean 4.36.0.
Their mathematical states, naturals, finite words, functions, and ordinals
are internal to the set universe V, with an explicit SetTheory V
hypothesis. The reported kernel axioms are propext, Classical.choice,
and Quot.sound. The documented upstream bootstrap boundary remains part
of the assumptions. These facts are recorded in each receipt.

Through cycle 12 there are 464 audited public declarations: 378 theorems
and 86 definitions. Cycle 12 adds no Lean declarations; the latest
full formal replay is cycle 11. Important interfaces now include:

- Internal terminating-basin rank and height exactly omega; conditional
  checkpoint transfer; finite arithmetic and affine composition soundness.
- A constructed internal finite parity-word evaluator and coefficient
  graph, with actual guarded execution semantics.
- Fixed-anchor selector drains returning original-target descent or a
  reachable unresolved gap.
- Dyadic progression guard transfer: if m>0, C^k(m)<m, k<=d, and
  n=m+2^d q, then C^k(n)<n. All k prefix parity tests transfer; preserving
  endpoint parity requires the extra bit k<d.
- An actual internal total rank graph on typed resolve/drain invocations
  into omega squared, an internal dependency graph containing all four
  call schemes, and well-foundedness of that graph.
- Normalized internal quotient/remainder, the least eligible member of a
  residue/cutoff class, and equality of that class with its dyadic
  progression. A valid finite certificate checked at that least member
  proves actual nonzero finite descent for every class member.
- The exact affine cutoff: if D=A+delta with delta positive and Dx=An+b,
  then x<n exactly when succ(quotient(delta,b))<=n. This is the internal
  subtraction-free version of floor(b/(D-A))+1.
- Exact intrinsic ranks, pointwise minimality, and intrinsic heights for
  the full arbitrary-reset relation and its quadratic-setup subrelation:
  omega squared for the former, omega for the latter.
- The internal arithmetic implication from positive h,a, n>=2,
  n+1=2^h*a, and 2y+1<=3^h*a to y<n², together with exact first-even
  and reduced-endpoint interfaces. These supplied identities imply an
  actual bounded setup edge and strict decrease of the natural call rank.
- Canonical internal powers-of-two/odd-cofactor factorization, proved
  by independently decreasing halving; actual maximal odd and even
  runs with every parity guard and finite iterate identity; the bound
  0<maximalPhaseEndpoint(n)<n² for positive odd n>1; and a well-founded
  four-scheme call interface whose setups use these actual phases.
- The least positive crossing of any retained positive target N<=n
  within the actual phase, or its full endpoint when no crossing exists;
  no earlier crossing or terminal visit; retained complete phase guards;
  and fullEndpoint<=clippedEndpoint<=firstEven<n². For N=n, a
  four-scheme clipped-reset interface is a well-founded subrelation
  of the bounded call graph and its natural rank strictly decreases.

The full abstract graph permits arbitrary positive setup resets and even unused
drain states. This structural overapproximation strengthens its
independence from arithmetic coverage. It does not identify every
concrete Python transition with an internal edge. The cycle-7 mathematical
certificate predicate now uses normalized residue/cutoff data, but the
Python serialization, compressed compiler, parser, and checker are not
yet refined to it. The least representative is choice-defined using
internal leastness. The canonical factorization likewise selects
internally proved unique witnesses with classical choice. Executable
extraction is not claimed. The actual-phase interface still overapproximates
source and continuation choices and does not formalize Python returns
or certificate selection. Mathematical phase clipping is now formalized;
the concrete bit-length computation, compiler, serialization, and
connector coverage remain separate.
[Cycle-5 guard theorem](collatz_ordinal/formal_cycle5/FORMAL_RESULTS_CYCLE5.md)
[Cycle-6 graph theorem](collatz_ordinal/formal_cycle6/FORMAL_RESULTS_CYCLE6.md)
[Cycle-7 certificate theorem](collatz_ordinal/formal_cycle7/FORMAL_RESULTS_CYCLE7.md)
[Cycle-8 intrinsic ranks](collatz_ordinal/formal_cycle8/FORMAL_RESULTS_CYCLE8.md)
[Cycle-9 conditional phase inclusion](collatz_ordinal/formal_cycle9/FORMAL_RESULTS_CYCLE9.md)
[Cycle-10 actual maximal phases](collatz_ordinal/formal_cycle10/FORMAL_RESULTS_CYCLE10.md)
[Cycle-11 retained-target clipping](collatz_ordinal/formal_cycle11/FORMAL_RESULTS_CYCLE11.md)

## 8. Ordinal interpretation and barriers that remain in force

### The exact cost of permitting arbitrary setup resets

The original formal carrier has positive resolver inputs and positive
drain anchors and currents. Its continuation rule permits every positive
smaller current, without imposing an anchor cutoff. Its setup rule permits
every positive current independently of the resolver's input.

For precisely this unchanged relation, cycle 8 proves the exact intrinsic
rank

\[
\rho_\infty(R(r,n))=\omega r,
\qquad
\rho_\infty(D(r+1,N,y))=\omega r+y.
\]

Level-zero resolvers are leaves. A drain's current countdown supplies its
finite term. A resolver at the next level has setup children of
arbitrarily large finite current, so their successor ranks have supremum
omega*r+omega. That cofinality is why the resolve rank is a limit ordinal.

The formulas equal the internal well-founded rank and are pointwise
minimal among all ordinal-valued strict rankings. Their range is exactly
omega squared, also the successor-rank supremum. Thus omega squared is
the least ordinal target for this entire unbounded-reset abstraction.
The earlier sufficient rank with coefficients 2r and 2r+1 was not sharp.

### Retaining an arithmetic reset bound changes the intrinsic height

Only the setup rule is now restricted by y<=n². The carrier and the
other three dependency schemes remain unchanged. The exact intrinsic
rank becomes an ordinary natural number:

\[
\begin{aligned}
H(R(0,n))&=0,\\
H(R(r,n))&=n^{2^r}+2r-1\quad(r\ge1),\\
H(D(r+1,N,y))&=y^{2^r}+2r\quad(r\ge0).
\end{aligned}
\]

At a resolver the maximal setup y=n² is attained. Above the first drain
level, the source child attains the largest child rank; the first drain
level is simply the finite countdown. These facts prove the successor
equations and pointwise minimality. An explicit longest path repeatedly
takes the maximal setup and the next lower source, then counts down in
the last drain. Every edge on that path decreases H by exactly one.

The rank range and intrinsic height of this bounded relation are exactly
omega. The result is also kernel checked, not merely a numerical bound.
For example H(R(3,2))=261 is an attained dependency-path length in this
bounded abstraction. It is not a Collatz stopping time or a total runtime.

The paper proof generalizes: for any strictly increasing positive setup
cap g, replace n^(2^r) by the r-fold iterate g^r(n). The height remains
omega. The generic-cap theorem and an anchor-clipped comparison have
separate paper and executable evidence; they are not among the formal
cycle-8 rank theorems.

### Why the quadratic cap is relevant to actual phases

Write an active odd input as n+1=2^h a. After the maximal odd run its
value is 3^h a-1. Every checkpoint after at least one subsequent even
step satisfies

\[
y\le\frac{3^h a-1}{2}
<\frac{(n+1)^2}{2}\le n^2\qquad(n\ge3).
\]

This includes a setup clipped during the even run at its first crossing
below the original target. Internal odd steps increase and cannot be
that crossing. The source and continuing-drain edges already match the
ranked schemes. Thus the ordinary arithmetic proof places the actual
logical call dependencies inside the quadratic abstraction.

Cycle 9 kernel-checks the quadratic conclusion from the displayed
closed-phase identities. Cycle 10 derives those identities from
actual internal maximal odd and even runs and proves the full-phase
setup belongs to the bounded call graph. Cycle 11 constructs the least
retained-target crossing within that actual phase and transfers the
same natural rank to its clipped setup interface. Complete Python
transition refinement remains separate from the verified abstract graph
and internal phase/clipping theorems. The executable arithmetic module
checks full and clipped phases and verifies edges symbolically, including
levels too large to materialize their rank integers. Its optional integer
display limit is not selector fuel or a mathematical termination premise.
[Arithmetic inclusion and symbolic ranks](collatz_ordinal/bounded_call_ranks/RESULTS.md)
[Model comparison and exactness proofs](collatz_ordinal/call_height/REPORT.md)

For the stated logical hierarchy semantics, finite heights are unbounded:
the earlier ladder families require more than h source calls and at least
h continuing-drain edges. Together with the natural upper rank, this
gives global logical height omega. This does not describe physical stack
depth in an iterative implementation, and later direct family recognizers
may bypass those hierarchy calls.

These results calibrate the ordinal viewpoint. Large finite phase sizes
do not by themselves require a transfinite intrinsic rank when an
input-dependent reset bound is retained. Conversely the full arbitrary-
reset abstraction really does require omega squared. Neither statement
determines the proof-theoretic strength of universal Collatz termination.
The terminating basin's earlier intrinsic height omega and fixed-selector
natural flattening remain consistent with this distinction.

Several negative results prevent reintroducing a missing premise:

- A common fixed-point shift yields a shared valuation countdown for a
  compatible dictionary of expanding blocks. Distinct centres can reset
  that valuation at equal-valuation cancellation; arbitrary resets occur.
- Every fixed finite feature list of polynomial valuations, together
  with fixed dyadic residue and bit length, admits an increasing actual
  segment on which all these features agree. A rank depending only on
  those features cannot decrease at every shortcut step. This does not
  exclude history-dependent or checkpoint-based ranks.
- The reset family n_j=(2^(6j+2)-13)/9 lies outside the cycle-6
  sharpened and cycle-7 terminal raw grammars for every j>=1, as proved
  in Section 6A. The later connector extensions have the more specific
  residuals in Sections 6D–6E. Some members are accepted by S_3;
  grammar nonmembership is not evidence of divergence.

The earlier proofs and their precise hypotheses are preserved in the
[cycle-3 report](Collatz_Ordinal_Cycle3_Report.md) and component reports.
No claim of priority in the research literature is made.

## 9. Verification, next work, and handoff

| Cycle | New Python test groups | New audited Lean declarations |
|---|---:|---:|
| 1 | 22 | 92 |
| 2 | 22 | 42 |
| 3 | 22 | 21 |
| 4 | 25 | 42 |
| 5 | 13 | 22 |
| 6 | 14 | 40 |
| 7 | 20 | 31 |
| 8 | 12 | 65 |
| 9 | 15 | 15 |
| 10 | 21 | 55 |
| 11 | 29 | 39 |
| 12 | 31 | 0 |
| Total | 246 | 464 |

Every completed cycle records exact commands, execution logs, and
source/result hashes. Formal cycles 1–11 also have their own kernel
and representation audits. The cycle-12 replay passes 31 new Python
groups and three experiment jobs, preserves the recorded cycle-11
Python dependencies, and checks preservation of all 188 recorded
formal artifacts. It does not rerun Lean or add formal declarations.
The last full pinned formal replay, cycle 11, audited 39 new roots.

Reproduction instructions are in [README.md](README.md).
Tests support implementations; parameter-wide claims rely on the
written proofs and, where specified, the Lean kernel.

The next coverage task implements the reviewed finite-R multi-connector
bound and then proves new uniform public gains with a fresh frozen-source
audit. No successful tail-count bound for arbitrary inputs has been
proved. Formal implementation work still includes refinement of closed
clipping and the concrete checker/compiler. Universal coverage or another
independently justified global progress argument remains the principal
missing theorem. [Next-cycle handoff](NEXT_CYCLE13_NOTES.md).

The complete revised priorities and acceptance criteria are in
[the revised plan](Collatz_Ordinal_Revised_Plan.md).
