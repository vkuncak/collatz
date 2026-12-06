# Cycle 12: a direct tail after the connector, and variable connector lengths

## 1. Results and their different scopes

There are two results here.

1. **A new whole-class gain over the Cycle-11 public selector.** After an
   insufficient first tail and its maximal even connector, the second
   expanding-phase list may be empty. The named family

   \[
   D_{\mathbf a,q}=P_{a_1}\cdots P_{a_m}\,A\,T_q,
   \qquad A=P_5T_1\,0=111110100,
   \tag{1}
   \]

   has exact frozen minimum tier **m+1** for every a_i>=2 and q>=1
   whose complete word contracts, with its full exact cutoff. For m>=3,
   every eligible member is outside the entire Cycle-11 public selector.
   The new parser accepts these classes. A fresh finite marker exclusion
   permits q>=1; the older four-final-pairs argument is not being reused
   for the q=2 and q=3 cases.

2. **A stronger theorem for classes already admitted by Cycle 11.** The
   uniform variable bridge

   \[
   P_2^t A_{2b+3,b}P_2^uP_hT_{2h},
   \qquad A_{H,b}=P_HT_1\,0^b,
   \tag{2}
   \]

   has exact tier t+u+2 for b>=1, t,u>=0, h>=t+u+b+2. It has arbitrary
   connector lengths at fixed tiers, and arbitrary necessary final-tail
   work. Its original-input connector cap follows automatically from
   the final-tail guard and descent. Its density is not additional
   Cycle-12 coverage: the old generic Cycle-11 parser already accepts it.

These are partial-family results. They do not establish universal first
descent, universal hierarchy coverage, or the Collatz conjecture.

## 2. Conventions, exact classes, and stopped execution

The shortcut map is C(n)=n/2 for even n and (3n+1)/2 for odd n. Execution
stops at one. The original n remains the descent target throughout.
Write P_a=1^a0, a>=2, for an actual maximal odd run followed by exactly
one even step, and T_q=(10)^q for an alternating tail.

The frozen hierarchy S_r is the unchanged implementation in
`../repeated_transfer/closure.py`. Its base S_0 is the unchanged Cycle-3
selector with bounded trajectory fallback disabled. At a higher level,
the selector first inherits earlier success; otherwise it takes the
actual maximal odd/even phase and requests only lower-level sources.
Successful sources are clipped at the retained original target. Every
continuing source decreases its current checkpoint.

For a complete parity word of K steps and s odd steps, write

\[
F(n)=\frac{3^s n+c}{2^K},\qquad \delta=2^K-3^s.
\]

The independent flat constructor rejects delta<=0. Otherwise it uses
the unique compatible residue modulo 2^K and lower bound

\[
L=\max\left(2,\left\lfloor c/\delta\right\rfloor+1,2^{b-1}\right).
\tag{3}
\]

The last term encodes b<=bitlength(n). For the direct-tail family b=1,
so it is redundant. The following executed odd bit guards maximality
of the internal connector. Thus these classes use depth K, with no
additional terminal endpoint bit. A certificate stopping immediately
at a maximal connector still needs the earlier Cycle-11 depth K+1 rule.

### The generic empty-stage guard

A bare second tail must start above one. If its connector-prefix action
is v=(M n+c_0)/d, the generic grammar therefore retains

\[
n\ge\left\lfloor\frac{d-c_0}{M}\right\rfloor+1.
\tag{4}
\]

This matters: unrestricted formal repetitions of 10 at one would allow
arbitrarily long words after stopped execution has ended and would
invalidate the strict tail-growth premise used in the complete budget.
The separate parser constructor implements (4). In every named class
here the bridge expands, so its endpoint is greater than n>1 and (4)
holds automatically. The independent named flat constructors therefore
need only (3).

A final T_q need not be the maximal alternating tail. Each actual pair
strictly decreases an entry above one. Hence a greedy maximal tail
extends a successful guarded T_q to another successful endpoint, while
retaining the original target. No statement equates every uniform word
length with the parser's maximal-tail word length.

## 3. Direct-tail guards and complete budget

The bridge has the exact action

\[
A(x)=\frac{729x+697}{512}>x.
\tag{5}
\]

Every preliminary P_a expands. The full word in (1) forces its first
tail to have exactly one pair, followed by exactly one additional even
step. The following 10 forces the connector endpoint to be odd and
congruent to one modulo four. If x is the bridge input, the first-tail
endpoint is 2A(x), and the connector endpoint is A(x). Both exceed
x>=n. Thus the first tail and connector do not close the original target.

Let S=sum(a_i). The complete counts are

\[
K=S+m+9+2q,\qquad s=S+6+q.
\tag{6}
\]

Equation (3), with these complete counts and the complete offset,
establishes strict descent. A local-source cutoff is never substituted
for this original-target test.

The existing two-tail complete budget survives an empty second phase
list. Let ell count expanding-phase bits and Q all tail pairs. Positive
offsets and full contraction still imply

\[
2\ell<15Q+36b.
\]

At an entry u=1+4^q d>1 with integer d>=1, its tail endpoint
x=1+3^q d satisfies u^3<x^4 and x>3^q. With first-tail endpoint x_1,
second entry u_2, and final endpoint x_2<n, we have
u_2>=x_1/2^b. The inequality becomes equality at the entry when the
second phase list is empty; the subsequent tail inequality remains
strict. Consequently

\[
3^{3Q}<x_1^3x_2^3<2^{3b}n^7,
\qquad 19Q<12b+28B,
\qquad K<14B+25b\le39B.
\tag{7}
\]

Here B=bitlength(n), and the same exact integer inequalities as in
Cycle 11 give the last two bounds. `replay_direct_tail` independently
checks (7), including all executed tail bits. The new parser has the
same finite original-input budget and preserves the entire old public
fallback.

## 4. Fresh S_0 exclusion for every positive final pair count

### A new marker, not the four-pair argument

Define the length-eleven marker

\[
M=11111010010=A\,T_1.
\]

Every word (1), including q=1, contains M. The fresh catalogue audit
checks all 58 frozen suffix-bank words and establishes:

- All 36 odd-starting bank words end in 00 and have contracting slope.
- None of the 58 bank words contains M.
- No bank word starts with 10010.
- The only bank word of the form 1 followed by at least two zeros is 100.

The independent review in `../cycle12_review/` separately reconstructs
these finite premises. They are facts about the frozen finite catalogue,
not empirical assertions about unexamined Collatz inputs.

Every word (1) has exactly one occurrence of 00, at the end of A. If an
odd bank word were its prefix, the bank word would have to end at that
occurrence. The prefix through A has multiplier

\[
\left(\prod_i\frac{3^{a_i}}{2^{a_i+1}}\right)\frac{729}{512}>1,
\]

contradicting the bank word's contracting slope. Conversely, (1) cannot
prefix a bank word because it contains M. Two parity words applying to
one input must be comparable by prefix. This excludes the entire bank,
class-wide, for arbitrary preliminary lists and every q>=1.

The fixed pumped seed contains five separated multi-zero blocks. Every
pumped word has at least two such blocks, so it cannot prefix (1), which
has only one. The finite window

`(110)^4 SEED_TAIL 0^10`

contains every possible length-eleven window at periodic, seed, and
terminal-zero boundaries of every pumped word. Windows fully inside
the repeated 110 part or a longer final zero run are also represented.
The audit verifies that M is absent. Thus (1) cannot prefix any pumped
word either, for arbitrary pump and appended-zero counts.

For the P2-only specialization an additional audit finds no bank word
extending P2^k A. The maximum odd bank length is 58, so only k=0,...,16
can require checking. This stronger prefix fact is useful validation;
the general proof above uses the marker and handles arbitrary a_i.

### Other direct rules at a preliminary phase

At a preliminary input the actual odd run has length at least two,
the actual even run has length one, and the child has another odd run
of length at least two. The elementary even and one-mod-four rules do
not apply. The plain odd-run family needs more than one even step.
The interrupted family and the pullback to 10 require a following
one-odd-run pattern, which is absent. The pullback to 1100 also fails:
the child starts 111 or 1101, whereas that template starts 1100.

Together with the bank and pump exclusions, this exhausts the finite
direct-source grammar at every preliminary suffix.

### Direct rules and the one-phase alternative at A

At the bridge input the actual odd run has length five and its first
even run has length one. The plain odd-run rule therefore fails. An
interrupted P5 1 0^e pattern would need at least three final zeros to
contract: using two is exactly the expanding bridge (5). The actual
run after the intervening odd step has only two zeros. A pullback to10
with the actual first even-run length one has slope729/256>1, so its
accepted version must use a different guard. The pullback to1100 fails
at the actual one-mod-four child.

After P5 the child begins 10010. Its elementary direct source is10.
Any compatible shorter odd bank word must end at the only00, hence
can only be100. A longer bank word would start10010, excluded by the
fresh finite audit. Pullbacks are unavailable at this one-mod-four
input, and the Cycle-2 direct selector already returns its elementary
10 source. The only possible S_0 one-phase composites are therefore
P5 T1 and P5 T1 0. Their slopes729/256 and729/512 both exceed one,
and their offsets are positive. Neither closes the bridge's original
target.

After a preliminary phase its child has no direct source by the earlier
exclusions, so S_0's one-phase alternative fails there as well. This
exhausts S_0, not merely its most common sources.

## 5. Exact frozen minimum tier

**Theorem.** Every eligible member of (1) has exact frozen minimum tier

\[
\boxed{m+1.}
\tag{8}
\]

For m=0, the preceding argument excludes S_0. At level one the selector
takes the actual P5 phase, obtains the elementary10 source at its child,
then the elementary0 source at the even first-tail endpoint. Both
endpoints remain above the bridge's original input. The resulting odd
checkpoint is one modulo four, so elementary10 sources continue through
the final tail until the original target is crossed. The full exact
cutoff guarantees that this occurs within the supplied q pairs. Thus
the bridge/direct-tail suffix has exact minimum tier one.

For the induction step, remove the first preliminary P_a. Its endpoint
y is greater than n and has the remaining suffix word. That suffix's
full endpoint is below n<y, so y also satisfies the suffix's own exact
descent cutoff. By induction it has exact minimum tier m. At any root
tier r<=m the requested source level r-1 is too low; the root therefore
reports a source gap. Inheritance cannot supply an earlier success
because S_0 has already been excluded and the same argument applies to
all lower root levels.

At tier m+1 the level-m child source is available. Strengthen the
induction statement to say that its returned word is a prefix of the
displayed finite word and that its first descent occurs in the final
alternating tail. This holds in the base case just described. If the
returned endpoint is already below n, retained-target clipping succeeds.
Otherwise it is a proper final-tail pair endpoint with at least one
supplied pair remaining. It is consequently one modulo four, and the
same level-m source lookup inherits the elementary10 certificate.
These sources continue until the original n is crossed. No lower
checkpoint replaces n as the target.

All prefixes before the final tail expand their structural checkpoint;
the bridge's intermediate tail and connector endpoints remain above
their input. At a final-tail odd step the value rises, so a first descent
can only occur at its even step. These facts establish the strengthened
induction statement and exclude a hidden early return outside the
supplied word.

## 6. Strict public gain and a compact cylinder

Every member of (1) is a raw Cycle-11 gap: the first tail and connector
remain above n, and the connector ends at one modulo four. Cycle 11
requires its next burst to begin with an odd run of at least two.

Its preserved adaptive pure-burst fallback also fails: it stops at the
first failed tail's even endpoint. The older terminal-ladder parser
stops at that same first tail, whose pair count is only one. The remaining
public fallback is S_3. By (8), it fails exactly when m>=3. Thus m>=3
gives whole-class strict gain over the entire frozen Cycle-11 public
selector. For m<=2, the raw gap persists but S_3 certifies the input;
those classes are explicitly not counted as new public coverage.

Take m=3, all a_i=2, and q=3. The complete class is

\[
n\equiv7\,571\,451\pmod{2^{24}},\qquad n\ge17,
\]

with word110110110111110100101010 and action

\[
\frac{3^{15}n+40\,690\,711}{2^{24}}<n.
\tag{9}
\]

The least member reaches6,475,573. Its first-tail endpoint is30,699,010
and connector endpoint15,349,505, both above7,571,451. Every class member
has exact minimum tier four, is a Cycle-11 public gap, and is accepted
by the new grammar. The class density is2^-24. No global minimality
claim is made.

For the least member the new maximal-tail parser uses four final pairs,
giving26 executed steps and endpoint4,856,680. The independently valid
uniform24-bit class in (9) uses only three pairs.

## 7. Uniform direct tails, unbounded work, and density

For t>=3 take

\[
W_t=P_2^t A T_{t+2}.
\]

Let nu=9/8 and gamma_t=(3/4)^(t+2). Since
P2(x)+5=nu(x+5), direct composition gives

\[
W_t(n)=1+\gamma_t
 \left[\nu^{t+3}(n+5)-\frac{865}{128}\right].
\tag{10}
\]

Its counts are K=5t+13 and s=3t+8. Its multiplier

\[
\alpha_t=\frac{6561}{8192}\left(\frac{27}{32}\right)^t
\]

is below one half for t>=3: at t=3 this is the exact inequality
3^17<2^27, and each further factor27/32 decreases it. Thus

\[
W_t(n)<\tfrac12(n+5)+1=(n+7)/2\le n
\quad(n\ge7).
\]

The parity guard is much stronger. The input to A has odd run five,
so its value plus five has 2-adic valuation two. Applying the P2 shift
identity backwards yields v2(n+5)=3t+2. Therefore guarded positive
inputs satisfy n>=2^(3t+2)-5>=2043. Every such guarded input descends.
The constructor nevertheless records the complete exact cutoff (3).

For reference, its offset is

\[
c_t=5\cdot3^{3t+8}+2^{5t+13}
      -865\cdot3^{t+2}2^{3t+2}.
\]

The exact stored cutoffs are4 for t=3,4;3 for5<=t<=8; and2 for t>=9.
These ranges can be checked without an unbounded search: for each
fixed x>=2, equation (10) decreases with t>=3, because

\[
W_{t+1}(x)-W_t(x)
=-\frac5{32}\alpha_t(x+5)+\frac{865}{512}\gamma_t<0,
\]

using alpha_t/gamma_t=nu^(t+3)>2. The finite endpoint checks
W3(4)<4, W4(3)>3, W5(3)<3, W8(2)>2, W9(2)<2 give the stated ranges.

Let j=floor((t+3)/3). The prefix ending after only j final pairs has
multiplier

\[
\nu^{t+3}(3/4)^j
=\nu^r(2187/2048)^j>1,
\qquad t+3=3j+r,\quad0\le r<3.
\]

Its affine offset is positive. It therefore remains above the original
input after an unbounded number j of final pairs. This is a proved work
lower bound, not a measured stopping-time trend.

Different t values have their first odd run of length five in different
positions, so the cylinders are disjoint. The exact natural density is

\[
\sum_{t\ge3}2^{-(5t+13)}
=\boxed{\frac1{31\cdot2^{23}}}
\approx3.845460953251008\times10^{-9}.
\tag{11}
\]

To justify natural density for the infinite union, all t>=T words share
the prefix P2^T, whose cylinder density is2^-3T. Finite unions have their
usual cylinder densities, and this common-prefix bound tends to zero.
Finite exact cutoffs do not affect any fixed finite union.

This is a named subunion, not the full new selector density. W3 is a
subclass of the compact class (9), so those two displayed densities
must not simply be added. The separate general direct-tail density
calculation may use arbitrary preliminary lists: for length m>=1 and
sum S>=2m their number is binomial(S-m-1,m-1), with counts (6). Strict
public gain uses m>=3. Longer final-tail parity cylinders nest under
the shortest contracting tail, but exact-cutoff exceptions require the
separate density argument; literal guarded-set inclusion is not assumed.

## 8. Uniform variable-b bridge: an existing-domain theorem

For b>=1 set H=2b+3 and

\[
\mu=\frac{3^{H+1}}{2^{H+b+3}}=\nu^{b+2},
\qquad\epsilon=2^{-b-3}.
\]

The bridge action is

\[
A_{H,b}(x)=\mu(x+1)-\epsilon.
\tag{12}
\]

It expands, and in this sufficient uniform regime mu>=nu^3>5/4.
Consequently

\[
A_{H,b}(x)+5<\mu(x+5).
\tag{13}
\]

The qualification matters: (13) is not asserted for every unrelated
choice of H,b having merely mu>1.

For t,u>=0 and h>=t+u+b+2, define the word (2). Put

\[
\beta=\tfrac12(27/32)^h,\qquad\gamma=(3/4)^{2h}.
\]

The terminal P_hT_(2h) acts on x as
beta(x+1)+1-(3/2)gamma. An independent complete expression is

\[
z=\beta\mu\nu^{t+u}(n+5)+1
 -\beta\left[(4\mu+\epsilon-5)\nu^u+4\right]
 -\tfrac32\gamma.
\tag{14}
\]

Since nu(27/32)=243/256<1 and h>=t+u+b+2,
beta mu nu^(t+u)<1/2. The subtracted corrections in (14) are positive.
Hence z<(n+7)/2<=n for guarded n>=7. All these words start with at least
one genuinely expanding phase and the displayed subsequent guard;
their smallest possible positive input is already greater than seven.

### Maximality, automatic cap, and necessary tail work

The first maximal tail has one pair. Its endpoint has exact 2-adic
valuation b, and the next expanding phase guards the connector endpoint
odd. Equation (12) leaves that endpoint above the bridge's own input
and hence above n.

At the final T_(2h) entry v>1, the guarded endpoint is
1+3^(2h)d for integer d>=1. Therefore

\[
n>z>3^{2h}>2^b.
\tag{15}
\]

This implies b<=bitlength(n) automatically. The flat constructor still
retains2^(b-1) in (3), so the admitted guard remains explicit and can
be compared directly with the frozen generic Cycle-11 constructor.

After only h final pairs, the complete prefix has multiplier

\[
\tfrac12\nu^{t+u+b+2+h}>1,
\]

because the exponent is at least six and nu^6>2. Its offset is positive,
so this prefix remains above n. With fixed t,u,b and increasing h,
arbitrarily many final pairs are necessary at the same exact tier.
With fixed t,u and increasing b, taking h>=t+u+b+2 gives arbitrarily
long connectors at the same tier.

### Fresh base exclusion and exact tier

The word has one contiguous multi-zero block of length b+1. It has b
occurrences of00; the single-occurrence argument must not be reused.
Every prefix ending in00 ends inside that block. Its multiplier is at
least the multiplier at the end of the full bridge, nu^t mu>1. Thus no
contracting odd bank word can be a prefix. Conversely, the final2h tail
contains four pairs, which all bank and pumped words avoid by finite
audit. The pumped word's at least two separated multi-zero blocks also
prevent it from being a prefix.

At preliminary P2 inputs, all the elementary, interrupted, and fixed
pullback exclusions from Section4 apply. At P_H, an interrupted source
ending anywhere inside the actual b+1 zero block would still expand;
an accepted such source needs more zeros and mismatches the guard.
The pullback to10 with the actual first even-run length one has slope
2^b mu>1, and the pullback to1100 mismatches the one-mod-four child.
After P_H, only elementary10 and a pure odd/even bank prefix can be
direct sources; the frozen bank's only latter possibility is100.
Every such composite ends no later than the full connector and still
has multiplier at least mu>1. Thus S_0 fails at the bridge input.

The final P2^u P_hT_(2h) group has exact frozen tier u+1 by the unchanged
Cycle-7 terminal-ladder theorem (h>=3 and2h>=4). At a bridge input, each
source level first inherits10 and then b elementary0 certificates.
They remain above the bridge's original target until the final group.
A source level below u+1 fails there. Source level u+1 succeeds, with
the same retained-target continuation through proper final-tail pair
endpoints used in Section5. Thus the bridge input has exact minimum
tier u+2. Each of the t preliminary P2 phases adds exactly one level.
The result is

\[
\boxed{t+u+2}.
\tag{16}
\]

The b elementary even drains do not add hierarchy levels: they are
successive decreasing checkpoints in the same drain loop. This is why
the exact tier is independent of connector length.

### Exact density, with no new-gain interpretation

Let k=t+u. The counts are

\[
K=3k+3b+5h+7,\qquad s=2k+2b+3h+4.
\tag{17}
\]

There are k+1 splits of k. Distinct (t,u,b,h) have incompatible phase
delimiters: the first expanding odd run of length at least three fixes
H and hence b, and the next such expanding run after the connector
fixes h. Thus these cylinders are disjoint. Summing
b>=1 and h>=k+b+2 gives

\[
D_{\rm all}=\frac{16}{31\cdot255^3},\qquad
D_{k\ge2}=\frac{383}{31\cdot255^3\cdot2^{19}}
          =\frac{383}{269495894016000}.
\tag{18}
\]

The second quantity is the tier-at-least-four portion. It is exactly
256/255 times the old b=1 uniform-subfamily density. The additional
b>1 members are already covered by the generic Cycle-11 selector.

For natural density, (14) gives affine descent cutoff at most seven.
The connector cutoff2^(b-1) is below2^K as well. Therefore each eligible
cylinder's cutoff removes at most one positive representative, giving
a uniform O(1) counting error. By (15), an input <=X can occur only when
h<(log_3 X)/2. There are O((log X)^4) such tuples, so the total counting
error divided by X tends to zero. The remaining series tail tends to
zero by the geometric convergence visible in (17). This proves natural
density rather than merely a formal sum of cylinder measures.

## 9. Verification and remaining boundary

Reproduction commands:

```sh
python3 -m unittest -v collatz_ordinal.connector_tail_arithmetic.test_arithmetic
python3 -m collatz_ordinal.connector_tail_arithmetic.experiments
```

All ten test groups pass. The saved experiment contains:

- 21 general direct-class lift audits, including lower-tier fallback controls.
- 12 uniform W_t lift audits, with t up to20.
- 30 uniform variable-b lift audits, including b=1,2,3,5,8.

The tests compare the independent flat constructors against the separate
compressed constructors, check actual maximal phases/tails/connectors,
replay full original-target endpoints and complete budgets, compare
adjacent frozen hierarchy tiers, and distinguish new public gaps from
already-covered variable-b classes. Tampered lower bounds and malformed
parameter types are rejected. The b=1 variable family agrees exactly
with the frozen Cycle-11 ladder certificates.

The new grammar remains partial. The parser component establishes a
further uniform raw obstruction among the reset inputs
n_j=(2^(6j+2)-13)/9 with j congruent to6 modulo32. Their first admitted
connector ends at Y congruent to13 modulo16, so the newly admitted bare
tail has exactly one pair. Its endpoint

\[
X=(3^{6j+1}+13)/64\equiv2\pmod4
\]

still exceeds the original input. Its next maximal connector has length
one, and even X/2 remains above the original input: the sufficient
inequality3^(6j+3)>2^(6j+9) holds for every j>=2. Thus another connector
and further work would be needed. This is an infinite raw-language
residual, not an infinite public-selector gap theorem.

The marker/tier and variable-b proofs in this component are mathematical
arguments backed by exact executable checks. They are not newly
Lean-refined selector theorems. Earlier formal modules and selector
implementations remain frozen.
