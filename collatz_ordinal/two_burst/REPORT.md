# Two contracting bursts with a fixed original target

## 1. Result and scope

This cycle extends the partial certificate language beyond its first
contracting alternating tail. If that tail fails to go below the original
input, its odd endpoint may begin a second sequence of expanding phases,
followed by another contracting alternating tail. The original input
remains the comparison target throughout.

The recognizer is independently total. For an input n>1 it reads at most
14 bitlength(n) parity positions, using closed phase and tail identities.
Every successful one-burst word has length less than 6 bitlength(n);
every successful two-burst word has length less than 14 bitlength(n).
These bounds are proved from the syntax and actual original-target
descent, so the finite input budget is complete for the stated language.
It is not an asserted bound for arbitrary Collatz first descents.

The public selector tries this recognizer and then retains the entire
cycle-7 public selector, including its frozen S_3 fallback. All previously
accepted inputs remain accepted. There is a proved strict gain: every
positive input in

\[
n\equiv9,709,639\pmod {2^{24}}
\tag{1}
\]

was outside that previous public selector and now receives a checked
certificate. The least member ends at 8,304,283. The whole class has
exact frozen-hierarchy tier four. We make no claim that 9,709,639 is the
least new input for the full two-burst language.

A separate uniform family supplies arbitrary frozen tiers and unbounded
necessary final-tail work. Conversely, an explicit infinite reset family
still lies outside the raw grammar. No universal coverage or Collatz
termination theorem follows.

## 2. Exact grammar, guards and classes

Use the shortcut map C(n)=n/2 on even inputs and C(n)=(3n+1)/2 on odd
inputs, with terminal state one. Write

\[
P_a=1^a0\quad(a\ge2),\qquad T_q=(10)^q\quad(q\ge1).
\]

A burst is a nonempty list of P_a phases followed by a T_q tail. A
program has one or two bursts. All preceding phase endpoints must be
odd; the following parity bit in the full word enforces that each
displayed phase contains exactly one even step. Its affine identity is

\[
F_a(x)=\frac{3^a x+(3^a-2^a)}{2^{a+1}}
=\lambda_a x+\lambda_a-\tfrac12,
\qquad\lambda_a=3^a/2^{a+1}>1.
\tag{2}
\]

Thus every P_a increases its positive starting value. At a tail entry u,
the q-pair guard is exactly

\[
u=1+4^q b,\quad b\in\mathbb N_{>0};\qquad
x=1+3^q b.
\tag{3}
\]

Each guarded pair decreases its input but keeps it above one. In
particular all these programs are valid prefixes of stopped executions;
none relies on continuing through one.

The final affine summary is independently computed from the acyclic
phase/composition/power program:

\[
F_W(n)=\frac{3^s n+c}{2^K},\quad c>0.
\]

If D=2^K-3^s is nonpositive, no positive n descends. Otherwise the exact
cutoff is

\[
L_W=\max\left(2,\left\lfloor c/D\right\rfloor+1\right).
\tag{4}
\]

`make_family` combines the unique parity cylinder of W with n>=L_W.
The prior compressed checker independently recomputes the affine
summary, residue, least eligible representative and strict inequality.
`check_family` additionally reconstructs the named burst structure.
Thus a contracting multiplier alone is never treated as a descent
certificate, and a tail's local target never replaces the original n.

### A class certificate and an operational first failure are different

The complete word proves descent on its whole cutoff cylinder. Some
members may already descend after the first burst; the parser then
returns the shorter one-burst proof. Suppose the first burst has
summary (A n+b)/d. First-tail failure is automatic when A>=d. When A<d,
it is precisely

\[
n\le\left\lfloor b/(d-A)\right\rfloor.
\tag{5}
\]

`first_failure_condition` records this additional condition. For
example, P_2 T_1 P_2 T_2 is a valid full class, but its first burst is
(27n+23)/32 and fails only for n<=4. Its least class member already
descends after the first burst. No generic two-burst class is mislabeled
as uniformly requiring both bursts.

### Nonfinal tails are forced to be maximal

The largest available alternating tail at u is

\[
q_{\max}=\left\lfloor v_2(u-1)/2\right\rfloor.
\tag{6}
\]

For j<q_max, the endpoint remains 1 modulo 4, so its next odd run has
length one. It cannot begin a new P_a with a>=2. Therefore every
nonfinal tail in this grammar must be maximal. Its endpoint must also
be odd; in that case it is 3 modulo 4 and the next odd run has length
at least two. An even endpoint ends the admitted language.

For the final tail the endpoints in (3) decrease strictly with q.
Replacing any successful final q by q_max preserves descent and gives
another word in the same grammar. This justifies maximal-tail parsing
without losing any admitted input.

## 3. A complete input-derived bound

Let ell be the total number of parity bits in all expanding phases,
Q the sum of the one or two tail-pair counts, K=ell+2Q, and B=bitlength(n).
Let Lambda be the product of all expanding-phase multipliers.

Every phase and tail has a positive affine offset. Consequently an
actual final endpoint below n forces

\[
\Lambda(3/4)^Q<1.
\tag{7}
\]

For each a>=2,

\[
\lambda_a^3=3^{a-2}(9/8)^{a+1}\ge(9/8)^{a+1}.
\]

Multiplication gives (9/8)^ell<=Lambda^3<(4/3)^(3Q). The exact integer
comparison 3^12=531441>524288=2^19 is equivalent to
(9/8)^5>(4/3)^2. Squaring the preceding bound and cubing this comparison
therefore give

\[
2\ell<15Q,\qquad K<19Q/2.
\tag{8}
\]

For a tail as in (3), direct subtraction gives
u<(4/3)^q x. Also (4/3)^(3q)<3^q<x, since 64/27<3 and b>=1. Hence

\[
u^3<(4/3)^{3q}x^3<x^4.
\tag{9}
\]

With one burst, its final x<n and 3^Q<x. Raising to the twelfth power
and using 3^12>2^19 gives 19Q<12B. Equation (8) now yields

\[
\boxed{K<6B}\qquad\text{for one burst.}
\tag{10}
\]

For two bursts, let x_1,x_2 be their tail endpoints, with x_2<n. The
second burst has a nonempty expanding prefix, so x_1<u_2. Equation (9)
then gives x_1^3<x_2^4<n^4. Since 3^(q_i)<x_i for both tails,

\[
3^{3Q}<x_1^3x_2^3<n^7.
\]

Raising this inequality to the fourth power and again using 3^12>2^19
gives 19Q<28B. Thus

\[
\boxed{K<14B}\qquad\text{for two bursts.}
\tag{11}
\]

The proof did not assume x_1>=n. It applies both to genuine two-burst
traces and full class words whose input could have stopped earlier.

## 4. Total and complete recognition

`recognize(n)` stores the original n and the finite budget 14B. At a
current odd checkpoint y it computes a=v_2(y+1), checks a>=2 and that
a+1 fits in the remaining budget, then evaluates the closed endpoint
after a odd steps and one even step. An even result reports the extra
even step as a language gap. Otherwise it consumes a+1 budget units.

If q_max from (6) is zero, another expanding phase may follow. If it is
positive, the parser charges all 2q_max bits before evaluating the
closed tail endpoint. It accepts on strict descent below the retained
n. Otherwise it either begins a second burst at the odd endpoint or
returns an explicit gap. A second failed tail ends recognition.

Every continuation consumes at least three phase bits. Every actual
budget edge strictly decreases the natural number 14B-consumed.
At most floor(14B/3)+1 phase reads occur, including a final failing
read. There is no recursive search over unbounded hierarchy tiers and
no assumption that an unrecognized orbit will eventually reach a
special delimiter.

For completeness, take any admitted word descending at n. Its phases
are forced by actual maximal odd runs. Its nonfinal tail, if any, is
forced to be maximal. Extend its final tail to q_max. That extended
word still descends and is still in the one- or two-burst grammar, so
(10) or (11) bounds its entire length. Every charged prefix therefore
fits the parser's budget. The parser either finds this descent or an
earlier original-target descent. Thus it recognizes every admitted
input. A returned gap means this grammar did not provide a certificate;
it is not evidence of a nonterminating orbit.

The public `select_certificate` returns the checked new certificate or
calls the previous cycle-7 public selector. In particular a raw grammar
gap at 1819 does not erase its earlier S_3 certificate.

## 5. Exact tier and strict gain for a delayed terminal subclass

The generic Family carrier makes no frozen-tier claim. The following
named subclass has an additional proof:

\[
P_3T_1\left(\prod_{i=1}^t P_{a_i}\right)P_hT_q,
\quad a_i\ge2,\quad h\ge3,\quad q\ge4,
\tag{12}
\]

restricted by its full exact cutoff (4). Its first burst is

\[
x=(81n+73)/64>n.
\tag{13}
\]

The following expanding phase forces the first tail to have exactly
one pair. Thus cycle-7 raw recognition fails at that first delimiter
on every member of the class.

For the unchanged hierarchy S_r, the exact minimum successful tier
of (12) is t+2. Here each S_r is a total function; the accepted sets
A_r={n>1:S_r(n) returns a certificate} are the sets being compared.

The frozen S_0 exclusions use the same finite catalog as the cycle-7
terminal theorem. The word has no 00 and contains (10)^4, excluding
every odd suffix-bank cylinder by prefix comparability. Its initial
odd run three, one even step and single 10 pair exclude the direct
odd/even templates and both fixed pullbacks; the attempted one-phase
transfer at the first tail entry still ends at (13). Its initial run
also excludes the pumped seed. In particular S_0 does not bypass this
first failed burst.

At the first tail entry, every inherited S_r uses the existing 10
source, reaching x>n. The remaining word at x is exactly a cycle-7
terminal group with t preliminary phases. Its final endpoint is
below n and hence below x, so the earlier whole-cylinder theorem gives
exact minimum source tier t+1 there. A resolver of tier at most t+1
therefore encounters a lower-tier source gap at x. Tier t+2 obtains
the required source. If that source's first descent is still above
n, its remaining checkpoints lie in the final 10 tail, where the
existing 10 sources continue until the fixed original target closes.
All returned certificates are prefixes of the guarded displayed word.

For a_i=(2,2), h=3 and q=4, (12) has 24 bits, exact residue and least
eligible representative 9,709,639, and endpoint 8,304,283 at that least
representative. Its cutoff lies below the least positive representative,
so all positive members of (1) are accepted. They are outside S_3 and
the old raw grammar, hence outside the previous public selector.
This supplies a rigorous density gain of at least

\[
2^{-24}=1/16,777,216.
\tag{14}
\]

The exact-tier argument was independently checked by the arithmetic
agent; its flat constructor is in `two_burst_arithmetic/arithmetic.py`.
The finite lift tests validate the implementation against the theorem;
the uniform claim does not depend on those tests.

## 6. A uniform family with unbounded necessary tail work

The independent arithmetic module proves the further family

\[
V_{t,h}=P_2^tP_hT_1P_2T_{2h},
\qquad t\ge0,\quad h\ge\max(3,t).
\tag{15}
\]

Its first tail always fails the original target, and its exact minimum
frozen tier is t+1. Let gamma=(3/4)^(2h) and
alpha=(27/64)(27/32)^h. Its endpoint is

\[
z=\alpha(9/8)^t(n+5)+1-4\alpha-(33/64)\gamma.
\tag{16}
\]

Since h>=t, alpha(9/8)^t<1/2. Therefore z<(n+7)/2<=n on all positive
members, which necessarily exceed seven. The complete first burst
is increasing: P_hT_1(x)=A_h(x+1)-1/8 with
A_h=3^(h+1)/2^(h+3)>1. The next P_2 forces its maximal tail length one.

The exact tier proof strips the leading P_2 phases recursively. The
last second-burst P_2 and its first final pair use the existing S_0
source 11010; the remaining pairs use 10. The suffix-bank and pullback
exclusions apply to the whole cylinder. At h=5, the potentially close
pumped-seed pattern is explicitly separated: the family begins
1111101011010, while the seed begins 1111101011011, differing at
position thirteen.

For h>=8, after only h final pairs the coefficient of n is at least
(27/64)(9/8)^h>1 and its offset is positive. The original target is
therefore still open; it closes by 2h pairs. This is unbounded required
work within a proved family, while each actual parser has its separate
finite input-derived budget.

For t=3,h=3 the least family input is 878,598,139. The displayed word
has 30 steps, but this input has seven final pairs available rather
than the six required by (15). The parser legitimately extends the
tail and returns a 32-step certificate ending at 237,757,519.

The classes in (15) with t>=3,h>=t are mutually disjoint and entirely
new relative to the previous public selector. Their exact density is

\[
\sum_{t=3}^{\infty}\sum_{h=t}^{\infty}2^{-(3t+5h+6)}
=\frac1{31\cdot255\cdot2^{17}}.
\tag{17}
\]

Their parity words are prefix-free: t is determined by the initial
run-two phases and h by the next run, which is at least three. Each
word avoids 00. The omitted long-word part is covered by the finite
union of depth-k parity cylinders avoiding 00, whose density is at
most (3/4)^floor(k/2). This tends to zero, proving natural density
equals the cylinder sum, rather than only a formal Kraft sum.

These classes start with P_2, whereas (1) starts with P_3, so (14)
and (17) are disjoint. The total new public coverage has lower density
at least

\[
\frac1{2^{24}}+\frac1{31\cdot255\cdot2^{17}}
=\frac{8033}{132623892480}.
\tag{18}
\]

This is a proved lower bound from a specified subunion. We have not
computed the density of the entire two-burst language or its entire
public gain.

## 7. An infinite raw complement and finite negative controls

For the reset family

\[
n_j=(2^{6j+2}-13)/9,
\]

the first expanding phases are P_2,P_(6j-1). At the first tail entry u,
v_2(u-1)=2+v_2(3j-1). Whenever v_2(3j-1) is even, the maximal tail
ends even and remains above the original n_j. The raw grammar cannot
begin its second burst. In particular every even j is an explicit
obstruction, with one first-tail pair and endpoint

\[
x_1=(3^{6j}-1)/8>n_j,
\]

which is even. This proves an infinite raw complement. It does not
show those inputs are public gaps, since the retained older selector
may cover them. The other valuation parity is left undecided by this
lemma.

At 703, both allowed maximal tails fail, ending successively at 3007
and 14455. At 927 an extra even step ends the language before a first
tail. A fixed scan of every n from 2 through 5000 finds 198 raw
successes, zero genuine two-burst successes and zero new successes
relative to the previous public selector. This small negative control
is compatible with the much larger proved new class (1); no range
scan substitutes for its proof.

## 8. Implementation and verification

`program.py` builds and checks shared phase/power/sequence DAGs using
the unchanged cycle-5 primitives. `parser.py` implements the complete
14B recognizer and previous-selector fallback. `experiments.py`
reproduces the named classes, exact lift checks, maximal-tail extension,
infinite-complement samples, preservation examples and fixed finite scan.
Its output is `results.json`.

Run from the project workspace:

```text
python -m unittest collatz_ordinal.two_burst.test_two_burst
python -m collatz_ordinal.two_burst.experiments
```

The eight test groups compare compressed and flat affine summaries,
replay actual parity, test cylinder lifts and source tiers, reject
changed guards and summaries, distinguish first failure from full-class
soundness, and preserve previous public successes. The independent
arithmetic suite checks the flat constructors and uniform identities.
The formalization agent has reviewed the parser/compiler guard and
budget paths. These are mathematical proofs and independently checked
Python certificates; this cycle does not claim a new Lean theorem for
the two-burst interpreter.
