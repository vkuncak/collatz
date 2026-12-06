# Cycle 4: recursive families and a strict hierarchy at every finite tier

These are general mathematical proofs with exact executable certificate
checks. They are not claimed as new literature or kernel-checked internal
Jech theorems. All arithmetic uses the shortcut map C, positive inputs, and
the stopped convention at 1. Earlier research files are unchanged.

## 1. Main result and its scope

Write S_0 for the **frozen cycle-3 structural selector**. Let S_(r+1) be the
root's repeated-transfer extension: inherit any S_r certificate; otherwise
perform one actual maximal odd/even phase and repeatedly use S_r sources,
keeping the original target, until it is crossed or a source gap appears.
The independent totality proof and source checker are in
`../repeated_transfer/RESULTS.md`.

This module constructs a uniform family

\[
W_{t,h}=(110)^t1^h0(10)^{2h},
\qquad t\ge0,\quad h\ge\max(59,t).
\]

**Strict hierarchy theorem.** Every positive integer in the dyadic cylinder
of W_(t,h) has a checked descent below its original start, is outside S_t,
and is covered by S_(t+1). The successful word returned by S_(t+1) is a
prefix of W_(t,h). In particular its minimum successful tier is exactly t+1.

Thus **every finite tier has uncovered positive inputs**, even among inputs
with an explicit finite descent proof. This is a limitation of this fixed
selector hierarchy, not of arbitrary Collatz proofs or all possible ordinal
rankings. The family itself has an independently total recognizer: it reads
t and h from the input and constructs the certificate without searching
successively through hierarchy tiers.

The four requested contracts hold on the admitted families:

| Contract | Independent justification |
|---|---|
| Retain the original target | A symbolic composite endpoint is strictly below the original n; every use in the hierarchy retains that n |
| Preserve guards | Parity cylinders, actual phase boundaries, source residues, and lower bounds are recomputed and checked |
| Control admitted valuation resets | A setup phase may raise the integer and reset counters; a guarded tail has a proved decreasing counter and an analytic endpoint bound valid for every coefficient |
| Justify recursive dependencies | Tail recursion lowers an input-derived natural parameter; nested source lookup lowers the hierarchy tier, while same-tier draining lowers the current integer |

These results do not say that arbitrary uncontrolled phase switching is
well founded, or that every positive input belongs to the constructed
families. The whole reset-index family remains an open coverage obligation.

## 2. A guarded recursive source rule

For r>=0 and a positive integer b, define

\[
y(r,b)=1+4^r b.
\]

When r>0, this is at least 5 and is 1 mod 4. The established `10` source
certificate applies, and its endpoint is

\[
C^2(y(r,b))=\frac{3y(r,b)+1}{4}
=1+4^{r-1}(3b)=y(r-1,3b).
\]

The recursive dependency is therefore

\[
(r,b)\longmapsto(r-1,3b).
\]

Its rank is r. The increasing coefficient b cannot prevent termination of
this recursion. It makes exactly r known-source calls and ends at
`1+3^r b`. If b is odd, that endpoint is even, so one additional known `0`
step is a finite base case, with endpoint `(1+3^r b)/2`.

This counter is derived from the guard, not supplied as arbitrary orbit
search fuel. For the variant with an even base case, the exact condition is
`v2(y-1)=2r`, so r is read directly from the entry value. For the variant
without that base case, divisibility by 4^r suffices; no upper bound on
`v2(b)` is assumed.

## 3. The first uniform recursive ladder

For every h>=2, consider the word

\[
W_h=1^h0(10)^{2h}.
\]

Every member of its unique dyadic cylinder has an actual initial maximal
odd run of length h followed by exactly one even step. Put

\[
n=2^h a-1,
\qquad
y_0=\frac{3^h a-1}{2}.
\]

The next `10` guard makes y_0 odd, so the initial even-run length really is
one. The complete tail guard is

\[
y_0=1+4^{2h}b,\qquad b\ge1.
\]

Thus the recursive rule from the previous section is applicable for all
2h calls. It gives

\[
z=1+\left(\frac34\right)^{2h}(y_0-1).
\]

Substituting the original n and writing

\[
\alpha_h=\frac12\left(\frac{27}{32}\right)^h<\frac12
\]

gives the exact expression

\[
z=\alpha_h(n+1)+1-\frac32\left(\frac34\right)^{2h}
<\frac{n+3}{2}\le n.
\]

The last inequality uses n>=3, which follows from h>=2. This proves the
original-target descent for every class member, uniformly in h and b.
The affine data used by the checker are

\[
k=5h+1,\quad s=3h,\quad
B=27^h+2\cdot32^h-3\cdot18^h.
\]

The constructor computes the parity residue and checks these data without
running an orbit. In particular b may have arbitrarily large 2-adic
valuation; only the stated divisibility and positivity are needed.

### Unbounded actual work before the target is crossed

This is not just an arbitrarily long certificate whose early prefix already
closes the target. After h known `10` calls,

\[
y_h-n=
\frac{(9^h-2\cdot8^h)a+(4^{h+1}-3^{h+1})}{2\cdot4^h}>0
\qquad(h\ge6).
\]

Indeed `(9/8)^6>2`, and both terms in the numerator are then positive.
Earlier tail checkpoints are larger than y_h. The intervening odd shortcut
steps increase their inputs. Consequently no target crossing has occurred
in the first h tail calls, whereas crossing has occurred by call 2h.

This proves a genuinely unbounded required number of these controlled
source calls. It makes no claim about the number of annotations used by a
different proof policy that groups many arithmetic steps into one source.

## 4. Why these inputs are outside the frozen base selector

For h>=59, every W_h input is a gap of S_0. Here are the complete exclusions,
including S_0's one-phase transfer alternative.

At the original input, its initial h odd steps exclude the even and 1 mod 4
classes and the old pumped family, whose initial odd run has length two.
The first-cycle odd-run family requires at least two following even steps,
whereas W_h has one. The cycle-2 interrupted-odd-run family requires at least
two even steps after its next odd step when h>=3; W_h has one there too.
Both cycle-3 pullback constructors require an initial even run of at least
two for such h, since their e=1 slope tests already fail. These classes
therefore do not apply.

The finite source bank from the 27 certificate has suffix words of length
at most 58. Every odd-starting word in the bank ends in `00`. The original
input begins with at least 59 ones, so no bank word matches it.

After the actual initial phase, y_0 is 1 mod 4 and its first 4h parity bits
alternate `10`. Again no odd-starting bank suffix of length at most 58 can
match, because it ends in `00`; even-starting suffixes fail at their first
bit. The only remaining source considered by S_0 is the known `10` rule.
Its endpoint remains above n by the preceding lower bound. Thus S_0's
one-phase alternative also fails.

By contrast S_1 can keep using the known `10` certificate at each subsequent
checkpoint. It crosses n after strictly more than h and at most 2h calls.
Every intermediate source lower bound is respected because its guard gives
a value at least 5. The repeated-transfer source recursion is independently
total, and this family additionally proves that no gap is encountered.

The reference to the **frozen** S_0 is essential. Adding a direct certificate
for the new family to the base would change this hierarchy comparison.

## 5. Every finite hierarchy tier is strictly extended

Let U=`110`, whose affine map is

\[
F_U(n)=\frac{9n+5}{8},\qquad
F_U^t(n)=\left(\frac98\right)^t(n+5)-5.
\]

Take

\[
W_{t,h}=U^tW_h,
\qquad t\ge0,\quad h\ge\max(59,t).
\]

All t U blocks are actual maximal two-odd/one-even phases: the next block
always begins with an odd bit. They increase their checkpoint, and their
internal odd steps increase it as well. The following W_h setup phase also
increases its checkpoint. Original-target descent is therefore postponed
until the recursive `10` tail.

### 5.1 Uniform original-target endpoint

Put `q=(3/4)^(2h)` and `R=(9/8)^t`. After the complete word, the endpoint is

\[
z=\alpha(n+5)+1-
\left(2\left(\frac32\right)^h+\frac32\right)q,
\]

\[
\alpha=\frac12\left(\frac98\right)^t
\left(\frac{27}{32}\right)^h
\le\frac12\left(\frac{243}{256}\right)^h<\frac12.
\]

The inequality uses t<=h. For t>=1, compatibility begins with `1101`, whose
least positive representative is 11. Hence

\[
z<\frac{n+7}{2}\le n.
\]

For t=0 the sharper W_h formula above gives the conclusion. Thus every
constructed cylinder has a full original-target certificate. Its length is
`3t+5h+1`.

### 5.2 Exclusion from S_0 for t>=1

The initial actual phase is U. The old h=2 source words are `1100` and
`11010`; the two new h=2 pullbacks are `11010` and `1101100`. None matches:
the next block starts either another U followed by an odd bit, or at least
59 consecutive ones. The even and 1 mod 4 sources also fail.

The cycle-2 pumped source has a uniquely determined repetition parameter.
For the present family, that parameter is exactly t: after U^t the value
x starts with at least three odd bits, so `v2(x+5)=2`, and therefore

\[
v_2(n+5)=3t+2.
\]

But that source expects a fixed seed beginning with five ones and then a
zero. Here it encounters at least 59 ones, so it does not apply.

The first 58 bits of `U^t1^h` contain no `00`. The finite suffix bank cannot
match, since every odd-starting member ends in `00` within those 58 bits.
Thus the entire direct source grammar is empty.

The actual U phase leads to a member of `U^(t-1)W_h`. That child's direct
grammar is also empty: use this argument if t>1 and the previous section if
t=1. Hence the one-phase alternative cannot supply a source either. S_0
reports a gap for every W_(t,h) input.

### 5.3 Exact minimum tier by induction

**Failure.** Induct on t. For every r<=t, S_r fails on every W_(t,h) input.
The case r=0 was just proved. At a higher such r, inheritance from S_(r-1)
fails. The initial actual U phase expands to a child in W_(t-1,h). Its
source lookup has tier r-1<=t-1, so it fails by the induction hypothesis.
No continuing source drain is started. All guards and actual phase choices
are the ones specified above.

**Success.** The case t=0 is the W_h theorem for S_1. For t>0, S_(t+1)
performs the initial U phase and invokes S_t at its W_(t-1,h) child. By
induction this source succeeds and returns a prefix of the guarded child
word. Its first descent can only occur in the recursive `10` tail, since
the preceding U blocks and W_h setup increase their checkpoints.

If the returned endpoint is below the parent's original target n, the
parent closes. Otherwise the endpoint must occur **before** the final
`10` block: the full-word endpoint was already proved below n. A proper tail
checkpoint is still 1 mod 4 and at least 5. Therefore the parent obtains
the established `10` source from S_0, inherited by its allowed lower tier,
and continues. The full-word bound guarantees crossing n by the end of the
finite guarded tail. This proves success at tier t+1, with the returned word
a prefix of W_(t,h).

The induction proves both existence of the necessary sources and a smaller
source tier. It does not assume that a recursively requested certificate
will eventually be found. Same-tier continuation independently lowers the
current checkpoint, as in the root's general closure theorem.

### 5.4 Input-derived tier, not an unbounded tier search

For an admitted input, recover

\[
t=\frac{v_2(n+5)-2}{3}.
\]

Check that this is a nonnegative integer, and compute the maximal U-collapse

\[
x=9^t\frac{n+5}{8^t}-5.
\]

Then read `h=v2(x+1)`, check `h>=max(59,t)`, and check the finite tail
cylinder. This is independently total arithmetic on the input. On success
it supplies a valid family certificate and a successful tier t+1 directly.

For each fixed tier r, take t=r and h=max(59,r). The resulting nonempty
dyadic cylinder is missed by S_r and handled by S_(r+1). No fixed finite
tier can therefore establish universal coverage for this hierarchy.
This statement does not exclude an input-dependent tier theorem on a larger
domain, a different selector, or a different global proof method.

## 6. Checked recursive families containing 159 and 1819

There is also a general finite-seed lifting lemma. Suppose a checked source
word is

\[
P(10)^{r_0}0
\]

and its affine endpoint is below n for every n>=m. Suppose the prefix image
Y(n) exceeds 1 for n>=m. For every r>=r_0, the word `P(10)^r 0`, on its
compatible cylinder with retained lower bound m, has endpoint

\[
Z_r(n)=\frac{1+(3/4)^r(Y(n)-1)}{2}
\le Z_{r_0}(n)<n.
\]

The tail guard says `Y(n)=1+4^r b` with b positive odd. Its recursive calls
are exactly the rule from section 2, followed by the even base case. Thus
one finite checked seed gives a whole parameter-uniform family with a proved
decreasing recursion parameter.

The inequality at the base extends to all n>=m as a rational affine
inequality, whether or not n has the base word's parities. Its use for a new
word occurs only after that new word's parity guard has been verified.

### 159

Use

```text
P = 11111011111000
```

with affine prefix `(59049n+64777)/16384`. At 159, the prefix goes through
the actual phases `(h,e)=(5,1)` and `(5,3)` and lands at 577. For every r>=3,
the guarded word `P(10)^r 0` descends below its original start. At r=3,

\[
159\longrightarrow577\longrightarrow433\longrightarrow325
\longrightarrow244\longrightarrow122.
\]

The full affine endpoint at r=3 is

\[
\frac{1594323n+2355187}{2097152}<n\qquad(n\ge159).
\]

The word's prefix residue actually forces n>=159, and the implementation
retains that lower guard explicitly.

### 1819, the second reset input

The independently checked finite seed has prefix

```text
P = 110111111111110100111111011100101010110100101101100001
```

of length 54, with affine map

\[
\frac{50031545098999707n+91432727369926055}{2^{54}}.
\]

At 1819 its image is 5057. The three recursive `10` calls and even base case
give

\[
5057\to3793\to2845\to2134\to1067<1819.
\]

The resulting 61-step source has multiplier 1350851717672992089, offset
3135216383838836893, and denominator 2305843009213693952. Every extension
`P(10)^r 0`, r>=3, is proved by the same uniform lemma, retaining n>=1819.

The prefix has an exact parity guard; its cut can lie inside an odd run.
No false claim is made that every cut is a maximal-phase boundary. The
subsequent `10` and even-source guards are explicit.

These fixed-prefix families have unbounded syntax parameter r, but their
need for calls before crossing the original target can be uniformly bounded.
They are **not** the evidence for unbounded necessary target work; section 3
and the nested-family theorem provide that evidence.

The root's hierarchy already handles 1819 at tier 3 without installing this
seed family in S_0. This optional proof lift does not change the frozen base
used in the strict hierarchy theorem, and does not prove the full reset-index
family below.

## 7. A uniform reduction of the reset-index family, still above target

For

\[
n_j=\frac{2^{6j+2}-13}{9},\qquad j\ge1,
\]

the root's reset theorem gives `C^3(n_j)=2^(6j-1)-1`. Put r=6j-1. The next
r steps are odd and reach `3^r-1`. Since r is odd, the following even run has
exactly one step. Its endpoint is 1 mod 4, so the known `10` rule gives

\[
\frac{3^{6j}-1}{8}.
\]

The exact valuation identity is

\[
v_2(3^{6j}-1)=3+v_2(j).
\]

To prove it, write j=2^u v with v odd. The factorization of `729^v-1` shows
valuation 3: `729-1` has valuation 3 and its v-term geometric sum is odd.
Each subsequent doubling adds exactly one factor of 2, because the added
factor `729^m+1` is 2 mod 8. Thus u additional even steps produce the odd
integer

\[
M_j=\frac{3^{6j}-1}{8\cdot2^{v_2(j)}}.
\]

This yields a uniform guarded prefix of length `6j+5+v2(j)`. For j=1 and 2
the residual integers are 91 and 33215.

The reduction has **not** closed the original target. Indeed
`2^v2(j)<=j<=2^(j-1)` gives

\[
M_j\ge91\frac{729^{j-1}}{j}
\ge91\left(\frac{729}{2}\right)^{j-1}
>\frac{256}{9}64^{j-1}>n_j.
\]

No earlier point in this prefix is below n_j either: the first reset
checkpoint is already above it, the intervening odd run increases, and the
remaining descending pieces have their minimum at M_j. Thus a further
guarded transfer theorem is still required uniformly in j. The proofs for
the optional 1819 ladder use a different parameter r and cannot be
extrapolated to all reset indices j.

## 8. Exact evidence and domain size

Six test groups pass. They check the recursive source guards and rank drops,
exact affine endpoints, invalid original targets and altered lower guards,
input-derived family recognition, the reset-prefix identity through j=30,
and strict hierarchy separation on representative nested families.

The replay records 59 basic family instances and six nested-family instances.
For the least representatives of four W_h cylinders, the unchanged hierarchy
actually made:

| h | Input bit length | S_1 `10` source calls before descent | Used shortcut steps |
|---:|---:|---:|---:|
| 59 | 296 | 81 | 222 |
| 60 | 301 | 83 | 227 |
| 64 | 321 | 88 | 241 |
| 80 | 400 | 111 | 303 |

Each is an S_0 gap and an S_1 success. The numerical observations exercise
the uniform bounds `h < calls <= 2h`; they do not replace their proof.

Nested examples with h=59 and t=0,1,2,3,4 have exact minimum successful tiers
1,2,3,4,5, respectively. An additional t=3,h=64 example also has minimum
tier 4. The returned words were checked to be prefixes of the constructed
family words.

For the three basic families W_h and the two fixed-prefix seed ladders,
different parameters give disjoint cylinders. Different h have different
initial odd-run lengths; different seed-tail lengths first differ where one
word has the even base case and the other starts another `10`; the three
templates have distinct early parity patterns. The countable union also has
a natural density: the tail h>H lies in the all-odd prefix cylinder of depth
H+1, and each seed tail r>R lies in the cylinder with prefix
`P(10)^(R+1)`. The upper densities of these three tail cylinders tend to
zero, so the finite disjoint sums converge to the density of the whole union.
Their combined domain density is exactly

\[
\frac1{1984}+\frac1{3\cdot2^{19}}+\frac1{3\cdot2^{59}}.
\]

This is the size of those families alone, not an addition to earlier
selector densities. The nested family overlaps the W_h subfamily at t=0
and has not been added to that number. For any fixed tier t, already one
W_(t,max(59,t)) cylinder is a nonempty explicit witness to its incomplete
coverage.

## 9. Reproduction and APIs

From the bundle root:

```bash
python -m unittest collatz_ordinal.recursive_families.test_families -v
python -m collatz_ordinal.recursive_families.experiments
```

The constructors are `odd_ladder_family(h)`, `nested_ladder_family(t,h)`, and
`seed_ladder_family(name,r)`. Each returns the existing `FamilyInstance` with
an exact `TransportCertificate`. `check_recursive_family` checks the named
grammar, parameters, retained lower guard, and the independent affine
certificate. `replay_tail` exposes every decreasing recursive dependency;
`replay_family` checks it against the original target.

`recognize_nested_family(n)` reads the relevant tier and parameters directly
from a finite input. `select_family_certificate(n)` recognizes these families
only and returns an explicit gap elsewhere. It does not replace the frozen
cycle-3 base selector. `reset_prefix(j)` implements the separately scoped
uniform reduction to M_j.

The independent compiler in `../recursive_dependencies/` checks the same
class guards by exact pullback through the prefix and compiles the recursive
tail grammar. This provides a second derivation of the guarded class fields,
in addition to the direct parity-word constructor used here.

No proof has been obtained that every positive integer has a finite
successful tier, or that the full reset-index family descends. The new
positive theorem is a genuinely unbounded recursive family with every
target, guard, and dependency explicit; the strict hierarchy theorem makes
the remaining coverage question sharper rather than hiding it.
