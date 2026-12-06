# Cycle 5: adaptive phase lists with exact successful tiers

These are parameter-uniform arithmetic proofs and executable certificate
checks. No claim of literature novelty, global Collatz coverage, or a
fully kernel-checked ordinal development is made. All earlier files and the
hierarchy's frozen base selector remain unchanged.

## 1. The extension

Use the shortcut map C, with odd action `(3n+1)/2`, even action `n/2`, and
execution stopped at 1. For an arbitrary finite list

\[
\mathbf a=(a_1,\ldots,a_t),\qquad a_i\ge2,
\]

put

\[
A=\sum_i a_i,\quad
\Lambda=\frac{3^A}{2^{A+t}},\quad
W_{\mathbf a,h}=\left(\prod_{i=1}^t1^{a_i}0\right)1^h0(10)^{2h}.
\]

The product denotes chronological word concatenation. The admitted
parameters satisfy

\[
h\ge59,
\qquad
\Lambda\left(\frac{27}{32}\right)^h<1.
\tag{1}
\]

Condition (1) is tested with exact integers:

\[
3^{A+3h}<2^{A+t+5h}.
\tag{2}
\]

**Theorem.** Every positive input in the unique parity cylinder of
W_(a,h) has a descent certificate below its original start. For the frozen
cycle-3 base S_0 and the repeated-transfer hierarchy, its exact minimum
successful tier is t+1. The returned successful word is a prefix of
W_(a,h).

This admits arbitrary finite sequences of odd-run lengths, including
unbounded changes between consecutive lengths. It extends the preceding
cycle's repeated `110` construction. For example the lists `(3)`, `(2,3)`,
`(3,2)`, `(2,5,2)`, `(7,4)`, and `(60,2)` all produce admitted families.
Their guards determine actual maximal phases, not merely formal affine
compositions.

The parameters can be recovered from a finite input with an independently
proved parsing bound. The parser and its independent compressed guard
compiler are implemented in `../adaptive_dependencies/`. A recognition
failure is an explicit family gap. No instruction searches upward through
hierarchy levels until one succeeds.

## 2. A common amplitude bound for all expanding phases

For a>=2, the block P_a=`1^a0` has affine action

\[
F_a(x)=\lambda_a x+\lambda_a-\frac12,
\qquad
\lambda_a=\frac{3^a}{2^{a+1}}>1.
\tag{3}
\]

Its fixed-point shift is

\[
\beta_a=\frac{3^a-2^a}{3^a-2^{a+1}},
\qquad
F_a(x)+\beta_a=\lambda_a(x+\beta_a),
\qquad 1<\beta_a\le5.
\]

More usefully for a variable list, the same shift 5 works for every a:

\[
F_a(x)+5
=\lambda_a(x+5)+\frac92-4\lambda_a
\le\lambda_a(x+5),
\tag{4}
\]

because lambda_a>=9/8. If x is the checkpoint after the entire preliminary
phase list, induction on that finite list gives

\[
x+5\le\Lambda(n+5).
\tag{5}
\]

Every phase in (3) strictly increases a positive checkpoint. Its internal
odd steps increase as well. Thus no preceding original target is crossed
during this preliminary segment.

The exact cylinder guard says each run is followed by a zero and then an
odd bit. Therefore its initial odd run has exactly the listed length and its
following even run has exactly length one. This is also checked by an
independent actual-phase replay in `replay_family`.

## 3. Original-target closure through a decreasing tail counter

After the preliminary phases, the final h-odd/one-even phase gives

\[
u=\frac12\left(\frac32\right)^h(x+1)-\frac12.
\]

The tail's exact parity guard is

\[
u=1+4^{2h}b,\qquad b\ge1.
\tag{6}
\]

Divisibility follows from the `(10)^(2h)` parity word. Positivity follows
because the actual expanding phase starts above 1. In particular all known
`10` source lower bounds hold.

At any tail checkpoint `1+4^r b`, r>0, the established source `10` gives

\[
1+4^r b\longmapsto1+4^{r-1}(3b).
\tag{7}
\]

The recursion parameter r decreases by one, independently of the increasing
coefficient b or its valuation. Starting with r=2h, the exact endpoint is

\[
z=\frac12\left(\frac{27}{32}\right)^h(x+1)
   +1-\frac32\left(\frac34\right)^{2h}.
\tag{8}
\]

Using (5), x+1<=Lambda(n+5)-4, and (1), we obtain

\[
z\le\frac12\Lambda\left(\frac{27}{32}\right)^h(n+5)
   +1-2\left(\frac{27}{32}\right)^h
   -\frac32\left(\frac34\right)^{2h}
<\frac{n+7}{2}\le n.
\tag{9}
\]

The last inequality uses n>=7. If t=0 then h>=59 already forces this. If
t>0 and a_1>=3, the first three odd bits force n>=7. If a_1=2, the actual
one-even phase and odd child give prefix `1101`, whose least positive
representative is 11.

Thus the endpoint is below the **original** n. A local use of (7) need not
yet close that target; the negative control in `results.json` explicitly
checks a source which descends from its own checkpoint but remains above n.
The combined certificate correctly rejects treating that one source as a
completed original-target proof.

The full word has

\[
k=A+t+5h+1,\qquad s=A+3h.
\]

The constructor computes its exact offset, residue, least eligible input,
and composition using the previous affine checker. The original lower bound
2 and target field are retained. No orbit is searched to produce the class.

### A convenient sufficient parameter schedule

Let c(a) be the least positive integer satisfying

\[
\lambda_a(27/32)^{c(a)}<1.
\]

The bounded arithmetic search c<=3a always succeeds, since

\[
\lambda_a(27/32)^{3a}
=\frac12\left(\frac{59049}{65536}\right)^a<1.
\]

Consequently

\[
h\ge\max\left(59,\sum_i c(a_i)\right)
\tag{10}
\]

is sufficient for (1), for every finite list. This is a bound on symbolic
parameters, not raw orbit search. For a=2,3,4,5,6 the costs are 1,4,6,8,11.
In particular repeated `1110` is covered whenever h>=max(59,4t), using

\[
\frac{27}{16}\left(\frac{27}{32}\right)^4
=\frac{14348907}{16777216}<1.
\]

The exact test (2) admits more than this separable sufficient schedule.
For example nineteen `1110` phases are admitted with h=59, although summing
their individual costs gives 76. Twenty such phases with h=59 fail (2).
Eighty `110` phases with h=59 also pass the exact guard, beyond the earlier
cycle's sufficient restriction h>=t.

## 4. Complete exclusion from the frozen base grammar

This section concerns the exact unchanged S_0, including its one-phase
transfer into a finite direct source grammar.

At any preliminary phase or the final h phase, the initial odd run is at
least two and the following even run has length one. The even and 1 mod 4
direct classes fail. The original odd-run family needs a longer even run.
At a preliminary phase, the interrupted odd/even/odd family requires the
next odd run to have length one, while the next run here is at least two.
The pullback to 1 mod 4 likewise requires a child beginning `10`. The
pullback to 3 mod 16 requires a child beginning `1100`; a preliminary child
either has at least three initial ones or begins `1101`. These source
guards cannot match.

At the final h phase, its child instead begins the alternating `10` tail.
Here an interrupted candidate with only one zero after its next odd bit,
or a pullback to 1 mod 4 with an initial even run of length one, would have
the expanding slope `3^(h+1)/2^(h+3)>1`. It cannot be an accepted descent
certificate. Accepted versions therefore require extra zeros at the
respective position, which mismatch the guarded word. The pullback to
3 mod 16 still fails because the final child begins `10`, not `1100`.

The old pumped seed requires a possible initial string of `110` blocks,
then a fixed seed beginning `11111010`. Let q be the number of consecutive
initial a_i=2 runs, including all such runs if the next run is the final
h>=59. The next child starts with at least three odd bits. Hence the old
valuation rule obtains exactly q, because `v2(n+5)=3q+2`. If q=0 there is
no old positive pumped index. If q>0 the expected seed fails: the next run
either differs from five, or has length five and is followed by another
run of length at least two. It cannot have the required subsequent run of
length one. The fixed seed's required pattern is therefore excluded even
when a preliminary run equals five.

Every odd-starting suffix in the finite 27-source bank has length at most
58 and ends in `00`. Our entire guarded word avoids `00` and has length at
least 296. No such suffix can match. Even-starting suffixes fail immediately.

For a preliminary phase, the actual next checkpoint has another suffix
phase-list family of the same type, whose direct grammar was just excluded.
Thus S_0's one-phase alternative fails as well. At the final h phase, the
child is in the guarded `10` ladder. Its only direct source is `10`: the
long alternating tail excludes the suffix bank, and its 1 mod 4 guard
excludes other direct patterns. By the cycle-4 lower bound, after h>=6
such source calls the value still exceeds that phase's original start.
In particular one call is insufficient. Thus the final h phase is also
an S_0 gap.

Every suffix family still satisfies (1), since removing preliminary
phases reduces Lambda and every lambda_a>1. This hereditary guard is needed
for the following induction.

## 5. Exact minimum tier for every admitted phase list

Use induction on the length t of the finite preliminary list. The empty
list is the cycle-4 theorem: the final long phase is an S_0 gap and S_1
closes its target through known `10` sources.

For failure at any r<=t, the case r=0 is Section 4. Inheritance from a
smaller tier fails. The actual first phase increases the checkpoint and
leads to the suffix list of length t-1. The requested source tier is
r-1<=t-1, so induction says that source is a gap. The attempted drain cannot
start. This proves failure at all tiers through t.

For success at t+1, the first phase leads to a suffix-family input certified
at source tier t. Inductively the returned source is a prefix of that
suffix's guarded word, and its first descent occurs at a `10` tail endpoint.
If this endpoint crosses the parent's retained target n, clipping closes
the parent. Otherwise it must occur before the last displayed `10` pair:
the whole word was already proved below n by (9). Such a proper tail
checkpoint is still 1 mod 4 and at least 5. The inherited base source `10`
therefore continues to apply. Bound (9) guarantees crossing n by the end of
the finite tail. The returned word remains a prefix of the family word.

No recursive certificate is assumed to appear. Every source call has a
smaller hierarchy tier, while every continuing drain decreases its current
integer. The arithmetic induction proves coverage along this guarded
family; the independently total hierarchy handles a gap elsewhere.

This exact-tier statement is specific to the frozen base. Installing a
direct adaptive-family certificate in that base would change the hierarchy
comparison. The new recognizer is a separate consumer of the theorem.

## 6. Independent finite parsing bounds

The structure has a delimiter: every preliminary odd run is at least two,
and immediately after the final h phase the next odd run is one. Thus an
admitted input has a unique parsed phase list and final h. A phase is
computed by a valuation and a closed affine formula, with its actual even
run checked to have length one.

For completeness of a bounded recognizer, a bound must come from the
initial input rather than an assumed terminating orbit. The family provides
two such bounds.

From (6), u>=16^h+1. Also

\[
2u+1=(3/2)^h(x+1)<(3/2)^h\Lambda(n+5).
\]

Together with (1), this gives

\[
n+5>2\cdot9^h.
\tag{11}
\]

Since every lambda_a>=9/8, we have Lambda>=(9/8)^t. The exact inequality
`(9/8)^2>32/27` and (1) therefore imply

\[
t<2h.
\tag{12}
\]

For h>=59, (11) also gives n>2^(2h), so at most `bit_length(n)` actual-phase
reads necessarily reach the delimiter of any admitted family. This is a
proved recognition bound on a class; exhausting it on another input is a
gap, not a claim about that input's orbit.

The independent parser uses a bound on consumed prefix **steps**. Put
ell=A+t. The identity

\[
\lambda_a^3=3^{a-2}(9/8)^{a+1}\ge(9/8)^{a+1}
\]

implies

\[
(9/8)^\ell\le\Lambda^3
<(32/27)^{3h}<(9/8)^{6h},
\qquad\ell<6h.
\]

If B=`bit_length(n+5)`, then (11) gives B>=3h+2. Consequently

\[
\ell<2B.
\tag{13}
\]

The parser may safely stop when that initial-input bound is exceeded. It
checks the candidate's exact terminal valuation, budget, and compiled guard
before returning tier t+1. Neither the parser nor this proof searches
arbitrary hierarchy tiers. See `../adaptive_dependencies/REPORT.md` for the
compressed program and exact pullback checker.

## 7. The whole reset-index family is outside this new grammar

This is a precise limitation, not evidence of divergent orbits. Let

\[
n_j=\frac{2^{6j+2}-13}{9},\qquad j\ge1.
\]

Its actual initial phase has a=2 and one even step, giving

\[
F_2(n_j)=2^{6j-1}-1.
\]

Put h=6j-1. Its next actual phase has h odd steps and one even step, giving

\[
u=\frac{3^h-1}{2}\equiv1\pmod4.
\]

Thus the next odd run has length one and the preliminary phase-list grammar
cannot continue. The first phase cannot be a terminal long phase because
its length is only two. The second could only succeed if its tail guard
held, but

\[
v_2(u-1)=v_2\left(\frac{3(9^{3j-1}-1)}2\right)
=2+v_2(3j-1)<24j-4=4h.
\tag{14}
\]

For the valuation identity, factor 9^m-1 for odd m: 9-1 has valuation 3
and the geometric sum is odd. Each doubling of the exponent contributes
exactly one additional factor of 2 because 9^m+1 is 2 mod 8. This proves
`v2(9^m-1)=3+v2(m)`. For the strict inequality in (14), the elementary bound
`v2(3j-1)<=3j-2` gives a left side at most 3j, which is below 24j-4 for j>=1.

Every reset input therefore fails this adaptive family's guard. The
independently total wrapper can still accept some of them through its
inherited S_3 branch; family nonmembership must not be confused with a
wrapper gap. The previous finite S_3 certificates for 27, 1819, and 116507
are unchanged. No uniform proof for all reset indices has been obtained.

## 8. Exact size and its limitations

Distinct phase-list words give disjoint parity cylinders: the first
odd-run-one delimiter uniquely determines the preceding terminal h phase
and its finite preliminary list. None of these words can be a proper prefix
of another one in the grammar.

There is also a natural-density justification for the countable union.
For a length cutoff K, only finitely many grammar words have length at most
K. Every omitted word has its first K parity bits avoiding `00`. The union
of those K-bit cylinders has density at most

\[
\left(\frac34\right)^{\lfloor K/2\rfloor},
\]

since each disjoint pair of bits has only three allowed choices. This bound
tends to zero. Therefore the countable union has a natural density equal
to the sum of its disjoint cylinder densities, rather than merely a formal
sum of weights.

Ignoring the budget (1) gives a useful upper bound. For each preliminary
phase the sum of cylinder weights is

\[
\sum_{a\ge2}2^{-a-1}=\frac14.
\]

Hence the complete admitted adaptive family has density at most

\[
\left(\sum_{t\ge0}4^{-t}\right)
\left(\sum_{h\ge59}2^{-5h-1}\right)
=\frac{128}{93}\,2^{-296}.
\tag{15}
\]

This is a sparse structural extension. Since the exact tier is t+1, the
portion beyond an inherited S_3 branch has t>=3 and density at most

\[
\frac{2}{93}\,2^{-296}.
\tag{16}
\]

These are upper bounds on precisely specified new family domains, not
global density estimates for the hierarchy.

### An exact new subfamily density

Consider only `(1110)^t 1^h0(10)^(2h)` with t>=1 and h>=max(59,4t).
This is disjoint from all cycle-4 constructed families: its first odd run
has length three and its next run has length at least three; the old
three-odd ladder instead immediately enters an odd-run-one tail, while
the old nonempty nested family and the two fixed seed families have different
initial odd-run patterns.

The exact density of this subfamily alone is

\[
D_3=\sum_{t\ge1}\sum_{h\ge\max(59,4t)}2^{-4t-5h-1}
=\frac{1-2^{-56}}{465\,2^{291}}
 +\frac1{31\,2^{332}(2^{24}-1)}.
\tag{17}
\]

The split is t=1,...,14 and t>=15. Numerically,

\[
D_3\approx5.4052814069514751856467497938\times10^{-91}.
\]

The displayed decimal is rounded; `results.json` contains the exact rational
and a 60-significant-digit rounded representation. This density is not added
to any earlier selector's density. Many members, such as t=1, are already
handled by a hierarchy tier inherited by the adaptive wrapper.

## 9. Implemented evidence and reproduction

Six test groups check exact actual phases, independent shortcut replay,
source and original-target guards, altered tier claims, exact budget
boundaries, symbolic cost bounds through a=100, reset obstructions through
j=40 and at j=100,1000, and the disjoint subfamily density formula.

The experiment file records 12 family instances, including 11 audited
minimum-tier comparisons. Selected examples are:

| Preliminary phase list | Final h | Input bits | Exact minimum tier | Used shortcut steps |
|---|---:|---:|---:|---:|
| `(3)` | 59 | 300 | 2 | 230 |
| `(2,3)` | 59 | 302 | 3 | 233 |
| `(3,2)` | 59 | 300 | 3 | 233 |
| `(2,5,2)` | 59 | 307 | 4 | 246 |
| `(5,3,2)` | 59 | 309 | 4 | 249 |
| `(7,4)` | 59 | 309 | 3 | 257 |
| `(60,2)` | 141 | 770 | 3 | 764 |
| `(2,11,3,8)` | 59 | 322 | 5 | 298 |
| `2,3,...,11` | 120 | 676 | 11 | 666 |
| Nineteen copies of 3 | 59 | 371 | 20 | 368 |

For eighty copies of 2 with h=59, the class constructor and full recursive
arithmetic replay are checked, and the theorem gives tier 81; the experiment
does not additionally execute that hierarchy comparison. Every nonempty
example in the table is a gap of the previous cycle's separate family
recognizer. The parameter-uniform claims rest on the proofs above, not on
these finite numerical checks.

From the bundle root:

```bash
python -m unittest collatz_ordinal.adaptive_families.test_families -v
python -m collatz_ordinal.adaptive_families.experiments
```

The canonical constructor is `phase_ladder_family(phase_lengths,h)`.
`repeated_phase_family(a,t,h)` is a convenience wrapper;
`recommended_tail` and `phase_cost` provide a proved sufficient schedule.
`check_adaptive_family` checks the named grammar, exact budget, lower bound,
original target, and claimed minimum tier. `replay_family` independently
checks actual maximal phases and every recursive source. `reset_obstruction`
implements the separately scoped nonmembership theorem.

The adaptive parser and compressed program checker are in the independent
`adaptive_dependencies` module. A successful parse supplies a concrete
finite tier. No theorem yet supplies such a tier for every positive integer,
and the explicit reset-family obstruction shows a substantial structured
complement even for this enlarged grammar.
