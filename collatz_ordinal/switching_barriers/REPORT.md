# Switching between expanding parity blocks: positive theorem and barriers

Research cycle 3 · 6 December 2026.

This report studies a restricted calculus whose moves are compatible,
strictly expanding parity blocks of the shortcut Collatz map, sometimes
collapsed through their maximal consecutive repetitions. A dictionary stop
means no permitted block applies. It need not mean the integer has reached
1. All claims below retain this distinction. The results are mathematical
proofs with exact executable checks; no new Lean-kernel verification is
claimed here.

## 1. Main results

- Arbitrary switching among blocks with a common affine fixed point has a
  single natural rank. Its exact decrease is the number of shortcut steps,
  giving an independently proved finite bound.
- In a prefix-free dictionary, every switch from one exhausted maximal phase
  to a distinct compatible phase is resonant. Merely excluding resonance
  would exclude all such cross-block progress.
- Any two distinct prefix-free expanding blocks admit arbitrarily large,
  explicitly constructed resets: one maximal copy of P can expose exactly
  t maximal copies of Q, for any prescribed t.
- A full vector of local valuations can return to the same value after two
  strictly expanding maximal phases. This defeats every ordinal function of
  that vector alone. A concrete example also preserves bit length and the
  residue modulo 64.
- Arbitrarily long finite switching prefixes are realizable by positive
  integers. They do not provide an infinite positive orbit. A fixed periodic
  switching pattern is still controlled by the valuation of its composite
  block.

These results identify where a switching theorem needs more information than
independent local countdowns. They neither prove nor refute termination for
a general finite dictionary of expanding blocks.

## 2. Definitions and pairwise identity

For an expanding parity word P of length k_P, write

`F_P(n)=(A_P*n+b_P)/d_P`,

where `d_P=2^k_P`, `A_P=3^s_P>d_P`, and `b_P>=0`. Put

`delta_P=A_P-d_P`,  `E_P(n)=delta_P*n+b_P`.

The coefficient delta_P is positive and odd. For n>1, the defect E_P(n) is
positive. The preceding cycle proved that P is compatible exactly when
`d_P|E_P(n)`, and that applying P changes its valuation by

`v2(E_P(F_P(n)))=v2(E_P(n))-k_P`.

Hence its maximal consecutive repetition count is
`floor(v2(E_P(n))/k_P)`.

For two blocks, define the possibly signed nonzero coupling, or zero coupling,

`K_PQ=delta_P*b_Q-delta_Q*b_P`.

The exact integer identity is

`delta_P*E_Q(n)=delta_Q*E_P(n)+K_PQ`.

For nonzero signed integers, v2 means the valuation of the absolute value.
When `K_PQ!=0`, set `c_PQ=v2(K_PQ)`. If `r=v2(E_P(n))!=c_PQ`, the two terms
on the right have unequal valuations, so

`v2(E_Q(n))=min(r,c_PQ)`.

At equality `r=c_PQ`, cancellation can increase the new valuation. Writing
`E_P(n)=2^c_PQ*u` with u odd gives the exact resonance formula

`v2(E_Q(n))=c_PQ+v2(delta_Q*u+K_PQ/2^c_PQ)`.

The final argument of v2 is nonzero for an actual positive input because
E_Q is positive. No uniform upper bound follows from c_PQ alone.

## 3. A positive theorem: common fixed points admit arbitrary switching

The affine fixed point of P is the negative rational

`eta_P=-b_P/delta_P`.

Two blocks share that point exactly when `K_PQ=0`.

**Theorem 1.** Let a nonempty dictionary consist of expanding blocks with one
common fixed point. Fix any reference block R from it. Then

`V(n)=v2(E_R(n))`

is a natural-valued ranking for arbitrary compatible block choices. Applying
block P reduces V by exactly k_P. Consequently the total number of shortcut
steps performed in any dictionary execution is at most V of the starting
integer. No maximal-collapse scheduling assumption is needed.

**Proof.** With K_RP=0, the pairwise identity gives
`delta_R*E_P=delta_P*E_R`. Both delta coefficients are odd, so their defect
valuations agree at every positive input. Apply the known exact update for
E_P, and use this equality before and after the step. The common valuation
therefore drops by k_P. It remains nonnegative, proving the claimed bound.
A maximal collapse through t copies similarly drops V by t*k_P. QED.

The proof applies to every choice sequence and contains no trajectory search.
It also does not say that the dictionary covers every nonterminal integer.

Two exact-bound examples are replayed:

- The words `1`, `11`, and `111` have center -1. Starting at `2^30-1`, a mixed
  schedule of these blocks performs exactly 30 shortcut steps, exhausting
  the common valuation. Its endpoint is `3^30-1`, not 1.
- The words `110`, `110110`, and `110110110` have center -5. Starting at
  `2^36-5`, a mixed schedule performs exactly 36 shortcut steps, ending at
  `3^24-5`, with common valuation zero.

Thus common-center switching is already finite. The unresolved reset
mechanism involves genuinely different centers.

## 4. Prefix-free dictionaries: every maximal switch is resonant

A dictionary is prefix-free when no distinct word is a prefix of another.
The property makes the currently compatible dictionary word unique whenever
one exists. It need not make a word exist for every input.

**Lemma 2.** For distinct prefix-free words P,Q, K_PQ is nonzero and

`c_PQ = length of their common initial parity prefix`

is less than `min(k_P,k_Q)`.

**Proof.** Let c be the first position where the parity words differ. The
parity-residue bijection says their input residues agree modulo `2^c` and
differ modulo `2^(c+1)`. Their fixed-point residues have exactly those same
prefixes, since `delta_P*n+b_P=0` modulo `2^k_P` is the integrality residue
for P, and likewise for Q. Multiplication by the odd deltas preserves the
valuation of the residue difference. The numerator of their difference is
K_PQ, so its valuation is exactly c. Prefix-freeness supplies a differing
position before either word ends. QED.

**Theorem 3.** Suppose a maximal P phase has ended at x and the distinct
prefix-free block Q is compatible there. Then

`v2(E_P(x))=c_PQ`.

Thus every such switch is resonant.

**Proof.** Maximality gives `r=v2(E_P(x))<k_P`. Compatibility with Q gives
`v2(E_Q(x))>=k_Q`. If `r!=c_PQ`, the nonresonant formula would yield
`v2(E_Q(x))=min(r,c_PQ)<=c_PQ<k_Q`, a contradiction. QED.

An exact guard can be retained. At this boundary, write `E_P(x)=2^c*u`.
Q compatibility is equivalent to

`u == -(K_PQ/2^c)*delta_Q^(-1)  (mod 2^(k_Q-c))`.

The inverse exists because delta_Q is odd. Further cancellation determines
how many Q copies are available. This guard is finite and checkable, but
the resulting Q countdown is not uniformly bounded by the phase labels.

A policy that forbids resonance in this prefix-free maximal-phase calculus
would admit **no** switches to a distinct dictionary block. This conclusion
must retain the prefix-free hypothesis: overlapping block words can have
other transition patterns.

## 5. Arbitrarily large resets are constructively realizable

**Theorem 4.** Let P,Q be distinct prefix-free expanding blocks. For every
t>=1 there is an explicitly computable positive integer whose first maximal
P phase consists of one copy and whose next maximal Q phase consists of
exactly t copies.

**Proof.** Take the finite parity word `P Q^t P`. Its unique dyadic residue
has positive lifts; choosing the residue plus its modulus gives an integer
above 1. At the first boundary the orbit starts Q, whose prefix disagrees
with P before either word ends. Therefore P cannot repeat. After the t Q
copies the orbit starts P, so Q cannot repeat. Every recorded copy is valid
by the parity-residue construction. The expanding blocks cannot pass through
1 internally, as already proved in the local valuation theorem. QED.

For a prefix-free dictionary containing P,Q, all other local repetition
counts are zero when P or Q is active. The vector can therefore change from
one active count 1 to one active count t. Its maximum, sum, and sorted
multiset can all increase without bound across a single maximal phase.

There is an exact raw-valuation version. At a phase beginning with P followed
by Q,

`v2(E_P)=k_P+c_PQ`,

and for every other dictionary word R,

`v2(E_R)=c_PR`.

The first identity follows by applying P once and evaluating its defect at
a state starting Q. The second follows because the parity prefixes of P and
R disagree after c_PR symbols. Thus the entire incoming valuation vector is
fixed while the outgoing Q valuation in the constructed family is
`k_Q*t+c_PQ`, which is unbounded.

A small explicit example uses `P=110`, `Q=101`. Their defects are `n+5` and
`n+7`, so `K_PQ=2` and `c_PQ=1`. The maximal P phase

`619 -> 929 -> 1394 -> 697`

takes one copy. Its pair of raw valuations changes from `(4,1)` to `(1,6)`,
and its pair of repetition counts changes from `(1,0)` to `(0,2)`. This is a
concrete regression witness against naive maximum, sum, and multiset ranks.

An unbounded reset by itself could be handled by a decreasing higher
priority. The next obstruction explains why an ordinal function of only the
complete current valuation vector cannot supply that priority here.

## 6. A complete valuation-vector collision inside the restricted calculus

**Theorem 5.** For any prefix-free dictionary with two distinct expanding
words P,Q, a positive input with parity prefix `P Q P Q` has one-copy maximal
P and Q phases. Its complete dictionary valuation vector at the start and
after these two phases is identical.

**Proof.** At both endpoints the future parity sequence begins P Q. The raw
valuation formulas at the end of the preceding section therefore assign
the same value to every dictionary component. The two completed phases are
valid, maximal, and strictly expanding. QED.

Therefore no function of this complete vector alone, into any strict
well-order, can decrease on every maximal-phase transition. This excludes
nonlinear ordinal aggregations as well as max and sum. It does not exclude
a measure using additional history, original targets, or other arithmetic
information.
Adding the current block label alone does not repair this collision: both
endpoints have the same uniquely compatible block P.

For the full dictionary of expanding length-three words, ordered as

`[110,101,011,111]`,

a compact collision is:

| State | Raw valuation vector | Repetition vector | Bit length |
|---:|---|---|---:|
| 4331 | (4,1,0,2) | (1,0,0,0) | 13 |
| 4873 | (1,4,0,1) | (0,1,0,0) | 13 |
| 5483 | (4,1,0,2) | (1,0,0,0) | 13 |

The transitions are one maximal `110` phase and one maximal `101` phase.
The first and last integers are also congruent to 43 modulo 64. Accordingly
this witness defeats every function of that valuation vector supplemented
with bit length and residue modulo 64. It says nothing about an arbitrary
larger modulus or arbitrary additional valuations; the separate general
polynomial-valuation construction addresses a broader arithmetic-template
question with its own witnesses and hypotheses.

## 7. Finite guarded abstraction and its limits

The coupling table gives an exact finite part of a switching abstraction:
block labels, lengths, couplings, resonance exponents, and the required
odd-unit residue for each possible cross-block edge. The unbounded part is
the extra cancellation depth at a resonant guard. It must remain as an
input-sensitive quantity; replacing it with a fixed bounded weight would
lose the phenomenon proved in Theorem 4.

Another useful organization groups blocks by common fixed point. If H is
the maximum valuation of a nonzero coupling between different groups, at
any input **at most one group** can have defect valuation greater than H.
Otherwise the pairwise identity would force that nonzero coupling to have
valuation greater than H. Inside a group, Theorem 1 gives an exact common
countdown. At its low-valuation boundary, resonance can activate a different
group with an unbounded new countdown.

This gives a sound guarded finite-control description, but not a global
well-founded priority on that control graph. The explicit collision already
shows a cycle in the valuation-based abstraction.

For every N, the parity prefix `(P Q)^(N+1)` has a positive lift, realizing
2N alternating maximal one-copy phases. Hence there is no input-independent
constant bound on the number of switches for such a dictionary. This is not
an infinite positive execution. The composite word U=PQ is expanding, and
its own defect valuation decreases by its length after every U copy. Each
individual positive input must eventually leave this fixed periodic
pattern. The compatible infinite 2-adic pattern has the negative fixed point
of U, rather than a positive integer. This is a switched version of the
all-odd refinement obstruction from the original plan.

The remaining possibility is nonperiodic switching. An infinite compatible
execution of any finite expanding dictionary would be an actual divergent
classical Collatz orbit: if lambda is the smallest block slope, then
`lambda>1` and the successive boundary values are at least
`lambda^j*n_0`. The dictionary's bounded word lengths make this exponential
growth in arithmetic time at the block boundaries as well. No such positive
execution is constructed here, and a general exclusion theorem is not
proved. Conversely a hypothetical Collatz cycle would not be captured by a
sequence of strictly expanding boundary moves. Therefore no equivalence
with the entire Collatz conjecture is asserted.

## 8. Review of the separate general polynomial-valuation barrier

The root construction was independently checked in its stronger polynomial
form. For finitely many nonzero integer polynomials f_i with total degree D,
choose one of the D+1 expanding words

`1^h 0^(floor(log2(3^h))-h)`,  `2<=h<=D+2`,

whose rational fixed point eta is not a root of any f_i. Such a choice exists:
these fixed points are distinct because `v2(eta_h+1)=h`, while the total
number of rational roots is at most D.

Writing the chosen block as `(A*n+b)/d`, with delta=A-d, and putting

`J_i=delta^degree(f_i)*f_i(-b/delta)`,

all J_i are nonzero integers. The identity `delta*n=E-b` implies

`delta^degree(f_i)*f_i(n) == J_i (mod E)`.

A sufficiently high valuation of E at both block endpoints therefore fixes
all polynomial valuations to `v2(J_i)`. The construction also preserves any
specified residue modulo `2^r` and chooses the initial integer in a high
interval where both endpoints have the same bit length. The inequalities
for that interval were checked: if `1<A/d<2` and
`X>A*2^M+b`, then choosing the least specified residue n>=X gives
`X<=n<m<2X` when X is the designated power of two.

Necessary precision points are to use signed valuations for possibly
negative J_i, use actual polynomial degrees after trimming leading zero
coefficients, and specify the empty-family maximum convention. The
construction's own congruence ensures its endpoint polynomial values are
nonzero. Its exclusion concerns strict arithmetic one-step ranks based on
those fixed finite features, not arbitrary checkpoint or history-dependent
schemes. Its constructed block need not belong to a previously fixed
restricted dictionary, so it must not be substituted for a proof about
all executions of that dictionary.

## 9. Files, tests, and reproduction

- `dictionary.py`: common-center ranking, coupling geometry, exact resonant
  guards, constructive reset witnesses, and complete-vector collisions.
- `test_dictionary.py`: six passing test groups. Direct shortcut simulations
  independently check the constructed parity prefixes and schedule endpoints.
- `experiments.py`: explicit replay only, with no broad search.
- `results.json`: two exact common-center schedules, five reset examples,
  the complete collision, coupling table, and a 24-phase finite alternation.

Run from the enclosing workspace:

```sh
python3 -m unittest collatz_ordinal.switching_barriers.test_dictionary -v
python3 -m collatz_ordinal.switching_barriers.experiments
```

The next positive target is a target-preserving comparison for switches
between different centers. The common-center theorem settles one genuine
family of arbitrary switches. The prefix-free resonance and reset results
show what any proposed extension has to accommodate rather than discard.

### Implementation audit of the polynomial construction

After completing this module, the separate `switching_geometry` implementation
was reviewed. Its polynomial normalization, bounded root-avoidance loop,
signed valuations, empty-list convention, precision margin, binary-interval
choice, direct parity replay, and independent finite-witness checker match
the stated construction. The transported-center identity and the uniform
original-target reset formula were also checked algebraically. No substantive
code defect was found. One wording qualification was sent to the author:
congruence notation modulo E(x) should restrict to E(x) nonzero; the actual
positive endpoints already satisfy that condition.
