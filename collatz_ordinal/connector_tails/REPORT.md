# A direct tail after a maximal even connector

## 1. Results and scope

Cycle 12 permits the second expanding-phase list to be empty after a
nonempty maximal even connector. A nonempty alternating tail then begins
directly at the odd connector endpoint. The recognizer remains complete
for this guarded language with the same input-derived bound

\[
K<39B,\qquad B=\operatorname{bit\_length}(n).
\]

The new public selector retains the entire cycle-11 public selector as
fallback. Its coverage is strictly larger: every integer in

\[
n\equiv7{,}571{,}451\pmod{2^{24}},\qquad n\ge17,
\tag{1}
\]

has an exact certificate, has frozen minimum tier four, and is a gap for
the previous public selector. This gives a rigorous strict-gain natural
density lower bound \(2^{-24}\). The displayed least member is not a claim
of global minimality.

A broader named family has unbounded exact minimum tiers and requires
unbounded final-tail work to close the retained original target. Generic
families carry no tier claim. The hierarchy theorem is proved separately
for the named family in the independent arithmetic companion.

The extension also reveals an essential stopped-execution guard. A bare
second tail must start above one. Without this guard, the unrestricted
word can append arbitrarily many formal `10` pairs after the connector
has already reached one, violating both stopped semantics and the length
bound. The implementation enforces the guard as an exact lower bound on
the original input.

The reset subfamily \(j\equiv6\pmod{32}\) now reaches and completes the
new tail, but that tail still lies above the original input and requires
another even connector. This is an infinite residual of the new raw
grammar. No universal public-gap or divergence conclusion follows.

## 2. Grammar and exact guards

Use the shortcut map \(C(n)=n/2\) on even inputs and
\(C(n)=(3n+1)/2\) on odd inputs, with execution stopping at one. Let

\[
P_a=1^a0\quad(a\ge2),\qquad T_q=(10)^q\quad(q\ge1).
\]

The first stage has a nonempty list of \(P_a\) phases followed by a
nonempty \(T_q\). All previously admitted cycle-11 forms remain. The
additional form is

\[
\left(\prod_{i=1}^{t}P_{a_i}\right)T_{q_1}\,0^bT_{q_2},
\qquad t\ge1,\quad q_1,q_2\ge1,\quad1\le b\le B.
\tag{2}
\]

The even connector is the full actual maximal run. An empty expanding
list is permitted only for the second stage and only after this nonempty
connector. There is no connector after the second tail in the language.

The new `TailStage` permits an empty `phase_lengths` tuple; the first
stage still uses the frozen nonempty `Burst`. `Family` contains a first
burst, a connector length, an optional second stage, and a frozen
cycle-11 program certificate. It contains no minimum-tier field.

### Original-input cutoffs

For a word with \(K\) steps and \(s\) odd steps, write

\[
F(n)=\frac{3^s n+c}{2^K},\qquad\Delta=2^K-3^s.
\]

Construction requires \(\Delta>0\). Strict original-target descent is
equivalent to \(n>c/\Delta\). The connector cap is encoded exactly by
\(n\ge2^{b-1}\), which is equivalent to \(b\le B\).

If the second expanding list is empty, also write the prefix ending
after the connector as

\[
v(n)=\frac{A n+c_0}{d},\qquad A=3^{s_0},\quad d=2^{K_0}.
\]

The additional stopped-entry condition is

\[
v(n)>1
\quad\Longleftrightarrow\quad
n\ge\left\lfloor\frac{d-c_0}{A}\right\rfloor+1.
\tag{3}
\]

The final lower bound is the maximum of two, the strict-descent cutoff,
the connector cap when present, and (3) when a bare second tail is
present. The next chronological odd bit already guards an odd connector
endpoint. For a terminal connector, no next bit is executed, so the
frozen constructor retains its explicit endpoint-parity bit: the residue
depth is \(K+1\), even though only \(K\) steps are executed.

`check_family` reconstructs the grammar and every cutoff, then compares
the entire record and calls the frozen program checker. Merely passing
the affine checker does not establish these stronger language guards.

### Why the stopped-entry guard is necessary

The exact input

\[
n=13{,}256{,}071
=\frac{2^3(2^{27}+1)}{3^4}-1
\]

follows \(P_3T_1\) to \(2^{24}\), and its maximal connector \(0^{24}\)
reaches one after 30 steps. Its bit length is 24, so the connector cap
holds. The unrestricted affine word

\[
P_3T_1\,0^{24}T_{1000}
\]

still returns one and is a valid 2030-step unrestricted affine descent
word. But \(2030>39\cdot24=936\), and its last 2000 bits occur after
stopped execution ended. Both existing affine kernels correctly accept
that unrestricted arithmetic word; neither kernel promises the new
stopped-language property.

Here the connector prefix is \((81n+73)/2^{30}\), so (3) is exactly
\(n\ge13{,}256{,}072\). The new family excludes the offending input from
the long word, while the parser returns its correct 30-step connector
certificate with depth 31. The next eligible lift of the long class
does start its second tail above one and satisfies the complete bound.

## 3. The unchanged complete length bound

Let \(\ell\) count expanding-phase bits, \(Q\) count alternating pairs,
and \(b\) be the connector length, zero if absent. Set
\(U=9/8\) and \(D=4/3\). A phase has multiplier
\(\lambda_a=3^a/2^{a+1}\), with
\(\lambda_a^3\ge U^{a+1}\). All non-even offsets are positive, so a
successful full word must have multiplier below one. Therefore

\[
U^\ell<D^{3Q}2^{3b}.
\]

The exact integer inequality \(3^{12}>2^{19}\) implies
\(U^5>D^2\) and \(U^6>2\). Squaring gives

\[
U^{2\ell}<D^{6Q}2^{6b}<U^{15Q+36b},
\qquad2\ell<15Q+36b.
\tag{4}
\]

A compatible stopped tail has entry \(u=1+4^q c\) with integer
\(c\ge1\), and endpoint \(x=1+3^q c\). Thus
\(3^q<x\) and \(u^3<x^4\). Condition (3) is what excludes
\(c=0\) from the newly admitted bare-tail branch.

For a two-tail word, let \(x_1\) be its first tail endpoint,
\(v=x_1/2^b\) the start of the second stage, \(u_2\) its tail entry,
and \(x_2<n\) its final endpoint. Previously the nonempty second phase
list gave \(v<u_2\). Now the empty list gives equality, but

\[
x_1^3=2^{3b}v^3
\le2^{3b}u_2^3
<2^{3b}x_2^4
\]

is still strict in its final comparison. Hence

\[
3^{3Q}<x_1^3x_2^3<2^{3b}x_2^7<2^{3b}n^7.
\]

Raising to the fourth power and using \(n<2^B\) gives

\[
19Q<12b+28B.
\tag{5}
\]

Combining (4), (5), and \(K=\ell+2Q+b\),

\[
K<\frac{19Q}{2}+19b
<14B+25b\le39B.
\tag{6}
\]

If the connector itself is final, \(3^Q<x_1<2^b n\) instead gives
\(19Q<12b+12B\), hence \(K<6B+25b\le31B\). The existing
one-tail and two-tail branches without connectors retain their stronger
\(6B\) and \(14B\) bounds. None of these inequalities charges an
endpoint guard bit as an executed Collatz step.

## 4. Totality and completeness of recognition

The parser keeps the original input unchanged as the comparison target
and starts with the finite natural budget \(39B\). Before computing
\(3^a\), it checks that the actual odd run \(a=v_2(x+1)\) and its
following even step fit the remaining budget. A phase endpoint must be
odd. Otherwise the required one-even phase grammar has already failed.

At a tail entry above one it computes
\(q_{\max}=\lfloor v_2(u-1)/2\rfloor\), charges all its bits, and
computes its endpoint exactly. If that endpoint is below the original
input, recognition returns its certificate immediately.

After a failed first tail, an even endpoint supplies the full actual
connector length \(b=v_2(x)\). The parser checks \(b\le B\), checks
the remaining budget, and consumes the whole connector. A connector
endpoint below the original input returns success immediately. In
particular, an endpoint of one returns before any attempt to evaluate
\(v_2(1-1)\).

Otherwise an endpoint congruent to three modulo four begins a nonempty
second expanding list. An endpoint congruent to one modulo four, reached
through the nonempty connector, begins the new bare second tail. Both
branches return after their second tail: success if the original target
closes, or an explicit grammar gap if it does not.

Every continuing phase consumes at least three budget units. Every tail
and connector also consumes a positive amount. At most
\(\lfloor39B/3\rfloor+1\) phase reads occur, including a possible
final failing read. Closed arithmetic operations and valuations are
finite and use no presumed future orbit delimiter. The raw parser is
therefore independently total.

For completeness, take any successful whole word admitted by this
grammar. The actual parity sequence fixes every expanding run. Its first
tail is maximal whenever another stage follows: stopping it earlier
would leave a value one modulo four, which cannot immediately start the
even connector or the required unconnected expanding list. The full
maximal connector is forced by its guarded odd endpoint. The choice
between a bare second tail and a nonempty second list is then forced by
that endpoint modulo four.

If the last stage is a tail, extend it to the actual maximum. Its entry
is above one, so this extension remains within stopped execution and
only decreases its value further. It still closes the original target
and obeys (6). The parser therefore cannot exhaust its budget before
that certificate, and it may return an earlier successful stage instead.
A terminal connector similarly obeys the stronger \(31B\) bound.

The public selector calls the entire frozen cycle-11 public selector on
every raw gap or terminal result. The raw \(39B\) bound makes no claim
about the different work bound used by that fallback.

## 5. Strict named classes and unbounded work

Let

\[
A=P_5T_1\,0,\qquad
A(n)=\frac{729n+697}{512}>n.
\]

For any finite preliminary list \(a_i\ge2\), the named word is

\[
W=\left(\prod_{i=1}^{t}P_{a_i}\right)A T_q,
\qquad q\ge1,
\tag{7}
\]

whenever its full slope contracts, with the exact cutoff. Its first
tail and its one-step maximal connector both remain above the original
input. Its connector endpoint is one modulo four and therefore starts
the bare tail. Cycle 11 stops at that point because its second expanding
list must be nonempty.

The independent arithmetic proof establishes exact frozen tier
\(t+1\). Its fresh base-catalog argument uses the marker
`11111010010`, which occurs in neither a frozen bank word nor any pumped
word. A complete finite boundary-window check covers the infinite pump
family. In the other prefix direction, every odd bank word ends in
`00`, while the only such block of (7) ends at an expanding prefix.
The actual phase-child sources are checked separately; short returns at
the failed bridge still lie above the retained original target.

This argument covers arbitrary preliminary phase lists, not just powers
of \(P_2\). The marker removes the need for the older four-final-pair
hypothesis in this direct-tail family. It does not assign tiers to
arbitrary `Family` records.

For \(t\ge3\), the exact tier is at least four. The earlier raw grammar
fails and the frozen \(S_3\) fallback fails, so the whole class is a new
public success. The shortest displayed example here is
\(P_2^3 A T_3\), yielding (1), with

\[
K=24,\quad s=15,\quad c=40{,}690{,}711,\quad L=17.
\]

Its least member follows the fixed word to \(6{,}475{,}573\). The
greedy parser takes a fourth final pair there and reaches
\(4{,}856{,}680\) in 26 steps. The fixed 24-bit certificate remains
valid on its entire class.

Three additional arbitrary-list examples are independently checked:

| Preliminary list | Final pairs | Depth | Residue | Exact cutoff |
|---|---:|---:|---:|---:|
| (3, 2, 2) | 4 | 27 | 94,526,119 | 64 |
| (2, 3, 2) | 4 | 27 | 74,642,011 | 67 |
| (2, 2, 3) | 4 | 27 | 101,706,491 | 71 |

All have exact tier four. No additional density claim is needed here.

For the uniform specialization

\[
W_t=P_2^t A T_{t+2},\qquad t\ge3,
\]

put \(\nu=9/8\) and \(\gamma=3/4\). Its multiplier is

\[
\nu^{t+3}\gamma^{t+2}
=\frac{6561}{8192}\left(\frac{27}{32}\right)^t<1,
\]

so the exact cutoff defines a nonempty infinite class for every \(t\).
Its exact frozen tier \(t+1\) is unbounded. After only
\(r=\lfloor t/3\rfloor\) final pairs, the composite multiplier is

\[
\nu^{t+3}\gamma^r
=\nu^{3+(t\bmod3)}(\nu^3\gamma)^r>1,
\qquad\nu^3\gamma=2187/2048>1.
\]

The offset is positive, so the value remains above the original input.
Thus the number of final pairs required by this guarded trajectory is
unbounded. This does not supply a universally successful tier function.

## 6. Reset residuals after admitting the new tail

For the previously studied reset family

\[
n_j=\frac{2^{6j+2}-13}{9},
\]

the even-\(j\) first-tail connector is already admitted. When
\(j\equiv6\pmod8\), its odd endpoint is one modulo four, so cycle 12
now parses a bare second tail.

The finite probes distinguish the next obstruction instead of silently
accepting a local descent:

| \(j\) | Newly admitted bare second tail | Final pair count | Residual |
|---:|---|---:|---|
| 6 | yes | 1 | Another even connector is required |
| 14 | yes | 1 | Another stage at an odd endpoint is required |
| 22 | yes | 1 | Another even connector is required |
| 30 | yes | 3 | Another even connector is required |

Every displayed second endpoint is still above its original \(n_j\).
The public selector also reports gaps on these four finite probes. The
raw residual theorem below does not infer that public conclusion for
every member of an infinite family.

### An infinite residual with an exact next connector

Suppose \(j\equiv6\pmod{32}\), and write \(j=2k\). Then
\(k\equiv3\pmod{16}\). The first connector has length one and ends at

\[
Y=\frac{3^{12k}-1}{16}.
\]

Since \(3^{12}\equiv1-16\pmod{256}\),
\(Y\equiv-k\equiv13\pmod{16}\). Hence \(v_2(Y-1)=2\), so the
new maximal tail has exactly one pair, ending at

\[
X=\frac{3Y+1}{4}
=\frac{3^{6j+1}+13}{64}
\equiv2\pmod4.
\]

The next maximal even connector consequently has exactly one step.
Moreover

\[
\frac X2>n_j
\quad\Longleftrightarrow\quad
3^{6j+3}+1781>2^{6j+9}.
\]

The stronger inequality \(3^{6j+3}>2^{6j+9}\) holds at \(j=2\)
and propagates as \(j\) increases because its two sides multiply by
729 and 64. Every \(j\equiv6\pmod{32}\) is at least six. Therefore
both \(X\) and its next connector endpoint remain above the original
input throughout this infinite subfamily.

The cycle-12 raw grammar stops after the second tail, so this is an
explicit infinite raw residual. Admitting another connector alone would
still not close these original targets. Finite formula and parser checks
are recorded at \(j=6,38,70,102\).

## 7. Read-only audit of variable bridge lengths

The separate variable-bridge direction stays within the frozen cycle-11
generic grammar. Its contribution is a stronger named-family theorem,
not additional raw coverage from the cycle-12 extension.

For \(b\ge1\), set

\[
A_{H,b}=P_HT_1\,0^b,
\qquad\mu=\frac{3^{H+1}}{2^{H+b+3}}>1.
\]

Its exact action is
\(A_{H,b}(x)=\mu(x+1)-2^{-b-3}\). The word has one contiguous
multi-zero block, containing \(b\) overlapping occurrences of `00`.
Every prefix ending inside that block has multiplier at least the
expanding completed-bridge multiplier. Thus no contracting odd bank
word can be such a prefix. With a final \(P_hT_q\), \(h\ge3,q\ge4\),
the four-pair marker excludes the reverse prefix direction and the
pumped source. The local source inspection gives the same exact
\(t+u+2\) tier count for preliminary phase lists around the bridge.

For the uniform specialization \(H=2b+3\), one has
\(\mu=(9/8)^{b+2}\). The shifted comparison used in the endpoint proof
is valid here:

\[
A_{H,b}(x)+5-\mu(x+5)=5-4\mu-2^{-b-3}<0.
\]

It is not valid from \(\mu>1\) alone. For example, \(H=6,b=2\) has
\(\mu=2187/2048>1\), but the displayed difference is
\(357/512>0\). This does not affect the general exact-cutoff result;
it restricts the shifted uniform proof to its stated specialization.

The audited sufficient uniform regime is
\(P_2^t A_{2b+3,b}P_2^uP_hT_{2h}\) with
\(h\ge t+u+b+2\). The arithmetic companion supplies its endpoint
calculation, exact tiers, connector cap, and work bounds. No frozen
cycle-11 implementation was changed for this theorem.

## 8. Implementation and verification boundaries

All new parser files are confined to `collatz_ordinal/connector_tails/`.
The program implementation imports the frozen cycle-11 node language,
affine summary arithmetic, checker, and flat materializer. The new code
adds a grammar wrapper, the stopped-entry cutoff, and its finite parser.

The twelve unit tests include independent chronological-word affine
checks; actual stopped shortcut replay; the entire-class examples;
arbitrary preliminary phase lists; the original connector cap; the
extra terminal endpoint bit; malformed records; the stopped-one
counterexample; natural-budget preservation; and explicit residuals.
The generated finite grammar audit checks 344 class/lift cases. Of
these, 264 correctly return an earlier successful tail or connector.
These counts are finite implementation checks, not coverage theorems.

The exact experiment output records three lifts of the compact strict
class, three further named classes, five uniform tier/work examples,
eight reset probes, four members of the proved raw residual, and fifteen
preserved earlier public results.

Reproduction:

```sh
python3 -m unittest -v collatz_ordinal.connector_tails.test_connector_tails
python3 -m collatz_ordinal.connector_tails.experiments
```

The independent flat named-family construction and frozen-tier proofs
are in `../connector_tail_arithmetic/`. The external review and Lean
work have their own files and claim boundaries. This report's Python
parser and whole-class paper proofs are not represented as a Lean
verification of the concrete parser or serialization.

Universal first descent, a universally successful input-derived tier,
and a global progress argument remain unproved.
