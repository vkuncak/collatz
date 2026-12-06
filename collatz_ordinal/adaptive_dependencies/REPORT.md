# Input-derived adaptive scheduling and compressed guarded proof programs

## 1. What is established

The strict incompleteness of every fixed tier does not prevent an independently total selector from choosing a sufficient tier on a specified infinite collection of inputs. This directory implements such a selector for the new arbitrary phase-list grammar. It derives the list and the tier directly from the input using exact valuation guards and a proved structural bound. It neither enumerates hierarchy tiers until success nor assumes that an arbitrary phase search terminates.

The raw recognizer is complete for the stated grammar and exposes its complement. The public selector preserves the whole previous level-three acceptance set: it tries the new recognizer first, then uses the independently total original \(S_3\) as a fallback. In particular, earlier successes 159, 327, 1819, and 116507 remain successes.

The same guarded families admit finite acyclic proof programs with shared phase nodes and repetition nodes. The compressed checker derives the exact dyadic guard and strict inequality against the original input without expanding a repetition into its represented parity steps. A six-node example represents 6,401 shortcut steps.

The adaptive domain is still partial. An explicit unbounded reset family lies outside the new grammar, and a fallback can certify some of those inputs without changing that grammar exclusion. The sufficient hierarchy-level bound proved here applies to admitted inputs; it is not a universal level bound for all positive integers.

## 2. The guarded family being recognized

Use the shortcut map \(C(n)=n/2\) for even \(n\), and \((3n+1)/2\) for odd \(n\), with actual execution stopped at 1. Let

\[
P_a=1^a0,\qquad a\ge2,
\]

and choose any finite list \(\mathbf a=(a_1,\ldots,a_t)\). Write

\[
S=\sum_i a_i,\qquad L=S+t,
\qquad \Lambda=\prod_i\frac{3^{a_i}}{2^{a_i+1}}.
\]

For \(h\ge59\), define

\[
W_{\mathbf a,h}=P_{a_1}\cdots P_{a_t}\,1^h0(10)^{2h}.
\tag{1}
\]

The exact admitted amplitude condition is

\[
\Lambda(27/32)^h<1,
\quad\text{equivalently}\quad
3^{S+3h}<2^{S+t+5h}.
\tag{2}
\]

Every positive input in this word's unique dyadic cylinder has strict descent below the original input. All pre-tail phases have at least two odd steps, exactly one even step, and an increased checkpoint. The final tail consists of \(2h\) guarded uses of the standard `10` source.

The direct family construction and full original-target proof are in `../adaptive_families/families.py` and its report. The useful estimate behind that proof is

\[
F_{P_a}(x)+5\le\frac{3^a}{2^{a+1}}(x+5).
\tag{3}
\]

Indeed the affine shift relative to the expanding multiplier is

\[
\beta_a=\frac{3^a-2^a}{3^a-2^{a+1}},\qquad 1<\beta_a\le5,
\]

and its multiplier is greater than one. Condition (2) is inherited by every suffix of the phase list, because every omitted multiplier is greater than one.

Relative to the unchanged, frozen cycle-three base \(S_0\), the exact minimum successful hierarchy tier for every input in this class is \(t+1\). The rejection proof checks all base patterns, and the success proof repeatedly invokes the suffix class while retaining the original target. This minimum-tier theorem is specific to that frozen hierarchy; the new selector obtains the certificate directly from its guarded structure.

## 3. A proved bound on parsing the original input

A parser that simply follows actual expanding phases until it sees the final ladder would have an unproved termination obligation. The following input bound removes it.

Let \(n\) be any admitted input, let \(x\) be its checkpoint before the final \(1^h0\) phase, and let \(y\) be the checkpoint just after that phase. The \(2h\)-pair tail guard is

\[
y\equiv1\pmod {4^{2h}}.
\]

The preceding expanding phases give \(y>1\), so

\[
y\ge16^h+1.
\]

Since

\[
y=\frac{3^h(x+1)}{2^{h+1}}-\frac12,
\]

we have \(x+1>2(32/3)^h\). Iterating (3), and then applying (2), yields

\[
n+5\ge\frac{x+5}{\Lambda}
>\frac{2(32/3)^h}{\Lambda}
>2\cdot9^h.
\tag{4}
\]

Now let

\[
B=\operatorname{bitlength}(n+5).
\]

Equation (4) implies \(B\ge3h+2\), since \(9^h>2^{3h}\).

For each \(a\ge2\), a direct calculation gives

\[
\left(\frac{3^a}{2^{a+1}}\right)^3
=3^{a-2}(9/8)^{a+1}
\ge(9/8)^{a+1}.
\]

Consequently

\[
(9/8)^L\le\Lambda^3
<(32/27)^{3h}
<(9/8)^{6h},
\]

where the last inequality uses \(32/27<(9/8)^2\). Therefore

\[
L<6h<2B.
\tag{5}
\]

**Every admitted input reaches its final guarded phase after fewer than \(2B\) preceding parity bits.** This bound is derived from the class's actual tail guard and amplitude inequality, rather than selected as an experimental orbit limit.

There is also an explicit sufficient-tier bound. Since every pre-phase multiplier is at least \(9/8\), condition (2) gives \(t<2h\). Equation (4) gives \(n>2^{2h}\) for \(h\ge59\). Hence

\[
t+1\le2h<\operatorname{bitlength}(n).
\tag{6}
\]

This applies uniformly to the entire admitted grammar, including lists of unbounded length.

## 4. The algorithm and independent totality

`parser.recognize(n)` retains the original input \(n\), sets budget \(2B\), and maintains a current checkpoint and a consumed-prefix length \(\ell\). At each phase it computes

\[
a=v_2(x+1),\qquad
u=3^a\frac{x+1}{2^a}-1,
\qquad y=u/2.
\]

These are closed formulas for the maximal odd run and its next single even step. The parser checks that \(a\ge2\) and \(y\) is odd; otherwise the required phase grammar has ended.

If \(a\ge59\), it checks the exact final-ladder guard

\[
v_2(y-1)\ge4a,
\]

and the accumulated form of (2). When both hold, it constructs the guarded certificate and returns the sufficient tier \(t+1\). Otherwise it may append this phase to the preceding list only if \(\ell+a+1\le2B\).

Every continuing parser edge strictly decreases the natural measure

\[
2B-\ell
\]

by at least three. Thus every input returns either a recognized program, terminal status, or an explicit gap. There are at most \(\lfloor2B/3\rfloor+1\) phase reads. No user-supplied fuel is involved, and no success of the parser is assumed in its termination proof.

For completeness on the stated grammar, an earlier preceding phase cannot be mistaken for the final ladder: its next odd run is at least two, whereas a valid ladder begins with an odd run of exactly one. The correct final phase is reached before the bound by (5), and then both guards hold. Every returned program has its complete affine cylinder checked independently, proving the converse inclusion. The raw parser therefore recognizes exactly the union of the admitted classes (1)–(2).

The arithmetic in a single read also remains independently finite. At a preceding prefix of length \(\ell\le2B\), (3) and \(\Lambda\le2^\ell\) give \(x+5\le2^\ell(n+5)<2^{3B}\). Thus the current checkpoint has at most \(3B\) bits, and its valuation and powers are ordinary finite integer calculations. This is a structural language parser, not a claim that general Collatz simulation can be bypassed on inputs outside the language.

`select_certificate(n, fallback_level=3)` materializes an ordinary checked affine certificate after recognition. On a raw grammar gap, it returns the original \(S_3\) result. Both branches are independently total. The default acceptance set is exactly the union of the new grammar's set and the old level-three acceptance set; it does not claim to contain every higher fixed tier's entire acceptance set.

## 5. Progress beyond the old repeated-110 families

The cycle-four separating family allowed only repeated \(P_2=110\) before the final long odd phase. The new grammar permits every finite sequence of \(P_a\), \(a\ge2\), subject to (2).

For example,

\[
(1110)^t\,1^h0(10)^{2h}
\]

uses repeated \(P_3\). It has a different initial odd run from any nonempty repeated-110 prefix; its initial run of three is too short to serve as the old final \(h\ge59\) phase. Choosing \(h\) by the independently bounded `recommended_tail` function gives classes for every \(t\). Their exact minimum original hierarchy tier is \(t+1\), yet the parser chooses that tier directly from each compatible input and certifies the full class.

Thus one total adaptive recognizer accepts inputs requiring arbitrarily large levels of the frozen hierarchy. In particular it adds genuine successes beyond the preserved level-three set. This does not contradict the theorem that every fixed original tier is incomplete, and it does not show that a single input lies outside all original tiers.

The structural increment is sparse: the requirement \(h\ge59\) was chosen to prove exact exclusion of the frozen base grammar. The density analysis in `../adaptive_families/` quantifies that limitation. The mathematical gain is an explicit adaptive dependency and guard theorem, rather than a claim of broad numerical coverage from these particular classes.

## 6. A compressed proof-program checker

The program format is a finite array of three node types:

| Node | Meaning | Exact affine summary |
|---|---|---|
| `phase(a)` | \(1^a0\), \(a\ge1\) | \((3^ax+3^a-2^a)/2^{a+1}\) |
| `sequence(children)` | chronological composition | compose the child summaries |
| `repeat(child,r)` | repeat a child \(r\ge0\) times | use the finite geometric affine sum |

Every dependency index must be strictly smaller than its node index. The checker rejects cycles and forward references before using their summaries. Repeated equal phases share a leaf; consecutive copies can use one power node; the entire \((10)^{2h}\) tail uses a single repetition of `phase(1)`.

A summary consists of \((k,s,b)\), representing \((3^sx+b)/2^k\). If a summary has numerator multiplier \(A\), denominator \(d\), and offset \(b\), its \(r\)-fold power has offset

\[
b\frac{A^r-d^r}{A-d}.
\tag{7}
\]

The quotient is the integer geometric sum. The empty program is handled separately; for a nonempty program in this grammar, \(A\ne d\). Composition and (7) compute the full summary without expanding its parity word.

### Exact guard checking without word expansion

For a `phase(a)` leaf, integrality of its endpoint is equivalent to

\[
x+1\equiv2^a\pmod {2^{a+1}},
\]

which is precisely the parity cylinder \(1^a0\). This equivalence is preserved under composition. If the numerator of \(F_Q(F_P(x))\) is divisible by the product denominator, reduction modulo the denominator of \(F_P\) first proves that \(F_P(x)\) is integral, because the outer numerator multiplier is odd. Division then gives the guard for \(F_Q\). Repetition follows by finite induction.

Consequently the root summary \((K,s,b)\) has the exact guard

\[
x\equiv-3^{-s}b\pmod {2^K}.
\tag{8}
\]

The checker independently recomputes the summary, normalizes the claimed cylinder, verifies its least eligible representative, and checks

\[
2^K>3^s,
\qquad
(2^K-3^s)x_{\min}-b>0.
\tag{9}
\]

Positive slope and (9) prove strict descent against the original input for every eligible point. General program semantics use the unrestricted affine map; if an execution reaches 1 earlier, the required first descent has already occurred. In the new phase-list families, all initial phases expand and the guarded tail stays above 1, so the entire displayed word is also a valid stopped execution prefix.

This checker validates arithmetic soundness of the supplied program. The exact minimum-tier statement additionally uses the frozen-selector theorem; it is not inferred merely from an affine inequality or a small program size.

### Compression achieved, and its limit

The example with 100 copies of \(P_3\), final \(h=1200\), and \(2400\) tail pairs has 6,401 represented shortcut steps but only six program nodes. The test patches out word expansion and confirms that the compressed checker still accepts it. An optional materializer then agrees with the independent flat affine checker.

The compression concerns proof structure and repeated guard computation. The exact residue and affine constants still contain thousands of bits, and computing them is not constant-cost arithmetic. No exponential running-time improvement or constant-size complete certificate is claimed. The program's finite acyclic dependencies also do not supply a new global Collatz rank.

## 7. An explicit unbounded complement

For every \(j\ge1\), define

\[
n_j=\frac{2^{6j+2}-13}{9}.
\]

Its first two actual one-even phases have odd-run lengths \(2\) and \(h=6j-1\). Their second checkpoint is

\[
y=\frac{3^{6j-1}-1}{2}.
\]

The candidate final tail has

\[
v_2(y-1)=2+v_2(3j-1)<4(6j-1),
\]

so it fails the required ladder guard. The next odd run is one, ending the allowed preceding-phase grammar. The initial run two cannot serve as a final \(h\ge59\) phase. Thus every \(n_j\) is outside the raw grammar, including arbitrarily large reset lengths.

This is a language nonmembership theorem, not a divergent-orbit result. The public selector still certifies some such inputs through its preserved \(S_3\) fallback: 27, 1819, and 116507 are examples. A new grammar or another coverage argument is needed to handle the whole reset family uniformly.

## 8. Verification and remaining theorem

Seven test groups verify compressed summaries against independently expanded words and direct parity iteration; exact dyadic guards; nonexpanding compressed checking; tampering and cyclic-dependency rejection; parser completeness on independently generated arbitrary phase lists and lifted representatives; exact original hierarchy tiers on new repeated-1110 shapes; reset-family exclusions; preservation of previous successes; and parser bounds on small nonmembers. `experiments.py` writes the exact witnesses and program summaries to `results.json`. An independent arithmetic reviewer checked the parser bounds and completeness proof, the geometric affine summaries, the exact integrality-to-parity argument, and the actual parser and checker code; no substantive defect remained after review.

The remaining global obligation has not been hidden in the parser: establish that every positive input belongs to some independently recognized, terminating proof grammar, or prove an independently total sufficient hierarchy-level bound for all positive inputs. The present result establishes those properties for a larger explicit grammar, with a checked adaptive selector and an explicit infinite complement.
