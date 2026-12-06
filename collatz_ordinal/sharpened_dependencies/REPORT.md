# A sharp terminal threshold, a total parser, and exact coverage accounting

## 1. Results and scope

The arbitrary phase-list construction now works with a terminal odd run of **three**, instead of the earlier conservative threshold 59. The key improvement is a complete finite audit of the frozen suffix bank combined with a whole-cylinder incompatibility argument. The amplitude condition, original-target proof, recursive hierarchy, and input-derived parser bound remain unchanged.

The sharpened recognizer is independently total and complete for its stated grammar. Its public wrapper retains the original level-three selector on grammar gaps. Since the new grammar contains the preceding cycle's grammar, the wrapper preserves that preceding public selector's entire acceptance set as well.

This makes the previously sparse extension quantitatively visible. The total new grammar has natural density approximately

\[
0.00001803913300373284205693699588820926883506361734.
\]

Its portion outside the retained level-three acceptance set has density approximately

\[
3.46696157991207800345517085591340951401602982\times10^{-8}.
\]

Both values have rigorous rational bounds, not sampled estimates. The exact gain over the preceding public selector is a **finite rational sum**, identified separately below. None of these densities is a global coverage estimate for all known Collatz certificates, and the reset-index family remains outside the raw grammar.

All files in this directory are new. The preceding cycle's implementations and the hierarchy's frozen base are unchanged.

## 2. The sharpened grammar and its original-target proof

For a finite list \(\mathbf a=(a_1,\ldots,a_t)\), \(a_i\ge2\), write

\[
S=\sum_i a_i,\quad L=S+t,
\quad\Lambda=\frac{3^S}{2^{S+t}}.
\]

The word is

\[
W_{\mathbf a,h}=
\left(\prod_i1^{a_i}0\right)1^h0(10)^{2h},
\qquad h\ge3,
\tag{1}
\]

subject to

\[
\Lambda(27/32)^h<1,
\quad\text{equivalently}\quad
3^{S+3h}<2^{S+t+5h}.
\tag{2}
\]

Its parity-cylinder depth is

\[
K=S+t+5h+1.
\tag{3}
\]

The positive inputs in this cylinder have the listed actual maximal odd runs, each followed by exactly one even step. Every phase \(1^a0\), \(a\ge2\), expands. The uniform bound

\[
F_{1^a0}(x)+5\le\frac{3^a}{2^{a+1}}(x+5)
\]

and (2) give the same full endpoint estimate as before:

\[
z<\frac{n+7}{2}\le n.
\]

Here every compatible input satisfies \(n\ge7\): the final phase has at least three initial odd bits if there is no prefix; otherwise a first run of two has initial parity `1101`, whose least positive representative is 11, and a first run of at least three already forces \(n\ge7\). Thus all inequalities still close the **original** input after lowering the threshold.

The direct construction and full minimum-tier proof are supplied independently in `../sharpened_families/`. This directory constructs an equivalent compressed program using the preceding cycle's phase, repetition, composition, and exact affine-guard primitives. It checks every full-cylinder endpoint without expanding the program during checking.

## 3. Why the frozen bank is excluded without a length cutoff

The frozen suffix bank contains 58 words, of which 36 begin with an odd bit. Its complete finite audit establishes:

1. Every odd-starting bank word ends in `00`.
2. No bank word contains `10101010`, or four consecutive `10` pairs.

The longest initial alternating prefix among odd bank words has length six, but the stronger no-substring fact is what the whole-cylinder proof uses.

Every word (1) avoids `00` and contains `10101010`, because its tail has \(2h\ge6\) pairs. Two parity cylinders can intersect only if the shorter parity word is a prefix of the longer one. Let \(B\) be an odd bank word and \(W\) a sharpened family word.

- If \(B\) were a prefix of \(W\), its final `00` would occur in \(W\), a contradiction.
- If \(W\) were a prefix of \(B\), its `10101010` substring would occur in \(B\), also a contradiction.

Therefore every bank cylinder is disjoint from the entire family cylinder. This argument covers bank words longer than the family word, which the previous length-based argument did not. The same proof applies to the final child prefix \((10)^{2h}\). Even-starting bank words are excluded by the odd starting checkpoint.

### The other base patterns and the terminal \(h=5\) case

The previously established direct-pattern exclusions remain valid for preliminary phases: their next odd run is at least two, unlike the direct pullback to a `10` child; a child beginning with two odd steps has prefix `1101`, unlike the `1100` template; and the old odd-run classes require extra even steps.

At the terminal phase, the child does start `10`, so a separate argument is required. A single following `10` source gives multiplier

\[
\frac{3^{h+1}}{2^{h+3}}>1\qquad(h\ge3).
\tag{4}
\]

Thus an accepted interrupted or pullback-to-1-mod-4 pattern needs additional even steps, which mismatch the alternating tail. Formula (4) also rules out the separate base selector's one-phase transfer followed by its only applicable direct child source, `10`. The bank has already been excluded from that child on the full cylinder.

The pumped seed needs an explicit small-threshold check. After any initial `110` copies, the fixed seed begins `1111101011`. A preliminary phase of length five is followed by a next run of at least two, contradicting the seed's next run of one. A terminal phase of length five has prefix `1111101010`, which differs from the seed at the fourth tail bit. Other terminal run lengths already differ from the seed's run of five.

This excludes the frozen base on every sharpened family class. Suffixes of the preliminary list still satisfy (2), because removing expanding multipliers decreases \(\Lambda\). The previous source-call induction therefore gives the exact minimum successful tier

\[
t+1.
\tag{5}
\]

The induction retains the original target. A successful suffix proof either crosses that target, or leaves a proper `10` tail checkpoint at least five, where the inherited source continues. Internal expansion and resets do not replace the independent call-dependency ranking.

### Sharpness at \(h=2\)

The whole class \(1^20(10)^4\) has prefix `11010`, which is 11 modulo 32. The accepted base certificate for this prefix has endpoint

\[
\frac{27n+23}{32}<n\qquad(n\ge11).
\]

Thus this entire class is already accepted at tier zero; its minimum tier is not one. The threshold three is sharp for the exact statement (5).

There is also no new wrapper coverage to recover merely by allowing \(h=1\) or two under the same amplitude rule. For \(h=2\), (2) forces every preliminary run to equal two and permits at most two such phases: \((32/27)^2<\lambda_3\) and \(\lambda_2^3>(32/27)^2\). The terminal class is in the base, and the same fixed-target suffix argument places these cases by tier two. For \(h=1\), the budget allows at most one preliminary run of two, and the terminal class is already 1 modulo 4 above 1. These cases are all within the retained level-three acceptance set.

## 4. The independently total parser survives unchanged

Let \(n\) belong to (1), and let \(y\) be its checkpoint just before the final `10` tail. The exact guard gives

\[
y=1+16^h b,\qquad b\ge1.
\]

Combining this with the expanding-phase bound and (2) yields

\[
n+5>2\cdot9^h.
\tag{6}
\]

Let \(B=\operatorname{bitlength}(n+5)\). Equation (6) gives \(B\ge3h+2\), and the identity

\[
\lambda_a^3=3^{a-2}(9/8)^{a+1}
\]

gives

\[
L<6h<2B.
\tag{7}
\]

These estimates hold already at \(h=3\). They do not use the old threshold 59.

`parser.recognize` computes each maximal odd run by \(a=v_2(x+1)\), checks its following even run has length one, and evaluates its endpoint by a closed affine formula. It tests a possible terminal run whenever \(a\ge3\), using both the exact tail guard \(v_2(y-1)\ge4a\) and (2).

Every continuing read consumes \(a+1\ge3\) units of the retained original-input budget \(2B\). The natural measure \(2B-\ell\), where \(\ell\) is the preceding prefix length, therefore decreases independently of success. Equation (7) proves that this bound never excludes an admitted family. The first odd-run-one delimiter identifies the terminal phase uniquely; a failed amplitude test after a genuine alternating tail cannot conceal a later valid family, because the prefix grammar has ended.

On admitted inputs, \(t<2h\), and (6) implies \(n>2^{2h}\). Thus the returned exact original tier again obeys

\[
t+1<\operatorname{bitlength}(n).
\]

This is a sufficient-tier bound for the stated grammar, not for all positive inputs. Public `select_certificate` tries the sharpened parser and falls back to the unchanged \(S_3\). It preserves every success of the preceding cycle's public selector, whose grammar is the subcollection \(h\ge59\).

## 5. Counting the entire infinite grammar exactly

### Natural density exists

The first odd-run-one delimiter determines the preceding phase list and final \(h\). Distinct parameter pairs therefore give disjoint parity cylinders, and no family word is a proper prefix of another.

To justify a countable density sum, fix a word-length cutoff \(K\). There are only finitely many family words of length at most \(K\). Every omitted word has a first \(K\)-bit prefix avoiding `00`. The union of all such \(K\)-bit cylinders has density at most

\[
(3/4)^{\lfloor K/2\rfloor},
\]

because each disjoint pair of bits has at most three permitted choices. This tends to zero. The omitted set is contained in that finite union, so its upper natural density tends to zero as well. It follows that the whole grammar has natural density equal to the sum of its disjoint cylinder weights. This proves a density statement for positive integers, not only a formal or 2-adic mass calculation.

### Finite exact sums at each \(h\)

For \(t\ge1\), the number of ordered lists \(a_i\ge2\) with total \(S\) is

\[
N(S,t)=\binom{S-t-1}{t-1},\qquad S\ge2t.
\tag{8}
\]

All such lists have the same amplitude budget and cylinder depth (3). The admitted budget implies \(t<2h\) and \(S+t<6h\), so only finitely many pairs \((S,t)\) contribute at a fixed \(h\).

Let \(d_{h,r}\) denote the density at this \(h\), restricted to at least \(r\) preliminary phases. It is computed by the exact finite sum

\[
d_{h,r}=
\mathbf1_{r=0}\,2^{-5h-1}
+\sum_{t=\max(1,r)}^{2h-1}
\ \sum_{S=2t}^{6h-t-1}
\mathbf1_{3^{S+3h}<2^{S+t+5h}}
\binom{S-t-1}{t-1}\,2^{-S-t-5h-1}.
\tag{9}
\]

No integer inputs or trajectories are enumerated. `density.py` counts the parameter lists by (8), uses exact integer inequalities, and accumulates dyadic rational weights. At \(h=3\), the only lists are zero through four copies of two, giving the exact checks

\[
d_{3,0}=\frac{4681}{2^{28}},
\qquad
d_{3,3}=\frac9{2^{28}}.
\tag{10}
\]

### Rigorous bounds on the remaining infinite tail

Ignoring the amplitude restriction only increases the omitted density. A single phase has total cylinder weight

\[
\sum_{a\ge2}2^{-a-1}=\frac14.
\]

For a cutoff \(H\ge3\), the omitted contribution from \(h>H\) and \(t\ge r\) is therefore at most

\[
\left(\sum_{t\ge r}4^{-t}\right)
\left(\sum_{h>H}2^{-5h-1}\right)
=\frac{128}{93\,2^{5H+6+2r}}.
\tag{11}
\]

Together, (9) and (11) give exact rational lower and upper bounds on the entire infinite family. The countable-union argument above justifies applying these sums to natural density.

## 6. Three different coverage quantities

Let \(A_3\) be the acceptance set of the frozen level-three selector, \(G_3\) the sharpened grammar \(h\ge3\), and \(G_{59}\) the preceding grammar \(h\ge59\). These are acceptance sets, not domains of partial functions: every selector under discussion is a total function returning a certificate, terminal status, or a gap.

**Total raw grammar.** Its natural density is \(\sum_{h\ge3}d_{h,0}\). With \(H=32\), exact rational bounds enclose it between the following outward-rounded decimals:

\[
\begin{aligned}
0.000018039133003732842056936995888209268835063617327857
\ \le\ d(G_3)\ \le\
0.000018039133003732842056936995888209268835063617342572.
\end{aligned}
\]

**Increment beyond the retained level three.** The exact tier theorem says \(G_3\setminus A_3\) consists precisely of the classes with \(t\ge3\). Its density is \(\sum_{h\ge3}d_{h,3}\), with enclosure

\[
\begin{aligned}
3.4669615799120780034551708559134095140160298057088\times10^{-8}
\ \le\ d(G_3\setminus A_3)\ \le\
3.4669615799120780034551708559134095140160298287004\times10^{-8}.
\end{aligned}
\]

**Exact gain over the preceding public selector.** The old and new public acceptance sets are \(A_3\cup G_{59}\) and \(A_3\cup G_3\), respectively. Disjoint cylinders and the exact tier theorem give

\[
(A_3\cup G_3)\setminus(A_3\cup G_{59})
=\bigcup_{h=3}^{58}\ \bigcup_{t\ge3}\text{admitted cylinders}.
\]

Its density is the exact rational number

\[
\Delta_5=\sum_{h=3}^{58}d_{h,3},
\tag{12}
\]

approximately

\[
\Delta_5\approx
3.4669615799120780034551708559134095140160298285402917244806291830
\times10^{-8}.
\]

The last decimal is rounded. `results.json` stores the full numerator and denominator, as well as the exact rational bounds and outward-rounded decimal bounds for the first two quantities. No density of \(A_3\) itself is assumed to exist in deriving (12).

## 7. A concrete new least input and remaining gaps

The least sharpened-family input outside \(A_3\) is

\[
n=23{,}379{,}963,
\quad\mathbf a=(2,2,2,2),\quad h=3.
\]

Its exact minimum original hierarchy tier is five. The full 28-step displayed word ends at 11,247,742, below the retained original target. The sharpened public selector certifies it directly; the preceding public selector reports a gap.

The independent family module establishes minimality by exhausting 63 relevant parameter families with \(h=3,\ldots,7\), then using

\[
n+5>2\cdot9^h
\]

to exclude every larger \(h\) from improving the candidate. At \(h=8\), that lower bound is already 86,093,442 for \(n+5\). This is a finite parameter proof, rather than an input scan up to 23 million. The least raw grammar input is 29,127, already covered by level one.

The reset family

\[
n_j=(2^{6j+2}-13)/9
\]

remains outside the sharpened raw grammar for every \(j\ge1\). Its possible final phase has length \(6j-1\), but the next checkpoint's valuation is only \(2+v_2(3j-1)<4(6j-1)\), and the following odd run is one. Lowering the threshold does not repair that tail-guard failure. Some reset inputs are nevertheless accepted by the retained \(S_3\) fallback. The raw-language exclusion and the wrapper's status are recorded separately.

## 8. Verification

Seven test groups independently audit the entire frozen bank; compare full family cylinders with every odd bank word; check the \(h=5\) pumped-seed mismatch and the whole-class \(h=2\) counterexample; compare compressed programs with independent flat constructors at small thresholds; verify exact tier behavior on representative lifts; check the new least-input witness; compare the combinatorial density sums with independent parameter-list enumeration for \(h=3,\ldots,7\); verify exact rational tails and outward decimal rounding; and test preservation, reset gaps, and parser bounds.

The results are mathematical proofs plus executable integer checks. The compressed checker reuses the prior acyclic program primitives; no new kernel-checked ordinal claim is made. All remaining unknown coverage is reported as a gap. The new density and minimum-input conclusions concern the specified grammar and the stated frozen selectors, not universal Collatz termination.
