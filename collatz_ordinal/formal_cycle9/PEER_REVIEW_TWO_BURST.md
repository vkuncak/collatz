# Independent review of the two-burst extension

## Reviewed scope and result

The review covered the mathematical input-budget argument, the code in
`two_burst/program.py` and `two_burst/parser.py`, the flat arithmetic in
`two_burst_arithmetic/arithmetic.py`, the uniform failed-first-tail
subfamily, and the separate 24-bit class with least member 9,709,639.
No concrete code or mathematical correction was required in those
reviewed files. The arithmetic family report was still being assembled
when this review was finalized; the claims below concern the displayed
proofs and code, not an unread report version.

The two-burst grammar is not assigned a universal exact frozen-tier
formula. Exact tier claims below concern the two specifically proved
subfamilies. The new Lean module in this directory proves a separate
conditional phase-bound bridge; it does not formalize this parser.

## 1. The original-input budget is valid

Each burst has a nonempty list of one-even phases `P_a=1^a0`, with
`a>=2`, followed by `(10)^q` with `q>=1`. Write `ell` for the total
expanding-phase length and `Q` for the total number of tail pairs.
Every constituent affine map has positive offset. An original-target
descent therefore implies

\[
\Lambda(3/4)^Q<1,
\qquad (9/8)^\ell\le\Lambda^3<(4/3)^{3Q}.
\]

The exact comparison `3^12>2^19` gives `2*ell<15*Q`.

For an individual tail,

\[
u=1+4^q b,\quad x=1+3^q b,\quad b\ge1,
\]

so `u<(4/3)^q*x`. Since `(4/3)^(3q)<3^q<x`, one obtains `u^3<x^4`.
For two bursts, the nonempty second expanding prefix gives `x1<u2`.
If the final endpoint `x2<n`, then

\[
x_1^3<n^4,
\qquad 3^{3Q}<x_1^3x_2^3<n^7.
\]

Raising the latter inequality to the fourth power, using `n<2^B` and
`3^12>2^19`, proves `19*Q<28*B`. Thus the complete word length
`K=ell+2*Q` satisfies

\[
2K<19Q<28B,\qquad \boxed{K<14B}.
\]

The one-burst case has the stronger `K<6B` bound. These are consequences
of an admitted descending word of the stated grammar; they do not
assume that an arbitrary Collatz input has such a word.

## 2. Maximal tails and the parser agree

For a fixed tail entry, endpoints decrease strictly as the number of
guarded `10` pairs increases. Taking the maximal available tail
therefore preserves an existing final descent.

A nonfinal tail must be maximal: every earlier endpoint still has a
guarded `10` pair, hence is `1 mod4` and has next odd run exactly one.
It cannot start a following `P_a` with `a>=2`. At the maximal tail, an
odd endpoint is `3 mod4`; an even endpoint cannot start another burst.

The parser checks these distinctions. It charges **both** expanding
phases and maximal tails against `14*bit_length(original_input)`, checks
each prospective charge before advancing, and retains the original
target for every descent comparison. Every continuation consumes a
positive amount of the fixed budget. It accepts after one burst if
that tail already descends, permits at most one further burst after a
failed first tail, and rejects an even intermediate endpoint.

The exact full-word cutoff in `make_family` is sound. A generic
two-burst certificate may cover inputs that already descend at its
first tail, so the additional first-failure condition is correctly kept
separate. For a contracting first-burst affine map it is the exact
upper bound `n<=floor(b/(D-A))`; a noncontracting first-burst slope
cannot produce descent because its offset is positive. The public
fallback preserves the entire Cycle 7 selector.

## 3. Uniform genuine two-burst family

For

\[
V_{t,h}=(110)^t1^h0\,10\,110\,(10)^{2h},
\qquad h\ge\max(3,t),
\]

the independent affine calculation agrees with the implementation:

\[
\begin{aligned}
\alpha_h&=\frac{27}{64}\left(\frac{27}{32}\right)^h,\\
\alpha&=\alpha_h\left(\frac98\right)^t,\\
z&=\alpha(n+5)+1-4\alpha_h
   -\frac{33}{64}\left(\frac34\right)^{2h}.
\end{aligned}
\]

The parameter guard gives `alpha<1/2`. Hence `z<(n+7)/2<=n` once
`n>=7` is established. That small input guard follows from the word:
all inputs below seven except three fail its initial odd-run pattern,
while three's `110` prefix lands even before the required next odd bit.
This avoids using the desired descent conclusion to justify the input
lower bound.

The first tail has exactly one pair because the following `110` phase
requires an odd endpoint with next odd run two. Its composite slope is
at least `3^(h+1)/2^(h+3)>1`; the first endpoint is therefore above the
original input for every class member.

The frozen-source exclusion is sound. The whole word and the post-phase
word `10*110*(10)^(2h)` have no `00` and contain `10101010`, excluding
both prefix directions against the frozen bank. The special `h=5`
pumped-seed comparison first differs at character 13:

- family: `1111101011010`;
- seed: `1111101011011`.

At `t=0`, the first `10` source still overshoots the original target.
The next source is the known `11010` class, followed by available
`10` sources until the original target closes. This gives tier one.
Deleting an initial `110` gives the suffix family, while every early
phase expands and the first tail still overshoots. The source-level
induction therefore yields exact minimum tier `t+1`. For `t>=3`, every
member is outside the Cycle 7 public selector and is accepted by the
new two-burst parser.

The cylinders are disjoint because the initial run-two count and the
following run `h>=3` uniquely determine `(t,h)`. Their depths are
`3*t+5*h+6`, giving

\[
\sum_{t\ge3}\sum_{h\ge t}2^{-3t-5h-6}
=\frac{1}{7905\,2^{17}}.
\]

Natural-density existence follows as well: the proved final descent
and second tail give `n>3^(2h)`, and `t<=h`, so at most `O(log^2 X)`
parameter cylinders can meet `[1,X]`. The finite counting errors divided
by `X` vanish, and the geometric cylinder tail tends to zero.

After only `h` pairs of the final tail, the complete prefix slope is
`(27/64)*(9/8)^(h+t)>1` for `h>=8`. Its offset is positive. Thus even
that partial endpoint remains above the original target, proving
unbounded required tail work within this fixed grammar.

## 4. The separate smaller class

The word

\[
P_3T_1P_2P_2P_3T_4
\]

has depth 24, 15 odd steps, affine offset 42,601,555, and normalized
residue 9,709,639 modulo `2^24`. Its exact scalar cutoff is 18, so its
least eligible member is 9,709,639; that member reaches 8,304,283 after
the displayed word.

The first `P3*T1` has affine slope `81/64` and offset `73/64`, so it
overshoots every positive original input. Its endpoint carries the
terminal-ladder suffix `P2*P2*P3*T4`, which has exact frozen minimum
tier three. The parent therefore requires tier four. The original
target remains open through three final pairs because that prefix's
slope is `4,782,969/4,194,304>1`; the fourth pair closes it on the
whole certified class.

This is a smaller explicit class, not a claimed global minimum over
all new successes. It is disjoint from the uniform `t>=3` family:
their initial parity triples are `111` and `110`. Its cylinder density
`2^-24` can consequently be added to the uniform-family density for
a stronger rigorous lower bound on the strict public gain.

A lifted input can have additional guarded final pairs. The parser
may return a longer maximal-tail word while the fixed 24-bit
certificate and frozen tier-four witness remain valid. In particular,
the second positive modulus lift returned a 28-step parser word.

## 5. Independent executed checks

Fourteen representative/modulus-lift probes across seven uniform
parameter cases checked actual parity bits with all intermediate
states above one, the independent affine formula, incompatible bank
prefixes, frozen failures at tier `t`, successes at `t+1`, Cycle 7
public gaps for `t>=3`, and genuine two-burst parser acceptance.

Four additional lifts of the 9,709,639 class checked its exact affine
data, first-tail failure, Cycle 7 public gap, frozen tier-three failure
and tier-four success, and new parser acceptance. All checks passed.
These probes supplement the structural proofs; no finite sample is
used as a universal coverage argument.
