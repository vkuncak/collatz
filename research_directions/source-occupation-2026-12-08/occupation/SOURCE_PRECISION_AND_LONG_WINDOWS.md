# Moving source precision and injective long valuation windows

Date: 8 December 2026. Baseline:
`913aeaf033f797d4ae8affca5af1586c51fec18e`.

This note proves the source-precision and long-window deductions preserved
in [CHAT_PROVENANCE.md](CHAT_PROVENANCE.md). The source isometry is inherited,
with an elementary direct rescaling supplied below. The long-window
injectivity is a consequence of ordinary affine divisibility and the
inherited actual-state distinctness theorem. Neither result proves an
occupation upper bound or a new source crossing.

Use the complete notation and retained contract of
[CARRY_TELESCOPING_AND_OBSTRUCTIONS.md](CARRY_TELESCOPING_AND_OBSTRUCTIONS.md).
In particular the source parameter is `r=4+2^54 j`, the prescribed prefix
has length sixteen and total fifty-one, and every selected shallow state
has `p<i<=q`, `delta_i<=3`, and `N<=y_i<17N`.

## 1. The inverse parameter requires growing precision

### Proposition 1. Exact source isometry and arbitrary finite cylinders

For distinct ordinary nonnegative integers `j,k`,

\[
\boxed{v_2(z_j-z_k)=52+v_2(j-k).}                       \tag{1}
\]

Consequently a fixed positive valuation word `W` extending the certified
prefix, of total valuation `S`, determines exactly one parameter residue
class modulo `2^(S-51)`. Every such word is the actual initial valuation
word of `z_j` for arbitrarily large ordinary `j` in that class.

**Proof.** Put `r_j=4+2^54j` and `E_j=2*3^r_j+3`. The difference
`r_j-r_k` is nonzero and even. The elementary identity
`v2(3^a-1)=2+v2(a)` for nonzero even `a` gives

\[
v_2(3^{r_j}-3^{r_k})=2+v_2(r_j-r_k),\quad
v_2(E_j-E_k)=3+v_2(r_j-r_k).
\]

A second application to `3^E_j-3^E_k`, followed by division by
`128`, gives `v2(z_j-z_k)=v2(r_j-r_k)-2`, which is (1).

Thus, for every `b>=0`, the map

\[
j\pmod{2^b}\longmapsto
\frac{z_j-z_0}{2^{52}}\pmod{2^b}
\]

is well-defined and injective, hence bijective. The complete positive word
`W` specifies one odd source residue modulo `2^(S+1)`: if its length is
`h` and its ordered numerator is `B(W)`, that residue is

\[
R(W)\equiv(2^S-B(W))\,3^{-h}\pmod{2^{S+1}}.            \tag{2}
\]

The extra bit ensures terminal oddness. Since `W` extends the prescribed
prefix, this residue agrees with `z_0` modulo `2^52`. Apply the bijection
with `b=S-51`. All nonnegative integers in the resulting parameter class
give positive sources with the declared complete word. QED.

For a fixed word and any of its finitely many indices,
`y_i/N` tends to infinity as `j` tends to infinity in its class: the
positive leading term is a fixed positive multiple of `(3/2)^L`.
The fixed finite word can therefore also preserve the original target
guards for arbitrarily large parameters. This does not make those fixed
indices shallow relative to the growing target.

This is the same finite-cylinder mechanism recorded in the frozen
`FINITE_DECODER_OBSTRUCTION.md` and its source-isometry dependencies.
It is not a new density theorem at a growing horizon.

### Corollary 1.1. Shallow inverse residues are exact ordinary parameters

At a selected shallow visit `i`, let `J_i` be the least nonnegative
inverse parameter residue for its actual prefix, modulo `2^K`, where
`K=S_i-51`. Then

\[
\boxed{K\ge(L-65)/2,\qquad J_i=j.}                     \tag{3}
\]

In particular every inverse bit in positions at or above
`ceil(log2(j+1))` is zero, up to precision `K`.

**Proof.** Since `i>=17`, `delta_i<=3`, and `kappa>3/2`,

\[
S_i\ge\lfloor(L+19)\kappa\rfloor-L-10
>L/2+35/2.
\]

Here `L` is odd. Integral rounding gives `S_i-51>=(L-65)/2`.
For odd `L>=163`,
`2^((L-65)/2)>L`: check `2^49>163` at the base and propagate in
steps of two, since `2L>L+2`. Also `j<=r<L` for `r>=4`.
Thus `j<2^K`, so its least residue is the integer itself. QED.

The corresponding **unproved bridge** is that a sufficiently heavy
occupation profile forces a nonzero high inverse bit before the declared
cut. Equation (3) states what would contradict the source; it does not
prove that such a bit is forced. Fixed-cylinder frequency cannot replace
this moving relation between `j`, `L`, and the word precision.

## 2. Height determines the useful scale of a repeated word

### Lemma 2. Equal-word divisibility

For a fixed positive valuation word of length `k`, total `w`, and
numerator `B`, two actual occurrences satisfy

\[
2^w y'=3^k y+B,\qquad 2^w \widetilde y'=3^k\widetilde y+B.
\]

Therefore equal **future** words at starting states give

\[
2^{w+1}\mid(y-\widetilde y),                            \tag{4}
\]

and equal **past** words ending at two states give

\[
3^k\mid(y'-\widetilde y').                             \tag{5}
\]

**Proof.** Subtract the identities. In (4), both terminal states are odd,
so their difference is even; multiplication by the odd number `3^k`
does not affect dyadic divisibility. In (5), cancel the factor `2^w`
modulo `3^k`. QED.

For shallow starting states, (4) alone permits up to
`floor((16N-1)/2^(w+1))+1` distinct states in their interval. With `w`
fixed, this is exponential in `L`. It cannot contradict a linear-in-`L`
number of visits. The finite short-return word bound does not supply
linear-in-`L` valuation precision.

### Theorem 3. Injective long windows at selected shallow visits

Set

\[
k_- =\min\{k\ge1:3^k\ge16N\},\qquad k_+=L+3.
\]

Suppose the actual prefix is guarded through `q`. For future windows use
its actual continuation through `n`; no later guards or particular future
total are required. Assign to each selected shallow index `i` one tagged
window:

* if `i>=p+k_-`, assign its preceding `k_-` valuations;
* otherwise assign its following `k_+` valuations.

Every assigned window lies between indices `p+1` and `n`. Within each
tag its words are pairwise distinct. Thus the two tagged dictionaries
together have exactly `E_3` members. For a retained loss failure this is
strictly more than

\[
\frac{233093}{9000000}m-\frac{21603677}{1000000}.        \tag{6}
\]

**Proof.** A past window starts after `p` by its assignment rule. For
the future windows, `kappa>3/2` gives

\[
k_-\le\left\lceil\frac{2(L+4)}3\right\rceil
<\frac{2L+11}{3}.
\]

Hence their largest possible ending index is

\[
p+k_--1+k_+<\frac{5L+65}{3}
\le\frac{17L}{8}-1\le n\qquad(L\ge163).
\]

The middle inequality follows from `11L>=544`.

The inherited order theorem makes all selected actual states distinct.
Their pairwise differences have absolute value less than `16N`. Equal
past words would make such a nonzero difference divisible by
`3^k_->=16N`, contradicting (5). For future words, positivity of the
valuations gives `w>=k_+=L+3`; (4) would require divisibility by
`2^(w+1)>=2^(L+4)>16N`, again impossible. Counts add because the tags are
kept separate. Apply the inherited shallow-count lower bound to obtain
(6). QED.

The inherited order theorem is used only for selected states through
the guarded cut `q`. The later actual words need not retain the guards;
their endpoint oddness suffices for (4). The theorem does not insert a
chosen suffix, assume periodicity, or force the short return alphabet to
grow. The existing two-type mechanical construction remains compatible:
a word over two letters can have many different long factors.

An independently proved sublinear upper bound on these *selected* long
window dictionaries would contradict (6). No such bound is established.
The short description of the source is not a bound on its factor
complexity, and the ordinary integer relation in (4) is too weak at a
fixed short-word scale.

## 3. Checks and limitations

The occupation driver verifies finite source-isometry permutations by
modular evaluation of the nested powers, inverts complete-word cylinders
bit by bit, and checks terminal oddness on independent positive odd
representatives. It checks the window fitting and integer-height
certificates and exercises both divisibility directions on actual pairs.
These are finite controls, not a replay of a nonbase full trajectory or
a proof of the still-unproved source upper bounds.
