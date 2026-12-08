# Lagarias 1990: rational cycles, periodic anchors, and source selection

Reviewed 8 December 2026 against repository head
`e233cd99b644b1af21c5cf280910b0e2f9b7a3fa`.

## Assessment

This paper supplies a complete parametrization of **periodic rational states**
by repeated finite parity words. It does not establish eventual periodicity of
all rational starting states. For this project, its most useful connection is
an exact distinction:

1. A finite word always has a rational periodic completion.
2. The prescribed source follows that word only if it lies in the word's
   dyadic cylinder.
3. For an odd valuation word, the terminal oddness bit costs one additional
   bit of precision.
4. Agreement with a negative periodic anchor can persist for a long finite
   prefix, with a precision budget determined by the actual source.

The calculations below prove these connections directly in the project's
notation. They reorganize classical identities and existing project results;
no novelty or new Collatz exclusion is claimed. The paper's cycle-counting
bounds do not remove the prescribed-source or original-target obligations.

## Primary source and inspection record

Jeffrey C. Lagarias, *The set of rational cycles for the 3x+1 problem*,
**Acta Arithmetica 56** (1990), no. 1, 33–53.

- [DOI: 10.4064/aa-56-1-33-53](https://doi.org/10.4064/aa-56-1-33-53).
- [Publisher record and download link](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem).
- [Published scan in the Mathematical Virtual Library](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf).
- [Author's publication list](https://websites.umich.edu/lagarias/PUBLICATIONS/papers.html)
  independently records the bibliographic entry.

The archive download has 2,559,375 bytes and SHA-256
`7dc39db8d59c141b19eebfbd76e48c4e7d3906f97d0c7187739d2a7561399005`.
It contains eleven scanned spreads, with no extractable text layer. Its first
spread contains the preceding article's p. 32 and this article's p. 33.
All printed pages 33–53 were rendered and read visually in this review; OCR
was used only as a navigation aid. The page references below are **printed
article pages**. PDF page 2 contains pp. 34–35, page 3 contains pp. 36–37,
and so on. No copy of the article or its images is added to the repository.

The earlier [dyadic source record](../../collatz_ordinal/expository_foundations/dyadic/SOURCES.md)
had directly inspected pp. 33–35. This review extends that inspection to the
whole paper. It does not update the article's historical computational bounds.

### Concise source map

| Primary location | Result or scope |
|---|---|
| [Theorem 2.1, pp. 36–37](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=3), equation (2.1) | Each binary word determines one rational periodic state; the stated period need not be least. |
| [Corollaries 2.1a–b, pp. 37–38](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=3) | Numerator injectivity at fixed odd count; divergent trajectories have aperiodic parity sequences. |
| [Equations (2.4)–(2.6), p. 38](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=4) | Primitive binary necklaces count rational cycles of least period. |
| [Sections 2–3, pp. 39–40](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=4) | Reduced denominators and primitive integer cycles of `T_k`; `k>0`, `gcd(k,6)=1`. |
| [Theorems 3.1–3.2, pp. 42–43](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=6) | Infinitely many `k` have no primitive period at most `(5/4)k^(1/3)`; existence there requires large cancellation. |
| [Theorem 3.3, p. 43](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=6) | Infinitely many `k` have `k^(1-o(1))` cycles of length `O(log k)`. |
| [Theorems 3.4–3.5, pp. 44–45](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=7) | A positive integer occurring for one `k` occurs for infinitely many; negative `a` cannot occur for `k>|a|`. |
| [Theorems 4.1–4.2, pp. 47–50](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=8) | Numerator occupancy bounds require `gcd(M,3)=1`, respectively `gcd(M,6)=1`. |
| [Theorem 4.3 and remarks, pp. 51–52](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=10) | Aggregate and fixed-denominator bounds with a length cutoff. |

The existence and finiteness assertions in §3.1 and equidistribution in §4.1
are conjectures. The independence model of §3.5 is heuristic; p. 46 explicitly
rejects its literal independence assumption. The quantitative counting
theorems are catalogued here, not imported as project proof obligations or
independently re-proved in their full strength.

## 1. An independent reconstruction of the cycle parametrization

Use the shortcut map throughout:

\[
T(x)=
\begin{cases}
x/2,&x\equiv0\pmod2,\\
(3x+1)/2,&x\equiv1\pmod2.
\end{cases}
\]

Its rational domain is
`R = Q ∩ Z_2`, the rationals with odd reduced denominator. Parity is the
parity of the numerator in an odd-denominator representation. This is an
arithmetic extension, not a cosine interpolation on the real or complex line.

Let `w=(epsilon_0,...,epsilon_(h-1))`, with `h>=1`, be a chronological binary
word, and let `s` be its number of ones. Define

\[
B_w=\sum_{j=0}^{h-1}\epsilon_j2^j
                 3^{\epsilon_{j+1}+\cdots+\epsilon_{h-1}},
\qquad \Delta_w=2^h-3^s.
\]

The formal branch composition and its inverse are

\[
F_w(x)=\frac{3^s x+B_w}{2^h},
\qquad I_w(A)=\frac{2^h A-B_w}{3^s}.
\tag{1}
\]

Consequently the only possible periodic completion is

\[
p_w=\frac{B_w}{\Delta_w}.
\tag{2}
\]

The denominator is nonzero by unique factorization and is odd. Thus `p_w`
belongs to `R`. It remains necessary to prove that the chosen branches are
its actual branches; solving an arbitrary formal affine equation alone does
not normally establish actualness.

Here that step is exact. The inverse constructors

\[
I_0(y)=2y,\qquad I_1(y)=\frac{2y-1}{3}
\]

take `Z_2` into the even and odd cylinders, respectively, and satisfy
`T(I_e(y))=y`. Since `I_w(p_w)=p_w`, applying these constructors backwards
produces an actual closed orbit with the prescribed parities. Uniqueness
then follows from the unique fixed point of `F_w`.

This gives a self-contained proof of the part of Theorem 2.1 needed here,
including its actualness assertion.

### Least period, rotations, and repetition

If `w=u^m`, then `p_w=p_u`. Indeed, an affine map of positive slope unequal to one
and its nonzero iterates have the same unique fixed point. Conversely, a
shorter orbit period makes the parity word a repetition of the shorter
period word. Therefore the least period is the length of the primitive
root of `w`; cyclic rotations give different phases of the same cycle.

This explains the necklace count without imposing rational periodicity on
other starting states. There are exactly `2^h` periodic points whose period
divides `h`, one per length-`h` word. If `I(h)` counts cycles of least period
`h`, then

\[
\sum_{d\mid h}dI(d)=2^h,
\qquad
I(h)=\frac1h\sum_{d\mid h}\mu(d)2^{h/d}.
\tag{3}
\]

### Small exact examples

These values follow directly from (2); they are illustrative calculations,
not a search for new cycles.

| Chronological word | `B_w` | `Delta_w` | Periodic state | Significance |
|---|---:|---:|---:|---|
| `1` | 1 | −1 | −1 | Negative fixed point. |
| `10` | 1 | 1 | 1 | The shortcut cycle `1,2`. |
| `100` | 1 | 5 | 1/5 | A positive rational cycle outside the integer basin of `1`. |
| `110` | 5 | −1 | −5 | The binary cycle `−5,−7,−10`. |
| `110000` | 5 | 55 | 1/11 | Nontrivial cancellation before denominator reduction. |

The all-zero word gives `0`, with least period one. For a word containing a
one, `B_w>0`, so the sign of `p_w` is precisely the sign of `Delta_w`.

## 2. Reduced denominators and the `3x+k` correspondence

For a nonzero cycle, `s>=1`, hence `gcd(Delta_w,6)=1`. Its positive reduced
denominator is

\[
k_w=\frac{|\Delta_w|}{\gcd(B_w,|\Delta_w|)}.
\tag{4}
\]

The absolute value is essential for negative anchors. A numerator written
with positive denominator has the sign of `Delta_w`.

### Why the denominator is constant on a cycle

For `x=a/b` in lowest terms with `b>0` odd, an even step keeps denominator
`b`. On an odd step, cancellation is controlled by

\[
\gcd\!\left(\frac{3a+b}{2},b\right)=\gcd(3,b),
\]

so the new denominator is `b/gcd(3,b)`. Denominators can therefore lose
factors of three, but never gain factors or lose a factor coprime to six.
A periodic orbit cannot undergo a strict decrease of denominator.
Consequently every nonzero periodic state has denominator coprime to six,
and all phases share that denominator.

This is the precise form of the project's existing denominator lemma in
[background_dyadic.tex](../../research_report/sections/background_dyadic.tex).
It is stronger and more carefully qualified than the blanket sentence on
printed p. 39 that the map does not change the denominator of any element
of `R`: the exact counterexample `1/3 -> 1` shows why that sentence must
be restricted. The cycle conclusion itself is correct.

### Scaling to an integer problem

For odd `k>0`, define

\[
T_k(a)=
\begin{cases}
a/2,&a\text{ even},\\
(3a+k)/2,&a\text{ odd}.
\end{cases}
\]

Because `k` is odd, `a/k` has the same parity as `a`, and direct substitution
gives

\[
kT(a/k)=T_k(a).
\tag{5}
\]

If `gcd(k,6)=1` and `gcd(a,k)=1`, both branches preserve coprimality to
`k`. Clearing the common reduced denominator of a rational cycle therefore
produces a `T_k` integer cycle all of whose entries are coprime to `k`.
Conversely, dividing any such integer cycle by `k` gives a rational `T`
cycle with reduced denominator exactly `k`.

This is the primitive-cycle correspondence. It is a correspondence between
cycles, not between a cycle and every orbit in its denominator class.
An imprimitive `T_k` cycle, whose entries have common divisor `d` with `k`,
instead scales down to a primitive cycle for `T_(k/d)`. The zero cycle has
reduced denominator one; it is primitive only for `k=1`.

For example, the `T` cycle `1/5,4/5,2/5` corresponds to the primitive `T_5`
cycle `1,4,2`. The allowed positive denominators are `k ≡ ±1 (mod 6)`,
not only `k ≡ 1 (mod 6)`.

The sign symmetry, when negative `k` are considered, is

\[
T_{-k}(-a)=-T_k(a).
\tag{6}
\]

The displayed symmetry in the prose on p. 40 omits this minus sign.
Equation (6), checked separately on even and odd `a`, is the form that
justifies restricting attention to positive `k` while retaining signed
integer states.

### What cancellation does and does not decide

The integer-cycle condition for a specified word is

\[
|\Delta_w|\mid B_w.
\tag{7}
\]

Thus the abundance of rational periodic words says little by itself about
integer cycles: all nontrivial denominator cancellation still has to be
controlled. Likewise, proving finiteness of cycles for one `k` would not
prove that every orbit in that denominator class reaches one of them.
Theorem 3.1 and the large-cancellation conclusions concern varying `k`;
they do not furnish a bound for the chosen integer source, where `k=1`.

## 3. Cycle classification does not classify all rational trajectories

This separation can also be proved directly. If a rational starts with
reduced denominator `b`, every later state lies in the discrete set
`(1/b)Z`, by the denominator calculation above. A trajectory that does
not eventually repeat cannot revisit a state. Every bounded real interval
contains only finitely many points of `(1/b)Z`, so such a trajectory must
leave every bounded interval permanently. Hence a rational trajectory is
either eventually periodic or satisfies `|T^j(x)| -> infinity`.

This dichotomy does not select the first possibility. Theorem 2.1 describes
the periodic case, and Corollary 2.1b restricts the possible parity of the
second case; it does not eliminate that case.

In the project's notation, the parity-code isometry `Q` gives

\[
Q(x)\in\mathbb Q
\quad\Longleftrightarrow\quad
T^j(x)\text{ is eventually periodic}.
\tag{8}
\]

Having a rational starting value `x` means that the *binary expansion of
the value* is eventually periodic. It does not establish eventual
periodicity of its *Collatz parity itinerary*. The report already preserves
this distinction in
[background_dyadic.tex](../../research_report/sections/background_dyadic.tex).
For positive integers, even (8) would still leave the task of excluding
positive cycles other than `1,2`. The report's stronger target
`3Q(x) in Z`, with `Z` the ordinary integers, selects that particular basin;
see [rational_coverage.tex](../../research_report/sections/rational_coverage.tex).

The real or complex cosine extension introduces a different dynamical
system away from the integers. Results about its attracting regions do
not establish (8) for all rational inputs of this arithmetic map.

## 4. Derived bridge: the exact source-cylinder condition

**Proposition.** Let `z in Z_2`, and let `w` have binary length `h`. Then

\[
\begin{aligned}
&\text{the first }h\text{ actual parities of }z\text{ equal }w\\
&\qquad\Longleftrightarrow
3^s z+B_w\equiv0\pmod{2^h}\\
&\qquad\Longleftrightarrow
z\equiv p_w\pmod{2^h}.
\end{aligned}
\tag{9}
\]

**Proof.** Backwards inverse construction from an arbitrary terminal
`A in Z_2` gives exactly
`z=(2^h A-B_w)/3^s`; its first `h` parities are `w`. Since `3^s` is
invertible modulo `2^h`, this is one residue class. Finally,
`Delta_w ≡ -3^s (mod 2^h)`, so (2) puts `p_w` in precisely that class.

Equation (9) is the direct bridge from Lagarias's periodic state to the
project's actual finite prefix. Every word has its periodic state, but the
prescribed positive source cannot be replaced by that state. Selecting a
word compatible with the source is an additional congruence obligation.

### Specializing without discarding the residual source

For the source normalization in [CONTINUATION.md](../../CONTINUATION.md),
write

\[
z=\frac{3^{L+2}+c_r}{2^{6+b}},\qquad L=2\cdot3^r+1.
\]

Assume this is the prescribed, valid dyadically integral source under the
existing hypotheses. Since `Delta_w` is odd, (9) becomes exactly

\[
\Delta_w(3^{L+2}+c_r)-2^{6+b}B_w
\equiv0\pmod{2^{h+6+b}}.
\tag{10}
\]

This equivalence retains the source rather than replacing it by a freely
selected rational cycle. It is an algebraic reformulation, not a new
approximation bound. In particular, it does not exclude this congruence,
bound a reduced cofactor, or decide the terminal carry.

Here `h` counts **binary shortcut steps**. It must not be identified without
conversion with the report's odd-step checkpoint index. The original
descent target remains `N=2^L-1`; parity agreement alone proves neither
survival above that target nor descent below it. All source congruences,
horizons and intermediate original-target barriers remain separate.

## 5. Derived bridge: negative anchors and the terminal bit

Let `W=(a_1,...,a_l)` be a nonempty valuation word with every `a_j>=1`.
Put `S=a_1+...+a_l` and

\[
C_W=\sum_{j=1}^{l}3^{l-j}2^{a_1+\cdots+a_{j-1}},
\qquad
p_W=\frac{C_W}{2^S-3^l}.
\tag{11}
\]

Its binary encoding is `E(W)=1 0^(a_1-1) ... 1 0^(a_l-1)`, of length `S`.
Both `C_W` and `2^S-3^l` are odd, so `p_W` is an odd dyadic rational.

To realize **exactly** these odd-step valuations, the starting source must
have the first `S` bits `E(W)` **and the next bit one**. The latter says
that the endpoint after all `S` shortcut steps is odd. Since the periodic
anchor has that next bit, (9) applied to one additional bit gives

\[
W\text{ is an actual valuation prefix of }z
\quad\Longleftrightarrow\quad
v_2(z-p_W)\ge S+1.
\tag{12}
\]

For `k` complete repetitions, the periodic anchor is unchanged and

\[
W^k\text{ is an actual valuation prefix of }z
\quad\Longleftrightarrow\quad
v_2(z-p_W)\ge kS+1.
\tag{13}
\]

The extra one is essential. A length-`S` binary prefix alone does not impose
the parity of its terminal state, so it does not prove the last valuation
was exactly the proposed one.

### Which positive centers can be periodic?

Write a negative periodic state as `p_W=-u/d` in lowest terms, with
`u,d>0`. In the project the positive completion center is `c=u/d=-p_W`.
It is the opposite sign of the periodic state.

Here is a direct proof of the inequality underlying Theorem 3.5. If a
binary word has `s` ones at positions
`0<=d_0<...<d_(s-1)<h`, then

\[
B_w=\sum_{j=0}^{s-1}2^{d_j}3^{s-1-j}
\ge\sum_{j=0}^{s-1}2^j3^{s-1-j}=3^s-2^s.
\]

When `p_w<0`, one has `3^s>2^h` and `s<=h`, whence

\[
B_w\ge3^s-2^s\ge3^s-2^h,
\qquad p_w\le-1.
\tag{14}
\]

Equality requires `s=h`, namely the all-one word and the anchor `-1`.
Thus positive periodic centers satisfy `c>=1`; `c=1` is the single
primitive period at `-1`. This does not assert that every rational
`c>=1` is a periodic center.

### The source budget for a fixed negative anchor

Since `d` is odd, (13) is

\[
kS+1\le v_2(dz+u).
\tag{15}
\]

For a positive integer source `z`, the integer `dz+u` is positive and
nonzero. Therefore

\[
kS\le v_2(dz+u)-1\le\log_2(dz+u)-1.
\tag{16}
\]

This bounds a continuous plateau at that anchor for a **fixed** source.
It does not give a uniform bound independent of source height, and it
does not bound the total number of visits after other blocks intervene.
If `z=p_W`, the valuation is infinite; that exception is the periodic
anchor itself, not a positive integer source when `c>0`.

The existing [GLOBAL_BRIDGES.md](../trajectory-bridges/GLOBAL_BRIDGES.md)
already proves the corresponding zero-defect budget and the positive
family

\[
W=(1,2),\quad p_W=-5,\quad S=3,\quad z_k=2^{3k+1}-5.
\]

Here `v_2(z_k+5)=3k+1`, so exactly `k` complete blocks are possible.
The source record verifies their actual valuations and the next
valuation-three exit. These arbitrarily long finite shadows are fully
consistent with (16): their source height grows at the required rate.
Neither the source budget nor that exit alone proves termination of the
whole family.

## 6. Derived bridge: periodic completion versus a finite target completion

For the binary word, equations (1)–(2) give

\[
I_w(A)=p_w+\frac{2^h}{3^s}(A-p_w).
\tag{17}
\]

Choosing `A=p_w` closes the orbit. Choosing an arbitrary finite target
`A` creates a different rational predecessor. It returns the prescribed
source `z` exactly when `A` is that source's actual endpoint after `w`.
Thus a catalogue of periodic completions does not by itself give an
inverse certificate to the original target or an actual merger with a
smaller positive source.

The same distinction appears in chronological notation. For `i` odd steps,
use the project's

\[
t_i=\frac{2^{S_i}}{3^i},\qquad
Q_i=\sum_{j=0}^{i-1}\frac{t_j}{3},\qquad
R_i(c)=Q_i+ct_i.
\]

The affine identity is `z=t_i y_i-Q_i`, and therefore

\[
I_i(A)=t_iA-Q_i=-R_i(-A).
\tag{18}
\]

For a valuation block `W` and reduced center `c=u/d`, define

\[
K_c(W)=dC_W+u(2^S-3^l).
\]

Then

\[
K_c(W)=0\quad\Longleftrightarrow\quad p_W=-c,
\qquad
R_{i+l}(c)-R_i(c)=\frac{t_iK_c(W)}{d3^l}.
\tag{19}
\]

These follow by substituting the affine block map and adding the shifted
coordinate. A zero-defect block gives the *same* chronological rational
completion, rather than a newly independent approximation. All zero-defect
words at a fixed center are powers of its one primitive valuation period:
each is the actual initial word of the same explicitly periodic odd
anchor. This is also proved by commuting inverse maps in
[GLOBAL_BRIDGES.md](../trajectory-bridges/GLOBAL_BRIDGES.md).

The periodic-point denominator `k_w` in (4) and the denominator of
`R_i(c)` are different quantities. Before reduction, the latter divides
`d*3^i`; the former comes from `2^S-3^l` and is coprime to six. Treating
both as an unspecified rational height would lose the arithmetic content
of the source account.

## 7. Derived bridge: what numerator counting can control

The numerator is injective when the odd count is fixed. To see this
directly, express it as

\[
B=\sum_{j=0}^{s-1}2^{d_j}3^{s-1-j},\qquad
0\le d_0<\cdots<d_{s-1}.
\]

Its exact two-adic valuation is `d_0`. Subtract the known first term
`2^d_0*3^(s-1)` and repeat to recover the remaining positions. The fixed
value of `s` matters: at binary length five, `10001` and `11100` both have
numerator 19, but have different odd counts and different periodic states.

Concatenation satisfies

\[
B_{uv}=3^{s(v)}B_u+2^{|u|}B_v.
\tag{20}
\]

This is the same affine numerator identity used by the project's block
calculations. It yields a useful elementary residue bound without importing
the detailed constants of §4 of the paper.

**Derived counting lemma.** Fix a positive integer modulus `M` with
`gcd(M,3)=1`. Let

\[
m=\min\{h,\lfloor\log_3 M\rfloor\}.
\]

Among all length-`h` words, the number whose `B_w` lies in any specified
residue class modulo `M` is at most

\[
(m+1)2^{h-m}.
\tag{21}
\]

**Proof.** Fix the final `h-m` bits `v`. In (20), the coefficient of `B_u`
is invertible modulo `M`. Also
`0<=B_u<=3^m-2^m<3^m<=M` when `m>0`. The required residue therefore fixes
`B_u` as an ordinary integer. For each of the `m+1` possible odd counts,
injectivity gives at most one `u`. There are `2^(h-m)` suffixes. For
`m=0`, the asserted bound is the trivial `2^h`. The numerator maximum used
here follows by induction: appending a zero leaves `B` unchanged, while
appending a one replaces it by `3B+2^j` at length `j`; the all-one word
therefore maximizes it and gives `3^m-2^m`.

This is a coarse, independently proved version of the block-splitting
mechanism behind Theorem 4.1. It concerns a population of words. It does
not prove that the one word selected by a prescribed source is absent
from a residue class. A small positive upper bound is not an exclusion.

For orientation, if `F(h,M)` denotes that maximum occupancy and
`phi=log(2)/log(3)`, the published Theorem 4.1 gives

\[
F(h,M)\le
\begin{cases}
h+1,&M>3^h,\\
2h\,2^h/M^{\phi},&1<M\le3^h,
\end{cases}
\qquad \gcd(M,3)=1.
\]

The sharper Theorem 4.2 concerns only `M=2^(alpha*h)` with
`gcd(M,6)=1` and

\[
\alpha\le\frac{1-H(\phi)}{2-H(\phi)}\approx0.0476598,
\qquad H(t)=-t\log_2t-(1-t)\log_2(1-t).
\]

Its bound has order `h^4*2^h/M`; the printed prefactor issue is recorded
below. These are upper bounds, not asymptotic equidistribution statements.

The modulus restriction is substantive: the proof cancels `3^s(v)`
modulo `M`. It does not apply to `M=3^k`. Theorem 4.2 also excludes factors
of two. Accordingly these results are not a substitute for the project's
finite Fourier analysis on ternary residue classes. For moduli coprime to
three, they could be useful in a separately proved counting argument over
freely varying prefixes or blocks; the source constraint (10), complete
actualness, and the original-target guards would still need to be retained.

## 8. Reading cautions and what remains open in this project

Several conventions in the scan require care. The two denominator and sign
issues above have explicit algebraic resolutions. In addition, “period
`h`” in Theorem 2.1 permits a proper divisor; the denominator in (4) must
be positive even when the unreduced `Delta_w` is negative; and primitive
cycles for varying `k` must not be confused with primitive words.

Theorem 4.2 states a prefactor `2` in (4.7), while the last displayed
estimate of its proof on p. 50 has prefactor `4`. No exact constant from
that theorem is used here. Likewise, no numerical row of Table 3.1 is
imported as certified data. For example, its `k=35`, `n_0=7` row has
`gcd(7,35)=7`; the easily checked cycle `7,28,14` is therefore not
primitive under the article's definition. These local issues do not
affect the independently reconstructed parametrization, scaling identity,
source-cylinder criterion, or anchor budget.

The next useful application would need more than another rational-cycle
catalogue. It would have to use the **particular** residual numerator
`3^(L+2)+c_r`, together with the actual word's reduced completion height
and all guards, to rule out an equality or congruence such as (10), or to
force the needed terminal carry exclusion. The paper's averaging over
words and denominators supplies no such source-specific conclusion.

The existing target remains the first source-dependent approximation
account recorded in [CONTINUATION.md](../../CONTINUATION.md). None of the
arguments here recovers the missing late-note cutoff `r>=30`, proves the
announced two-reset construction, or changes the status of residual descent
or universal Collatz convergence.

### Verification and limits of this review

- The published scan was read visually through its references; key formulas,
  inequality directions, denominator signs, and modulus hypotheses were
  checked against the page images.
- Equations (1)–(21) used for project connections are accompanied by direct
  algebraic or finite-cylinder arguments. The examples are exact arithmetic.
- The source map distinguishes theorems, conjectures, and the heuristic
  model. Full independent validation of all of the paper's quantitative
  estimates is outside this review; none is used as a new project premise.
- No Lean replay, new empirical verification interval, repository experiment,
  or external peer review is claimed. Historical sources and receipts are
  unchanged.

## Internal cross-references

- [Dyadic foundations and primary-source roles](../../collatz_ordinal/expository_foundations/dyadic/SOURCES.md).
- [Report: rational parity, denominators, and conjugacy](../../research_report/sections/background_dyadic.tex).
- [Report: rational coverage and the denominator-three target](../../research_report/sections/rational_coverage.tex).
- [Global trajectory bridges: centers, primitive periods, and finite negative-anchor shadows](../trajectory-bridges/GLOBAL_BRIDGES.md).
- [Trajectory synthesis and remaining quantitative bridge](../trajectory-bridges/SYNTHESIS.md).
