# An exact global bridge through smaller sources in 20 modulo 27

Date: 8 December 2026. This note audits the new sufficient-set direction.
It does not assert the uniform merger coverage that would complete it.

Throughout use the shortcut map

\[
T(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd},\end{cases}
\qquad S=\{27k+20:k\in\mathbb Z_{\ge0}\}.
\]

These are all positive members of the residue class, including even
members. The odd-only accelerated map must not be substituted in this
definition. Two positive integers merge when their actual forward
orbits share a checkpoint; their numbers of steps may differ.

## 1. Primary theorem and its exact scope

Keenan Monks, Kenneth G. Monks, Kenneth M. Monks and Maria Monks,
*Strongly sufficient sets and the distribution of arithmetic sequences
in the 3x+1 graph*, [arXiv:1204.3904](https://arxiv.org/abs/1204.3904),
version 2, dated 20 April 2012, Theorem 6.4, printed page 22:

> The arithmetic sequence {20 mod 27} is forward sufficient and cycle sufficient.

The definitions on printed page 16 concern divergent orbits and
nontrivial cycles respectively. The proof continues on printed page 23.
The [versioned PDF](https://arxiv.org/pdf/1204.3904v2) identifies version 2;
its title-page compiled date is not used as a new revision date.
The companion `PRIMARY_SOURCE_AUDIT.md` records the exact downloaded
PDF hash and direct visual inspection of printed pages 16, 22 and 23.

This does not claim that the orbit of every positive integer meets S:
the cycle `1->2->1` does not. It does not supply backward sufficiency
under the paper's three-part definition of strong sufficiency. The
forward and cycle conclusions are exactly the input needed below.

### An independent finite-potential verification

The companion checker reconstructs the colored residue graph directly
from the two formulas for T, using the inverse of two modulo 27. For
an infinite positive orbit avoiding `S` and `{1,2}`, any initial
divisibility by three eventually ends. In the remaining graph, removing
20 makes `10,5,16` a transient incoming chain. Residue 13 maps to 20
under either branch. Residue 26 can avoid 20 only by remaining forever
on its odd self-loop, impossible for a positive integer: a consecutive
odd run has the finite length `v_2(x+1)`.

The eventual residue set is therefore

\[
V=\{1,2,4,7,8,11,14,17,19,22,23,25\}.
\]

On these twelve vertices assign

\[
f=2\text{ on }\{1,7,19,25\},\quad
f=1\text{ on }\{2,11,14,23\},\quad
f=0\text{ on }\{4,8,17,22\}.
\]

Every one of the 19 retained directed colored edges `r->r'`, with
parity label `b` in `{0,1}`, satisfies the exact finite inequality

\[
2b-1\le f(r)-f(r').                                  \tag{1}
\]

Thus a path of h steps and o odd steps has `2o-h<=2`. Since the
orbit avoids 1 and 2, each odd step has multiplicative ratio at most
`5/3` and each even step has ratio `1/2`. From any start of this tail,

\[
T^h(x)\le x\frac{(10/3)^o}{2^h}
\le\frac{10x}{3}(5/6)^{h/2}\longrightarrow0,
\]

contradicting positive integrality. This is a reconstruction of the
known hitting conclusion, not new merger coverage. It checks all
colored edges rather than relying on a possibly abbreviated list of
two-odd-edge paths. The four such paths end at residue 17 and are
recorded in the receipt.

## 2. The uniform smaller-S merger statement that closes Collatz

The base is completely explicit:

\[
20\to10\to5\to8\to4\to2\to1.                       \tag{2}
\]

### Theorem. Induction on the sufficient set

Suppose that for every integer `k>=1` there are integers
`0<=ell<k` and nonnegative integers `a,b` such that

\[
\boxed{T^a(27k+20)=T^b(27\ell+20).}                 \tag{3}
\]

The equalities in (3) must be actual integer trajectory statements.
Then every positive integer reaches 1.

**Proof.** By strong induction on k, every member of S reaches 1.
For k=0 use (2). For k>0 the smaller source `27ell+20` reaches the
cycle `{1,2}` by induction. Determinism makes every later part of its
orbit eventually reach 1 as well. The common checkpoint in (3)
therefore forces the orbit of `27k+20` to reach 1. The common value
need not be below either source, and the two step counts need not
agree.

Now suppose an arbitrary positive integer failed to reach 1. If a
state repeats, its eventual cycle is nontrivial; cycle sufficiency
places an S-member on that cycle. If no state repeats, the orbit
eventually leaves each finite set, hence diverges; forward sufficiency
places an S-member on that orbit. Either case contradicts the proved
termination of every S-member. QED.

Equivalently, if any nonterminating positive orbit exists, there is a
least nonterminating member of S. It is larger than 20 and cannot
merge with any smaller member of S. A least member in this restricted
set need not be odd: halving it may leave S and does not contradict
restricted minimality. This is different from the least counterexample
among all positive integers.

A finite set of explicitly terminating S-members may replace the
single base (2), with (3) required outside that finite set. Finite
successful searches or one infinite residue class do not establish
the universal quantifier in (3). Conversely, if Collatz were already
known, every S-member would merge with 20 at 1. The full unrestricted
statement (3) is therefore a genuine global proof obligation, not
an extra conclusion supplied by the published sufficient-set theorem.

## 3. Why the automatic smaller predecessor is not a proof

For every `x=27k+20` the positive odd integer

\[
u=(2x-1)/3=18k+13<x
\]

satisfies `T(u)=x`. But its residue modulo 27 is respectively
`13,4,22` as k runs through the three classes modulo three. Thus
`u` never belongs to S. This is not an induction step in (3).
One cannot repair the argument merely by invoking sufficiency to
find some S-member merging with u: that member has no asserted size
bound below x. A separate size-controlled conversion would be needed.

The logical issue is independent of Collatz. On a finite illustrative
map with `F(1)=1`, `F(2)=1`, `F(3)=4`, `F(4)=3` and selected set
`{2,4}`, the base 2 terminates and the only other selected point 4
has the smaller predecessor 3. Every nontrivial cycle meets the
selected set, yet 4 does not terminate. Requiring the smaller source
to remain in the induction set is essential. This finite map is a
logical negative control, not a proposed Collatz counterexample.

## 4. Exact certificate interface with the existing repository

The source-merger formulation in
`research_report/sections/trajectory_bridges.tex`,
`trajectory:least-merger`, uses the least nonterminating integer
among all positive inputs. Its source comparison remains valid, but
the new restricted induction additionally needs membership in S.

For actual chronological words P and Q, retain the integer reduction
data from `research_report/sections/arithmetic_reductions.tex`,
`arith:reduction-data` and `arith:integer-test`:

\[
F_P(x)=\frac{3^p x+\beta_P}{2^h},\quad
\operatorname{Inv}_Q(Y)=\frac{2^\ell Y-\beta_Q}{3^q},
\]
\[
A=2^\ell3^p,\quad D=2^h3^q>0,\quad
B=2^\ell\beta_P-2^h\beta_Q,\quad y=(Ax+B)/D.
\]

In addition to the actual chronological guards, the exact smaller-S
test is

\[
\boxed{Ax+B\equiv20D\pmod{27D},\qquad
       0<Ax+B<Dx.}                                  \tag{4}
\]

The congruence incorporates both integrality and `y=20 mod27`.
No common-factor reduction is needed. Writing `x=27k+20`, it first
requires `27 | (20A+B-20D)`. When that condition holds, put

\[
c=(20A+B-20D)/27.
\]

The target S-index is exactly

\[
\boxed{\ell_{\rm target}=(Ak+c)/D\in\mathbb Z,
       \qquad0\le\ell_{\rm target}<k.}               \tag{5}
\]

The words and affine numerators in (4) must refer to the same actual
checkpoint. Integrality does not authorize a formal forward prefix P,
and any additional complete-phase guards remain part of the test.
The automatic predecessor has `(A,D,B)=(2,3,-1)`; its required
constant `20A+B-20D=-21` is not divisible by 27, so it fails this
membership test for every k.

### A fully proved infinite merger class, with a forward-return control

For every integer `t>=0`, set

\[
x=128+1296t=27(48t+4)+20,\qquad
y=20+216t=27(8t)+20.
\]

Both belong to S and `x-y=108+1080t>0`. The actual words
`P=0000` and `Q=001` give

\[
\boxed{T^4(x)=8+81t=T^3(y).}                        \tag{6}
\]

Indeed x is divisible by 16, and the Q-path is
`20+216t -> 10+108t -> 5+54t -> 8+81t`, with parities even,
even, odd at its three starting checkpoints. The integer data are
`(A,D,B)=(8,48,-64)`, so `c=-32` and
`ell_target=(k-4)/6`. Combining the source parity cylinder and
the S-membership condition gives exactly `k=4 mod48`, within this
fixed pair of words. This is one covered class, not all k.

At t=0, the source 128 goes straight through powers of two to 1 and
never visits a second S-member. It still merges with the smaller
S-member 20 at 8. Requiring a literal forward return to a smaller
S-member would therefore discard a valid certificate and is stronger
than the needed merger property.

## 5. Relation to the earlier Mersenne and residual work

No positive Mersenne input `2^L-1` belongs to S: its residue modulo
three is zero or one. Consequently the earlier uniform Mersenne
merger class is not an existing cover of the new S-inputs. Its inverse
word identities and exact guard methods remain reusable.

For the earlier prescribed family `r=4+2^54 j`, `j>=0`,
`L=2*3^r+1`, the normalized residual source
`z=(3^(L+2)+13)/128` is congruent to 2 modulo 27. Its already
certified initial valuations nevertheless supply an explicit later
S-state. The first five valuations total 15 and have full cofactor
`C_5=871639`; hence

\[
2y_5=\frac{3^{L+7}+871639}{2^{21}}\in S.             \tag{7}
\]

This state is at shortcut time 15 from `2z`, or time 14 from z.
The statement relies on the inherited certified prefix for that
prescribed family in
`research_directions/interior-block-phase-defects/INTERIOR_BLOCKS.md`.
It does not claim that (7) ranges over all S, or
that it merges with a smaller S-member. The main new search must
address all the index classes in (3), not silently retain the earlier
special-source restriction.

The companion checker records the exact finite graph certificate,
the base path, the logical membership countermodel, the uniform
family identities and guards, the automatic-predecessor obstruction,
and the source-preserving five-prefix translation. None of these
finite checks supplies the unproved global merger coverage.
