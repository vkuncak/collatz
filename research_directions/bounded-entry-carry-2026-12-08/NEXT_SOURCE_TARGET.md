# Next source target: a high inverse bit at a first overweight prefix

Date: 8 December 2026. Parent research snapshot:
`29954f07112df5041d64955940ec773968b32b8e`.

**Status.** The bit-forcing assertion below is unproved. This note proves
only that it would suffice for the weighted source budget. The assertion
may be stronger than the necessary budget; it is a research target, not a
new carry upper bound or a proof of the Collatz conjecture.

## 1. Retained source and exact word inversion

Retain the nonbase prescribed parameter and original target

\[
j\ge1,\quad r=4+2^{54}j,\quad L=2\cdot3^r+1,\quad
N=2^L-1,\quad z_j=(3^{L+2}+13)/128.
\]

The odd trajectory starts at `y_0=z_j`; the shortcut clock starts at
`2z_j`, and `y_i` occurs at time `1+S_i`. Use the certified prefix
`P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1)`, of length `p=16` and total
`S_p=51`, and

\[
n=\lfloor17L/8\rfloor,\quad m=n-p,\quad d=\lfloor3m/4\rfloor,
\quad q=p+d,\quad
U_i=\lfloor(L+i+2)\log_2 3\rfloor-L-7,\quad\delta_i=U_i-S_i.
\]

A candidate prefix `W=(a_1,...,a_t)`, with `p<=t<=q`, has positive
integer valuations, extends P, and satisfies every barrier `S_i<=U_i`
through t. These are formal barriers until exact source compatibility
is imposed. On an actual prefix they are the original-target guards in
the retained range `r>=4, n<=3L-2`.

Put `K_t=S_t-51` and
`B(W)=sum_(i=0)^(t-1) 3^(t-1-i) 2^(S_i)`. Terminal oddness is included
in the complete-word residue

\[
R(W)=(2^{S_t}-B(W))3^{-t}\pmod{2^{S_t+1}}.
\]

The inherited source isometry supplies a unique canonical parameter
residue `0<=J(W)<2^(K_t)` whose source has residue R(W). Thus W is the
actual complete prefix of `z_j` exactly when
`j=J(W) mod 2^(K_t)`. This is
[SOURCE_PRECISION_AND_LONG_WINDOWS.md, Proposition 1](../source-occupation-2026-12-08/occupation/SOURCE_PRECISION_AND_LONG_WINDOWS.md),
not a new inversion result. Set `h=bit_length(j)`, so `j<2^h`.

## 2. Completed shallow charges and the proposed assertion

Starting at anchor a=p, let b be the first subsequent index with
`S_b>U_a`. Include this completed block only if `b<=t`, then continue
from anchor b. For each included block put

\[
c=b-1,\quad \ell=c-a,\quad x=\delta_a,\quad
u=U_a-S_c,\quad\sigma=\delta_c.
\]

Charge it only when `x<=7`, `ell<=3`, `u+ell<=4`, and `0<=sigma<=5`.
Its charge is the original terminal weight

\[
(w_0,w_1,w_2,w_3,w_4,w_5)
=(100304,79648,58048,44592,20652,12821).
\]

Let `C_t(W)` be the sum of these completed charges, and put
`T=512m-100304`. These are precisely the original renewal blocks
completed by t; no new partition or count of all shallow visits is used.
Since `b<=t<=q`, the following anchor is guarded. Each charged block
therefore lies in the proved vocabulary of at most 448 complete words.

If `C_q>T`, let `t_*` be the first index with `C_(t_*)>T`. For a
candidate stopped prefix, impose the same first-overweight condition
`C_(t_*-1)<=T<C_(t_*)`. A single crossing completes at most one block,
so

\[
T<C_{t_*}\le T+100304=512m.                 \tag{1}
\]

### Unproved high-bit forcing assertion

For every nonbase prescribed parameter and every candidate first-
overweight prefix W through `t_*<=q` satisfying the hypotheses above,
prove

\[
\boxed{\quad
J(W)\equiv j\pmod{2^h}\quad\Longrightarrow\quad J(W)\ge2^h.
\quad}                                                   \tag{2}
\]

Equivalently, a candidate agreeing with the ordinary parameter's low h
bits must have a nonzero inverse bit at some position from h to
`K_(t_*)-1`. No such nonzero bit has been proved to follow from charge.

The relevant precision really exceeds h. The block triggering the stop
has an anchor a with `delta_a<=7`. It cannot be p, since the certified
prefix gives `delta_p>3^r-63/2>7`. Hence `a>=17`, and the elementary
precision calculation in
[the arithmetic component, Proposition 6](arithmetic/WEIGHTED_DEEP_ENTRY_AND_BOUNDED_VOCABULARY.md)
gives

\[
K_{t_*}\ge K_a\ge3^r-36\ge r>h.             \tag{3}
\]

The numerical calculation uses only the prefix total and bounded
anchor slack, so it also applies to these formal candidates. The final
inequality follows from `h<=j<r` for ordinary `j>=1`.

## 3. Proved sufficient reduction, including the last block

Assume (2), and take an actual prescribed source guarded through q.
If `C_q>T`, stop at `t_*`. Its actual complete prefix has
`J(W)=j`: it is congruent to j at depth `K_(t_*)`, and (3) gives
`j<2^h<2^(K_(t_*))`. This contradicts (2). Therefore `C_q<=T`.

The original partition of visits p,...,q has exactly one final block
ending at `q+1`, whether truncated there or crossing there. Every other
block is completed by q and counted in `C_q` if charged and entered
at slack at most seven. The omitted final block contributes either
zero or one weight, at most 100304. Consequently

\[
\mathcal W_{\le7}\le C_q+100304\le512m.      \tag{4}
\]

No guard or bound on the crossing valuation at `q+1` is assumed. By the
already proved arithmetic Corollary 4.1, (4) would contradict a retained
actual feasible strict-loss failure for `m>=2048785`, hence for every
nonbase prescribed parameter. That implication still requires all the
retained feasibility, critical-total and endpoint hypotheses. Other
source branches, bands and universal coverage remain separate tasks.

Assertion (2) is potentially stronger than (4): even a profile satisfying
(4) can have `C_q>512m-100304` when its last charge is smaller than the
maximum. The fixed reserve makes the sufficient target clean; no claim
of necessity or equivalence to the weighted budget is made.

## 4. Exact two-entry refinement: what it currently supplies

Here is the concrete attempted supporting step, with its limitation.
Suppose a complete prefix at a already has `J_a=j` and `K_a>h`.
Within its cylinder write the parameter as `j+2^(K_a)v`. The inherited
isometry makes

\[
H_a(v)=\frac{y_a(j+2^{K_a}v)-y_a(j)}2
\]

a bijective dyadic isometry on every finite residue set, with `H_a(0)=0`.
For a proposed intervening word F leading to a second shallow entry,
let k be its length, V its total valuation, and B(F) its ordered
numerator. The new inverse residue is `J_b=j+2^(K_a)v_F`, where
`0<=v_F<2^V` is uniquely specified by

\[
H_a(v_F)\equiv
\frac{2^V-B(F)-3^k y_a(j)}{2\,3^k}\pmod{2^V}.             \tag{5}
\]

The displayed numerator is even. Formula (5) is just the exact affine
word identity with terminal oddness, expressed in the existing cylinder
coordinate. In particular its zero-refinement condition is exactly

\[
v_F=0\quad\Longleftrightarrow\quad
3^k y_a(j)+B(F)\equiv2^V\pmod{2^{V+1}}.                  \tag{6}
\]

**Outcome of this supporting attempt:** (6) restates the existing exact
word condition. Two bounded endpoint slacks do not, in this derivation,
force its failure or impose a charge restriction. A completed charged
block entered at slack at most seven has internal total at most seven
and guarded crossing at most seven, so it adds at most fourteen inverse
bits; this bounds local refinement size, not the number of zero
refinements. Gaps between such blocks and the full incoming prefix remain
unbounded. No new source budget follows, and nested refinements cannot
be multiplied as independent frequencies.
