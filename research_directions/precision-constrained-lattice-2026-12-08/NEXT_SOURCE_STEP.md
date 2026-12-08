# The remaining source-dependent height selection

Date: 8 December 2026. Parent: [PR #38](https://github.com/vkuncak/collatz/pull/38),
published at `0e3e9c06777035cccd206d6218cc34d20705dec0`.

The new lattice theorem identifies exactly which coefficient pairs preserve
a prescribed binary precision. It does not prove the source weight bound.
This note specifies how that theorem applies to any failure of the current
cutoff-nine budget and what further implication would give a contradiction.

## 1. Retained source and endpoint scope

Keep the source, original target, shortcut clock, full initial cofactor,
prefix, original block partition, guards and horizon from the
[parent source task](../source-cofactor-relations-2026-12-08/NEXT_SOURCE_STEP.md):

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
z_j=(3^{L+2}+13)/128,\quad N=2^L-1,
\]
\[
C_0=13,\quad C_{i+1}=3C_i+2^{S_i+7},\quad
M_i=C_i-2^{S_i+7},\quad
U_i=\lfloor(L+i+2)\log_2 3\rfloor-L-7,
\]
\[
p=16,\quad S_p=51,\quad n=\lfloor17L/8\rfloor,\quad
m=n-p,\quad d=\lfloor3m/4\rfloor,\quad q=p+d.
\]

The shortcut clock starts at `2z_j`; the odd checkpoint `y_i` has time
`1+S_i`. The cutoff-nine weight `W_(<=9)` includes original charged blocks
with entry slack at most nine and the exact final truncated charge. Its
six possible nonzero weights are
`(100304,79648,58048,44592,20652,12821)`.

The source budget only needs to hold for the actual prefixes whose actual
continuation to n satisfies the full retained feasible, critical-total,
strict-loss central-endpoint contract. A guard through q does not assert
that future contract, or a guard at q+1. The exact final charge remains
in the task; it is not replaced by an assumed guarded final crossing.

The frozen cutoff theorem proves that `W_(<=9)<=2100m` contradicts that
retained failure contract when `m>=658614`. All nonbase prescribed
parameters exceed this size threshold. This is a sufficient condition;
the weight inequality itself remains unproved. The separate cutoff-seven
target `W_(<=7)<=1500m` counts a different class.

## 2. A weight violation supplies eligible early anchors

Call a counted charged anchor **eligible** if `a<=q-25`. Its entry slack
is at most nine, and the guards through q include its next 25 steps.

### Lemma 1. Terminal charge cannot contain a weight violation

If `W_(<=9)>2100m`, the number of eligible anchors is at least

\[
\boxed{\max\!\left(0,
 \left\lfloor\frac{2100m}{100304}\right\rfloor+1-25\right).}
\tag{1}
\]

In particular an eligible anchor exists for `m>=1195`, and hence in
every case with `m>=658614` addressed by the current sufficient ledger.
At the latter threshold (1) is 13,764.

**Proof.** Each counted block has weight at most 100304, so a strict
violation requires at least `floor(2100m/100304)+1` counted blocks.
Their anchors are distinct integers in `[p,q]`. Only 25 possible anchors
lie in `{q-24,...,q}`; all other counted anchors are eligible. This
counts the possible final truncated block once, by its original anchor,
without requiring its unseen crossing to be guarded. Finally
`25*100304=2507600<2100*1195=2509500`. QED.

For each eligible anchor a, the inherited
[guarded-window theorem](../source-cofactor-relations-2026-12-08/strategy/BOUNDED_ODD_GCD.md)
gives a valuation one among its next 25 letters: their total is at most
49, whereas 25 letters all at least two would have total at least 50.
Choose an index `0<=l<25` for such a letter and put `K=q-a`.
With local precisions

\[
P_i=S_{a+i}+8\qquad(0\le i\le K),
\]

the new exact lattice theorem applies at every integer precision
`P_l<=B<=P_K`. Only the weighted rows at `a`, `a+l`, `a+l+1`, and q
are needed to represent any pair in the congruence lattice. This is
applicability of the lattice description, not an estimate for the
height of any pair or for the number of charged blocks.

## 3. The direct pair form of the arithmetic certificate

Let

\[
\mathcal K=1672036692832000.
\]

The parent certificate has the following direct consequence. For any
actual anchor `p<=a<=q`, odd integers u,v, and integer B with
`1<=B<=S_q+8`, suppose the q guard holds and

\[
v+3^{L+a+2}u\equiv0\pmod{2^B}.
\]

Set `g=gcd(|u|,|v|)` and
`H=max(2,bitlength(|u/g|),bitlength(|v/g|))`. Then

\[
\boxed{B<\mathcal K H(r+2).}                     \tag{2}
\]

**Derivation.** The proof of the parent's
[nonzero combination bound](../source-cofactor-relations-2026-12-08/arithmetic/SMALL_COMBINATION_CERTIFICATE.md)
uses only the odd reduced pair, `R=L+a+2`, the displayed divisibility,
and `R<3^(r+2)`. Thus it applies unchanged if `u*3^R+v` is nonzero.
If this expression is zero, reduction gives
`(|u/g|,|v/g|)=(1,3^R)`, so `H>R>=L`. The guard implies
`B<=S_q+8<=U_q+8<4L`, using the parent's horizon calculation. Since
`4L<mathcal K*H*(r+2)`, (2) follows in this case too.

This derivation does not assume a coefficient representation or claim
nonvanishing from actualness. It explicitly replaces the old
coefficient-minimum precision cap by the hypothesis `B<=S_q+8`.
A larger independently established valuation would need its own
precision cap or nonvanishing argument before using this zero-case proof.

## 4. A precise sufficient selection target

For an eligible anchor a and a precision `P_l<=B<=S_q+8`, let

\[
E_{a,B}=3^{L+a+2}\bmod 2^B,\qquad
H_B=\left\lfloor\frac{B}{\mathcal K(r+2)}\right\rfloor.
\]

One sufficient missing implication is:

> If an actual prescribed prefix belongs to the full retained endpoint
> failure case and `W_(<=9)>2100m`, then some eligible anchor a and some
> admissible B with `H_B>=2` admit coprime odd integers u,v such that
>
> \[
> |u|<2^{H_B},\qquad |v|<2^{H_B},\qquad
> v+E_{a,B}u\equiv0\pmod{2^B}.
> \tag{3}
> \]

This implication is **unproved**. If it were proved, (3) would contradict
(2), excluding a weight violation. The resulting weight budget would
then contradict the retained strict-loss endpoint case by the frozen
cutoff theorem. Neither implication about heavy charge is supplied by
the lattice equality.

The exact lattice theorem shows that (3) is equivalent to the existence
of an odd-source-coefficient endpoint combination at that precision and
reduced height. It also gives a constructive representation using at most
four rows. Coefficient size is unrestricted in that equivalence. There
is no assumption that prefix congruences are independent.

Choosing the final precision `B=S_q+8` is a possible research subcase,
not a reduction without loss of generality: the smallest available pair
can grow as B grows. Conversely, the large number of eligible anchors
in (1) does not establish (3). A counting argument would have to use
actual arithmetic information about their residues, with their
dependence retained.

## 5. What the next argument must add

The current geometric analysis does not turn lattice index into the
required tiny odd pair. Ordinary pigeonhole bounds operate at much
larger heights, and the parity restriction can itself obstruct the
usual short vector. The exact incoming source `C_0=13`, its ordinary
nonnegative parameter, or the full actual endpoint may provide further
information; an argument must show how that information and charge
force (3), or establish a different sufficient upper bound directly.

The work here closes this coefficientwise precision bookkeeping question
under the stated valuation-one hypothesis. It does not establish the
source occupation bound, the unrestricted central-band
contradiction, other bands and parameter classes, universal coverage,
or the Collatz conjecture. The numerical base trajectory and formal
word controls cannot substitute for those uniform implications.
