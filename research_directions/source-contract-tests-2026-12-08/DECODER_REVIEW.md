# Independent internal review of the finite decoder obstruction

Date: 8 December 2026.

## Finding

The mathematical statements in `FINITE_DECODER_OBSTRUCTION.md` are correct
under their stated hypotheses. I found no proof correction to request.
The endpoint-free local coordinate, terminal oddness, parameter-cylinder
count, original-target guard, and fixed-length quantifiers were checked
separately. This is internal assistant review, not external peer review or
formal verification.

The conclusion has the intended limited scope: no fixed finite switch
pattern is forbidden throughout the certified parameter progression, and
there is no uniform constant bound on local rejecting depth. This does not
supply a critical-total survivor, prove passage through a parameter-dependent
number of slots, or rule out a global source-dependent completion argument.

## 1. Rescaling the established source isometry

For `u(j)=2+2^53*j`, the established checkpoint isometry gives

\[
v_2(H(j)-H(k))=53+v_2(j-k).
\]

The successive definitions `z=H/2`,
`x=(3^16*z+B_P)/2^51`, and `h=(x+5)/2` divide the differences by
exactly `2^53`; the multiplier `3^16` is odd. Thus

\[
v_2(h(j)-h(k))=v_2(j-k).
\]

At each finite precision this gives a well-defined injection of a finite
residue ring into itself, hence a permutation. Surjectivity of the ordinary
integer map onto all ordinary integers is not needed or asserted.
Compatibility of these finite permutations gives the stated dyadic
bijection. Ordinary nonnegative representatives of each parameter cylinder
provide infinitely many actual residual sources.

## 2. Pair actualness and the cylinder count

Direct affine composition gives

\[
x'=(9x+5+2\epsilon)/8,
\qquad h'=(9h+\epsilon)/8.
\]

For odd `x`, the accepted residues are exactly `x=11 mod16` for
`epsilon=0` and `x=9 mod16` for `epsilon=1`. These give valuations
`(1,2)` and `(2,1)`, respectively, with an odd terminal state. Integrality
of the transformed `h'` therefore supplies the full pair actualness;
ordinary integrality of `x'` alone would not suffice.

Iteration gives

\[
8^q h_q=9^q h_0+
 \sum_{i=0}^{q-1}\epsilon_i9^{q-1-i}8^i.
\]

The divisibility condition can be peeled one slot at a time, so it implies
integrality at every intermediate pair. The first differing bit of two
patterns has exact dyadic valuation `3i` in their numerator difference;
later terms cannot cancel it. Hence each pattern has a different class
modulo `8^q`. The parameter permutation transfers those `2^q` classes
exactly, giving density `2^q/8^q=4^(-q)`. This is residue-class density,
not independence or a probability law along a fixed actual orbit.

## 3. The full decoder, including its extra oddness bit

I independently recomputed the ordered concatenation identity. After the
actual prefix, `q` base slots, and a fixed trailing word `W` of length
`ell`, total `v`, and numerator `C`, the initial decoder coordinate is

\[
\Theta_0\equiv-9h+
 2^{3q-1}3^{2-2q-\ell}
 (2^vY+5\cdot3^\ell-C)\pmod{2^{3q+v}}.
\]

For nonempty `W`, its total is positive and its numerator is odd, making
the parenthesis even. For empty `W`, the parenthesis is `Y+5`, again even
because `Y` is odd. Therefore the correction is divisible by `2^(3q)`.
This proves the trailing-word independence of all `q` active local rounds,
without changing the interpolation base.

After those rounds the remainder is

\[
\Theta_q\equiv
 \frac9{3^\ell}\frac{2^vY-3^\ell x_q-C}{2}\pmod{2^v}.
\]

Vanishing is equivalent to divisibility of the unhalved numerator by
`2^(v+1)`, not merely `2^v`. Thus the final test retains terminal oddness.
When `v=0`, the modulus is one and the remainder condition is automatic,
as it should be for an already actual slot prefix. Exact equality to the
particular endpoint `Y` remains a separate condition in all cases.

## 4. Original target and quantifiers

At the start of the slots, `Gamma_p>24`. A complete pair multiplies its
coefficient by `9/8`. A `(1,2)` pair never falls below its starting
coefficient; a `(2,1)` pair can fall only to `3/4` of that coefficient.
The intermediate shortcut multipliers give the same minimum. Consequently
every slot state has coefficient greater than `18` relative to its own
original `N`, and the nonnegative affine offset gives the original-target
guard directly. No long-horizon extension of the carry/barrier equivalence
is used.

For a fixed arbitrary valuation word of total `w`, the cruder minimum
coefficient `Gamma_p/2^w` suffices. The stated size condition
`L>=163+2w` is valid since `(3/2)^(2w)>2^w` for positive `w`.

The proved quantifier is “for every fixed finite pattern, infinitely many
ordinary parameters realize it.” It cannot be exchanged with the source-
dependent diagonal `q=q(L(r))`. The note preserves this distinction and
explicitly leaves the terminal cell, critical total, remaining middle,
and exhaustive coverage hypotheses unresolved. The locally constructed
prefixes need not satisfy those global hypotheses later.

## 5. Computations actually performed

I ran `verify_decoder.py` with its default output captured in memory; it
passed **66,371 assertions**. Its terminal controls contained 1,792 full
decoder instances: 832 local rejections, 248 terminal passes, and 712
terminal rejections. The reviewed driver SHA-256 is

`b66213254fe620a03a9ec800796ab971d5b2d1d73d984a4af53b06faed81e336`.

I also ran a separate exact-integer checker that did not import the
component's decoder or modular-source helpers. It independently summed
ordered numerators, computed actual valuations directly from small positive
odd integers, and compared them to the full decoder congruence:

| Independent control | Range and result |
|---|---|
| Local coordinate and actual pair decoding | All 256 odd sources `1<=x<=511`; `q=1,...,4`; tails `()`, `(1)`, `(2)`, `(3)`, `(2,1)`, `(4,1,3)`; odd `Y` equal to `1`, `17`, and `2^65+1`: **18,432 cases passed**. |
| Terminal remainder versus direct exact trailing valuations | **1,512 cases passed**, including 510 exact trailing words and 1,002 inexact trailing words. |
| Every intermediate shortcut coefficient | All **126 binary patterns** with `1<=q<=6`; minimum multiplier at least `3/4`, final multiplier exactly `(9/8)^q`. |

These checks include the empty-tail modulus-one boundary. The ordinary
example `11 --(1,2)--> 13` distinguishes the extra oddness bit: a formal
following valuation one gives the even integer `20` and must reject,
while valuation three gives the exact odd state `5` and passes.

The computations corroborate the written identities and boundary
conventions. The infinite-cylinder and original-target statements rely on
the algebraic proofs. No enormous full residual source was constructed in
this review, and no historical research or Lean suite was replayed.
