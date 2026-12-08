# Precision-constrained short vectors: the exact odd-coefficient obstruction

Date: 8 December 2026. Inputs are the frozen component
`research_directions/source-cofactor-relations-2026-12-08/` at
`cba54f8743c93f79a779454a1b716afacc4784ce`, especially
`NEXT_SOURCE_STEP.md` and `arithmetic/SMALL_COMBINATION_CERTIFICATE.md`.
The separate weighted-lattice equality is recorded in
`research_directions/precision-constrained-lattice-2026-12-08/arithmetic/PRECISION_CONSTRAINED_LATTICE.md`.

**Outcome.** Once the precision-constrained endpoint rows generate the
full source congruence lattice, their integer geometry depends only on
the incoming source power and the requested precision. A standard
pigeonhole construction gives a nonzero vector of square-root scale,
but does not ensure an odd source coefficient. The sharp universal
bound with that parity condition is much larger: for precision B>=3 it
has reduced bit height at most B-1, and this cannot be improved for
arbitrary odd residues. The extreme example is not an actual high-charge
source example at the retained precision scale. Under the original
source horizon, the standard square-root vector is automatically
nonzero as an exponential expression. These facts isolate the missing
source-dependent height selection; they prove no charge upper bound.

## 1. The precise lattice interface

Retain the prescribed source

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad
z=(3^{L+2}+13)/128,\quad N=2^L-1,
\]

the shortcut clock beginning at 2z, the actual odd checkpoints,
the fixed prefix of length p=16 and total 51, and

\[
n=\lfloor17L/8\rfloor,\quad m=n-16,\quad
q=16+\lfloor3m/4\rfloor,\qquad
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,
\quad\kappa=\log_2 3.
\]

At an anchor `p<=a`, let `E=3^R`, `R=L+a+2`, and retain
`M_i=C_i-2^(S_i+7)` with the original cofactor recurrence beginning
at `C_0=13`. For every complete endpoint `a+i<=q`, put

\[
v_i=(3^i,M_{a+i}),\qquad P_i=S_{a+i}+8.
\]

Terminal oddness gives `2^(P_i) | 3^i E+M_(a+i)`.
At a requested integer precision B, the allowed row coefficients
are multiples of `2^max(0,B-P_i)`. Thus the weighted row lattice
is contained in

\[
\mathcal L_B(E)=\{(A,D)\in\mathbb Z^2:AE+D\equiv0\pmod{2^B}\}.
\tag{1}
\]

The parallel equality theorem uses **all prefix endpoints including
the incoming one**, a valuation one at step `l+1`, and
`P_l<=B<=P_K`. Under those conditions it proves equality with (1).
The geometric results below concern (1) itself. Their interpretation
as endpoint combinations retains all hypotheses of that equality.

For odd A, D is odd. If an odd common divisor g divides A and D,
then `(A/g,D/g)` remains in (1), since g is invertible modulo `2^B`.
Under the equality theorem it therefore has another row representation
whose coefficient-weighted precision is at least B. This is an
existence assertion about a new representation; it need not result
from dividing the old row coefficients by g.

Consequently, at fixed a and B, the minimum reduced bit height is
exactly the minimum of

\[
H=\max\{2,\operatorname{bitlength}|A|,
                 \operatorname{bitlength}|D|\}
\tag{2}
\]

over primitive odd pairs in (1). Adding more generating rows at this
same precision cannot change that minimum after equality has been
reached. Additional charge might constrain the actual values of a,
B or E, but it is not a further lattice index at the fixed pair (a,B).

The sufficient arithmetic certificate is

\[
B\ge C H(r+2),\qquad C=1672036692832000.
\tag{3}
\]

The required small height is measured after reduction. Neither the
number of rows nor the determinant `2^B` supplies (3).

## 2. What ordinary pigeonholing proves, including its integer boundaries

### Proposition 1. A square-root vector without a parity guarantee

For every odd integer E and every integer `B>=2`, there are integers
A,D satisfying

\[
1\le A\le2^{\lfloor B/2\rfloor},\qquad
0<|D|<2^{\lceil B/2\rceil},\qquad
AE+D\equiv0\pmod{2^B}.                              \tag{4}
\]

**Proof.** Let `M=2^B`, `Q=2^floor(B/2)` and
`W=2^ceil(B/2)`, so `QW=M`. Partition the integer residues
`0,...,M-1` into the Q disjoint consecutive bins of width W.
The Q+1 residues `jE mod M`, `0<=j<=Q`, place two indices
`i<j` in one bin. Write their representatives as `r_i,r_j`.
Set `A=j-i` and `D=r_i-r_j`. Then (4) follows. The residues
are distinct because E is a unit and `0<j-i<=Q<M`, so D is
nonzero. In particular this construction does not permit A=0. QED.

If A is odd, its upper bound in (4) is an even integer, so
`A<2^floor(B/2)`. The pair then has
`H<=max(2,ceil(B/2))`, also after odd-factor reduction.
This upper bound is far weaker than (3). It does not assert that
special source data cannot produce a much shorter vector.

If A is even, set `t=v_2(A)`. Since `t<B`, congruence (4) and
odd E force `v_2(D)=t`. Division by `2^t` yields an odd pair at
precision `B'=B-t`, with

\[
B'\ge\lceil B/2\rceil,\qquad
H\le\max\{2,\lceil B/2\rceil-t\}.                  \tag{5}
\]

For the height inequality, when `t<floor(B/2)` the odd reduced
A is strictly below the corresponding power-of-two bound. The only
remaining possibility is odd B with `t=floor(B/2)`, in which
case both reduced coordinates have absolute value one. When B is
even that remaining case is impossible, because the nonzero reduced
D would have absolute value less than one.

The loss of t precision bits must remain explicit. Even coordinates
do not imply that the original row coefficients are all divisible
by `2^t`. The parallel weighted-lattice theorem supplies a new
representation at B' only when its precision-range hypotheses still
hold, in particular `B'>=P_l`. The sufficient condition
`ceil(B/2)>=P_l` ensures that lower endpoint. The original precision
B cannot simply be retained through this division.

## 3. The sharp universal bound with an odd source coefficient

### Theorem 2. Exact worst-case norm

For `B>=3`, put `M=2^B`. For every odd E there is a primitive
odd pair `(A,D)` in (1) such that

\[
\max(|A|,|D|)\le M/4+1.                              \tag{6}
\]

The bound is attained for `E=M/2+1`: its minimum odd-pair norm is
exactly `M/4+1`, and its minimum reduced bit height is exactly

\[
\boxed{H_{\min}=B-1.}                               \tag{7}
\]

**Proof of the upper bound.** Write `Q=M/4`, which is even for
`B>=3`. The odd residue classes represented by integers of absolute
value at most `Q+1` form a set S of size `Q+2`. They are distinct
modulo M, and there are exactly `M/2=2Q` odd residue classes.
Multiplication by odd E permutes those classes. The sets ES and
`-S` each have size `Q+2`, so they intersect. An intersection
gives (6). Dividing by the odd common factor preserves both the
congruence and the bound, and gives a primitive pair.

**Sharpness.** For odd A and `E=M/2+1`, one has
`EA congruent to M/2+A modulo M`. If
`|A|<=Q-1`, then every D in the required residue class has

\[
|D|\ge M/2-|A|\ge Q+1.
\]

An odd A outside that interval already has `|A|>=Q+1`.
The pair

\[
A=Q-1,\qquad D=Q+1
\]

attains the lower bound and is primitive, since the two odd entries
differ by two. Its maximum is `2^(B-2)+1`, of bit length B-1.
Every odd common-factor reduction remains a member of (1), so
reduction cannot evade the lower bound. This proves (7). QED.

There is nevertheless a tiny **even** vector `(2,-2)` in this
same lattice. Dividing it by two gives `(1,-1)`, for which

\[
v_2(E-1)=B-1.
\]

Thus one precision bit really is lost. At precision B the least
odd height is B-1; at precision B-1 a pair of height two exists.
This is an explicit parity and precision obstruction, not a volume
heuristic or an independence assumption.

### Scope of this counterexample

The example is a free odd residue, not a high-charge prescribed
source prefix. For `B>=4` it is a power of three modulo `2^B`,
but the least positive exponent realizing it is `2^(B-3)`.
Indeed the elementary factorization identity gives

\[
v_2(3^R-1)=2+v_2(R)\quad\hbox{for even }R.
\]

The required residue has valuation B-1, so `v_2(R)=B-3`;
conversely the exponent `2^(B-3)` has exactly that residue.
This relation has B logarithmic in R, rather than the large
precision scale under investigation. At a retained shallow anchor
`delta_a<=9`, for example,

\[
P_0=S_a+8>\kappa R-L-9
             \ge(\kappa-1)R+9>R/2+9.
\]

Consequently the free example does not establish a failure of
short-vector selection for actual shallow source anchors. It proves
that a method using only the unrestricted odd-residue lattice and
its generator count cannot promise a better universal height bound.
Additional source arithmetic is a possible way around it.

## 4. Exact-zero expressions and the original source cut

The congruence lattice always contains `(1,-E)`. Under weighted
lattice equality, this pair has a coefficient representation at
every admissible B. Thus exact-zero combinations are not excluded
by actualness, odd A or the lattice equality. Their reduced height
is `bitlength(3^R)>R`.

The square-root construction has a useful stronger restriction in
the retained source range.

### Lemma 3. The pigeonhole vector is nonzero as an exponential expression

Assume the source, horizon and selected guards above, so
`B<=U_q+8`. Every pair furnished by Proposition 1 satisfies
`AE+D!=0`.

**Proof.** The exact horizon gives

\[
q\le51L/32+4,\qquad R=L+a+2\ge L+18.
\]

The integer comparisons `3^5<2^8` and `3^12>2^19` give
`19/12<kappa<8/5`. Therefore

\[
\begin{aligned}
B&\le U_q+8
   <\kappa(83L/32+6)-L+1
   <(63/20)L+53/5,\\
B+1&<(63/20)L+58/5
       <(19/6)(L+18)
       <2\kappa R.
\end{aligned}                                                   \tag{8}
\]

The middle positive difference is exactly `L/60+227/5`.
Thus `ceil(B/2)<kappa R`, so Proposition 1 gives
`|D|<2^ceil(B/2)<3^R`. Since A is a nonzero integer,
`|AE|>=3^R>|D|`, proving the assertion. Common-factor reduction
does not change nonvanishing. QED.

This removes the zero-expression exception for this particular
geometric construction. It does not supply odd A at precision B
or improve the height guarantee to the certificate scale. A free
example such as E=1 has the zero vector `(1,-1)` in the small box;
the retained source and cut are essential to Lemma 3.

## 5. A substantive extra source property would have to control digits or height

Under weighted-lattice equality, the exact remaining condition is
that the primitive odd part of (1) meets the box allowed by (3).
For fixed a and B, endpoint multiplicity adds no new index or
independent congruence to that statement. A successful high-charge
argument must therefore prove an additional restriction on the
actual source residue or on a specifically constructed combination.

One concrete sufficient additional property is especially transparent.
Let `h=floor(B/(C(r+2)))>=2`. If high actual charge and the full
retained endpoint contract forced the balanced residue of `3^R`
modulo `2^B` to have absolute value less than `2^h`, then A=1
and its negative balanced residue D would give a certificate.
The weighted-lattice equality realizes that primitive pair with
guaranteed precision at least B. In binary terms, this property
forces the upper B-h bits of the residue to be all zero or all
one. The analogous statement for a specifically bounded odd
multiplier is more flexible.

This proposed digit restriction is **not proved**. It is stronger
than merely knowing the endpoint source congruence, the common
inverse slope, many actual zero refinements, large incoming carry,
or many generators for the same lattice. Establishing it from
charge would be new arithmetic information. The present note
records a precise target and the limitations of generic geometry;
it does not turn that target into a source occupation theorem.

## 6. Verification scope

`verify_odd_selection.py` supplies focused exact controls of the
pigeonhole construction, parity loss, sharp counterexample,
power-of-three residue scope, integer rounding and source-cut
nonvanishing inequalities. The uniform claims are proved above;
finite tests do not establish them by sampling. The controls use
only bounded modular powers for large exponent-pattern examples
and do not materialize a full nonbase source. No frozen component,
shared report, Git state, historical suite or Lean development is
changed or replayed.
