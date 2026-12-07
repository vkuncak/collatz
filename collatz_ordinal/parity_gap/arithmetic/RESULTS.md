# Late repetitions and a cumulative description bound for the actual tail

The new result extends the previous repetition theorem from the start of
the canonical tail to **every actual prefix**. Before the first global
coefficient crossing, it applies to contracting as well as expanding
words. Consequently, an actual tail assembled from a fixed number of
repeated words of polynomial total length must produce descent, with an
effective cutoff in the residual index. Independently of whether descent
ever occurs, the first `3^r-3` tail bits have a proved lower bound on
their number of constant runs and on every repeated-block description.

This does not establish that the actual tail has such a description. The
direct logarithmic-form approach also has a precise limitation: the
height of the target used for a later all-odd run is at least linear in
the preceding prefix length. The estimate therefore gives a cumulative
description bound, rather than the missing cumulative odd-count bound.

All logarithms below are natural. The only new external input is the
original introductory bound in Yu (1994), audited in `SOURCES.md`.

## 1. Setup and an exact repetition test

Use the shortcut map

\[
T(z)=\begin{cases}(3z+1)/2&z\text{ odd},\\z/2&z\text{ even}.
\end{cases}
\]

For an integer `r>=1`, put

\[
L=2\cdot3^r+1,\quad N=2^L-1,\quad n=L+2,\quad
c=\begin{cases}29&r\text{ odd},\\13&r\text{ even},\end{cases}
\quad H=\frac{3^n+c}{64}.
\]

The canonical actual prefix from `N` to `H` has length `L+6` and
`L+2` odd steps. It has no coefficient crossing. These facts are proved
in `../../actual_parity/forward_bounds/FORWARD_BOUNDS.md`.

Let `P` be the first `q>=0` actual tail bits, with `a` odd bits and
ordered offset `beta_P`. Thus

\[
y=T^q(H)=\frac{3^aH+\beta_P}{2^q}.
\tag{1}
\]

For any nonempty binary word `V`, let `p=|V|>=1`, let `s` be its
odd count, and write

\[
F_V(z)=\frac{3^sz+\beta_V}{2^p},\qquad D=3^s-2^p.
\tag{2}
\]

Here `D` is an odd nonzero integer. The word need not be expanding.
Its offset is nonnegative and satisfies

\[
0\le\beta_V\le2^{p-s}(3^s-2^s)<3^p.
\tag{3}
\]

The upper bound follows by exchanging adjacent `10` for `01`, which
increases the ordered offset. The maximum has all zeroes before all
ones. The same bound gives `0<=beta_P<3^q`, including the empty prefix.

**Exact repetition lemma.** If `Dy+beta_V` is nonzero, the number of
initial complete copies of `V` in the actual parity sequence at `y`
is exactly

\[
\left\lfloor\frac{v_2(Dy+\beta_V)}p\right\rfloor.
\tag{4}
\]

In particular, if the actual continuation begins with `V^k`, then
`kp<=v_2(Dy+beta_V)`.

**Proof.** Iteration of (2) gives

\[
F_{V^k}(y)=
\frac{3^{ks}(Dy+\beta_V)-2^{kp}\beta_V}{2^{kp}D}.
\tag{5}
\]

The numerator is automatically divisible by `D`, by the difference
of powers identity. Since both `D` and `3` are odd, it is divisible by
`2^(kp)` exactly when `Dy+beta_V` is. For an integer initial value,
integrality of the affine endpoint of a specified word is equivalent
to all its parity guards: reduction modulo two determines the first
bit, and removing that first step proves the remaining guards by
induction. Thus (5) characterizes the actual word, not merely a formal
affine composition. Applying this to each `k` proves (4). The
nonzero condition is essential: `y=1,V=10` gives an actual fixed
point of the word and infinitely many copies. `square`

For later use define the integer

\[
C=D(c3^a+64\beta_P)+64\,2^q\beta_V.
\tag{6}
\]

It is odd, so in particular it is nonzero, and

\[
D3^{n+a}+C=2^{q+6}(Dy+\beta_V).
\tag{7}
\]

All signs of `D` and `C` are allowed in this identity.

## 2. A uniform estimate after an arbitrary actual prefix

**Late repetition theorem.** Suppose `Dy+beta_V!=0` and the actual
continuation after `P` begins with `V^k`, where `k>=1`. Then

\[
\boxed{
q+kp+6<2\cdot10^{16}(q+p)
                 \bigl(r+1+\log(q+1)\bigr).
}
\tag{8}
\]

No no-crossing assumption is required for this theorem itself. Its
only exclusion is the exact affine fixed point of `V`.

**Proof.** First, `|D|<3^p`, and (3), `a<=q`, and `c<=29` give

\[
\max(|D|,|C|)<157\,3^{q+p}<2^{2(q+p)+8}.
\tag{9}
\]

Apply the introductory theorem on printed pp.241--242 of Yu (1994)
at the prime two to

\[
(\alpha_1,\alpha_2)=(3,-D/C),\qquad
(b_1,b_2)=(n+a,1).
\]

The bases are nonzero rational dyadic units. The global and local
degrees are one. The powered product differs from one by (7) and
the hypothesis, and

\[
\Xi=v_2\bigl(3^{n+a}(-D/C)-1\bigr)
    =v_2(D3^{n+a}+C).
\tag{10}
\]

Choose `h_1=2` and `h_2=2(q+p)+8`. Inequality (9) bounds the
logarithmic height of the second base, even after reduction of the
fraction. Its principal complex logarithm has modulus at most
`log(max(|D|,|C|))+pi`, so its modulus divided by ten is also below
`h_2`. All other height and ordering conditions hold. The last
exponent is one; therefore the refinement in Yu's original statement
allows `h'=2`.

The coefficient is consequently

\[
\Phi=22000\left(\frac{28.5}{\sqrt{\log2}}\right)^6
                  2h_2\log40
      <K_0h_2,
\qquad K_0=22000\cdot41^6\cdot8
          =836018346416000.
\tag{11}
\]

Here `log2>1/2`, `28.5*sqrt(2)<41`, and `log40<4` justify the
integer majorant. The exponent maximum in Yu is `B=n+a>=9`.
Since `n<=3^(r+1)` and `a<=q`,

\[
\log(n+a)\le\log(n(q+1))
 <2(r+1)+\log(q+1)
 \le2\bigl(r+1+\log(q+1)\bigr).
\]

Finally, `h_2<=10(q+p)`, because `q+p>=1`. Yu therefore yields

\[
\Xi<20K_0(q+p)\bigl(r+1+\log(q+1)\bigr),
\qquad
20K_0=16720366928320000<2\cdot10^{16}.
\]

Combining (4), (7), and (10) proves (8). `square`

## 3. First noncrossing removes the fixed-point exception for short words

Let `s_t` be the odd count among the first `t` actual steps from `N`.
A global coefficient crossing means `3^(s_t)<2^t`. If no such crossing
has occurred through the start of `V`, its current value satisfies
`y>=N`: the full affine multiplier is at least one and its offset is
nonnegative.

**Fixed-point exclusion.** At such a start, every word with

\[
1\le p\le\lfloor L/2\rfloor
\tag{12}
\]

satisfies `Dy+beta_V!=0`.

**Proof.** If `D>0`, positivity of `y` and nonnegativity of the
offset settle it. If `D<0`, a positive affine fixed point would be

\[
y=\frac{\beta_V}{2^p-3^s}\le\beta_V<3^p
 \le3^{(L-1)/2}<2^{L-1}<N,
\]

contradicting `y>=N`. If the offset is zero, the only fixed point
is zero and the same exclusion holds. `square`

Thus (8) applies to **all** short repeated words in a no-crossing
tail. The gain from first noncrossing here is a rigorous nonvanishing
condition; it does not reduce the height in (9).

## 4. A cumulative bound for repeated-block descriptions

Suppose the first `Q>=1` actual tail bits have a description

\[
W=V_1^{k_1}V_2^{k_2}\cdots V_J^{k_J},\qquad
J\ge1,\quad k_i\ge1,\quad
1\le p_i=|V_i|\le\lfloor L/2\rfloor.
\tag{13}
\]

Define its **total base-word length** `S=sum_i p_i`. The words may
depend on `r`, may be different from one another, and may have either
sign of affine expansion. No eventual repetition is assumed.

**Cumulative description theorem.** If there has been no global
coefficient crossing through this tail, then

\[
\boxed{
Q<S\left[2\cdot10^{16}
       \bigl(r+1+\log(Q+1)\bigr)\right]^J.
}
\tag{14}
\]

**Proof.** Put `q_0=0`, `q_i=sum_{j<=i} k_j p_j`, and
`U=2*10^16(r+1+log(Q+1))>1`. At the start of each block the
fixed-point exclusion applies. By (8),

\[
q_i+6<U(q_{i-1}+p_i),\qquad i=1,\ldots,J.
\]

Iteration gives

\[
Q=q_J<\sum_{i=1}^J U^{J-i+1}p_i\le U^JS,
\]

which proves (14). `square`

For the intended window `Q=4L=8*3^r+4`, we have
`log(Q+1)<4(r+1)` for all `r>=1`. For example,
`Q+1<3^(2r+2)` holds at `r=1` and propagates because its left
side grows by less than a factor three and its right side by nine.
Thus (14) specializes to

\[
\boxed{
4L<S\,[10^{17}(r+1)]^J
\quad\text{if no crossing occurs through this window}.
}
\tag{15}
\]

For a polynomial bound on `S`, this forces the number of blocks to
grow at least on the scale `r/log r` in any hypothetical no-crossing
family. In particular, a fixed number of repeated blocks cannot
cover such a tail with polynomial total base-word length.

### An unconditional complexity bound for the actual prefix

There is a window to which (14) applies without assuming the absence
of a crossing. For `r>=2`, put

\[
Q_r=3^r-3.
\]

No coefficient crossing can occur in these first `Q_r` tail steps,
irrespective of their odd count. Indeed, writing `x=3^r`, even the
smallest possible coefficient at the end of the window is greater
than one, since

\[
3^{L+2}=27\,9^x>16\,8^x
       =2^{L+6+Q_r}.
\tag{16}
\]

The same comparison applies at every earlier tail step. Furthermore,
every base word in a description of these `Q_r` bits automatically
has length at most `Q_r<floor(L/2)`. Since
`log(Q_r+1)<2r`, (14) proves, unconditionally,

\[
\boxed{
3^r-3<S[6\cdot10^{16}(r+1)]^J
\quad\text{for every repeated-block description of this actual prefix}.
}
\tag{17}
\]

In particular, its number `J` of maximal constant parity runs satisfies

\[
\boxed{3^r-3<J[6\cdot10^{16}(r+1)]^J.}
\tag{18}
\]

Here each base word is a single bit, so `S=J`. Taking logarithms
shows that this run count is at least on the scale `r/log r` as
`r` grows. For example, when `J<=r`, an explicit lower bound is
`J>((r-1)log3-log r)/log(6*10^16(r+1))`; when `J>r` the stated
asymptotic conclusion is immediate. This is a cumulative fact about
the actual forward family, though it is far weaker than an odd-density
estimate in a window of length proportional to `3^r`.

### An effective sufficient forward structural condition

Fix integers `C>=1`, `d>=0`, and `J>=1`. Suppose the actual `4L`
tail has a description with at most `J` blocks and total base-word
length at most `C(r+1)^d`. If

\[
\boxed{
8\cdot3^r\ge C\,10^{17J}(r+1)^{d+J},
}
\tag{19}
\]

then the trajectory has an actual descent below `N` by step
`5L+6`.

To see this, (19) already implies
`S<=C(r+1)^d<3^r=floor(L/2)`, since `J>=1`. Thus the word-length
condition in (13) is automatic. Inequality (15) contradicts (19),
so a coefficient crossing occurs by that deadline. Its odd count
is less than `4L`: indeed

\[
3^{4L}>2^{6L}\ge2^{5L+6}\qquad(L\ge7).
\]

The previously proved first-crossing size bound, including its exact
`r=2,3` controls, therefore makes that crossing an actual descent.
The case `r=1` already descends unconditionally. This last conversion
uses the same audited Rhin input as
`../../actual_parity/forward_bounds/FORWARD_BOUNDS.md`, not a new
assertion that coefficient contraction alone always implies descent.

There is a finite exact algorithm for a cutoff valid for all larger
indices. Set `m=d+J`, start with `R>=max(1,m)`, and increase `R`
until (19) holds. It then holds for every `r>=R`, because

\[
(r+2)^m<3(r+1)^m\qquad(r\ge m).
\]

For completeness, expanding `(1+1/(r+1))^m` bounds it by
`sum_{j=0}^m 1/j!<3`. The exact checker records several such
cutoffs. This is a sufficient structural theorem; no claim is made
that its description hypothesis holds for all residual indices.

## 5. Why the direct late-run estimate does not give odd-count balance

The height loss is not solely an artifact of the loose upper bound
in (9). Take `V=1`. Then `p=s=D=beta_V=1`, and the second Yu base
is exactly `-1/C`, with

\[
C=c3^a+64\beta_P+64\,2^q>2^{q+6}.
\]

There is no common factor to cancel with the numerator one. Its
logarithmic absolute height therefore satisfies

\[
\boxed{h(-1/C)=\log C>(q+6)\log2.}
\tag{20}
\]

This is true for every prefix, including those before the first
coefficient crossing. In this two-logarithm representation, the
late-run height cannot be bounded solely by `O(r)` independently
of `q`. The estimate in (8) permits a late run of length comparable
to its preceding prefix times a large logarithmic factor. Summing
it over unrestricted runs consequently does not yield
`a_(4L)<=floor(17L/8)`, or guarantee any coefficient crossing.

Equations (14), (15), and (19) identify exactly what additional structural
input would make this approach decisive: a sufficiently short
description of the actual long tail in repeated blocks. They also
explain why the start-of-tail theorem cannot simply be reapplied
with its original constant at every later checkpoint.

## 6. Exact controls and scope

`verify_arithmetic.py` imports no repository code and uses no
floating-point arithmetic. Its receipt records:

- exhaustive affine-integrality versus actual-parity checks for
  small positive inputs and every word through length seven;
- the exact signed identity (7), the exact repetition count (4),
  and the fixed-point exclusion for actual prefixes at `r=1,...,8`;
- modular controls of late prefixes for `r=9,...,128`, without
  materializing the exponentially large canonical checkpoints;
- the no-crossing window and the actual run counts for `r=2,...,8`;
- the integer coefficient majorant, the height bounds, and finite
  effective cutoffs from (19).

The checks validate the finite arithmetic and guards. The uniform
inequality additionally depends on Yu's theorem; the uniform descent
conversion additionally depends on the earlier Rhin theorem. Neither
the experiments nor the description bound proves the remaining
all-index actual-tail balance assertion.
