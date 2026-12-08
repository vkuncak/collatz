# Source exclusion of the marked family and the exact scope of bit forcing

Date: 8 December 2026. Frozen research parent:
`ce24e17e00c842717728ec060a246727d5655d84`; recovered report parent:
`6dd2c79f97bd6cc985b8e41a6120b04640120529`.

## 1. New conclusion and its limits

Every member of the frozen marked formal family is incompatible with
the actual prescribed source for its own nonbase parameter. The reason
is already visible before any mark: its initial run of valuation three
has length proportional to L, while the inherited actual-source
late-repetition theorem bounds this particular run by a constant times r.

Consequently, the desired nonzero inverse-bit conclusion **is proved on
this entire exponential formal family**. The offending bit occurs in
the common initial ramp. No choice of later marks, or any other positive
valuation extension, can repair it.

This is a new application of the already audited logarithmic-form
theorem, not a new estimate for logarithmic forms. It does not bound the
number of shallow entries in a general actual trajectory. In particular,
it does not prove the outstanding weighted budget, the retained endpoint
exclusion, or universal Collatz coverage. A family with a sufficiently
complicated initial ramp is not covered by the exclusion below.

## 2. Retained source, clock, and inherited theorem

Keep the source and original descent target

\[
r=4+2^{54}j,\quad j\ge0,\qquad L=2\cdot3^r+1,\qquad
N=2^L-1,\qquad z_j=(3^{L+2}+13)/128.
\]

The shortcut map sends an odd x to `(3x+1)/2` and an even x to
`x/2`. Its clock begins at `H=2z_j`, so the odd checkpoint y_i
has clock `v_i=1+S_i`. Retain the fixed actual valuation prefix

    P=(4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1), p=16, S_p=51.

In particular, y_p occurs at shortcut time **52**. As before,

\[
U_i=\lfloor(L+i+2)\log_2 3\rfloor-L-7,\qquad
\delta_i=U_i-S_i.
\]

The inherited [late-repetition theorem](../../../collatz_ordinal/parity_gap/arithmetic/RESULTS.md),
Section 2, states the following. If an actual shortcut prefix of length
v from H is followed by k copies of a nonempty parity word V of length
b, and the current state is not the affine fixed point of V, then

\[
v+kb+6<2\cdot10^{16}(v+b)
                \bigl(r+1+\ln(v+1)\bigr).                 \tag{1}
\]

All logarithms here are natural. The theorem itself has no
no-crossing hypothesis. Its external input is the introductory theorem
on printed pages 241--242 of Kunrui Yu, *Linear forms in p-adic
logarithms III*, Compositio Mathematica 91 (1994), 241--276,
<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>.
The rational-base specialization, signs, height bounds and constant in
(1) are supplied in the inherited proof. The later
[source audit](../../structured-parity-approximation/paper173/effective_runs/EFFECTIVE_RUNS.md)
records the visual check of those introductory pages. No new external
theorem or new audit of that PDF is claimed here.

For valuation three the shortcut word is `100`, whose affine map is
`y -> (3y+1)/8`. Its fixed point is 1/5, which cannot be a positive
integer. Thus (1) applies at every actual odd checkpoint without a guard
or endpoint assumption.

## 3. Exact run certificate and a uniform early-run bound

### Lemma 1. Exact certificate, including terminal oddness

For any positive odd integer y, put `nu=v_2(5y-1)`. The number of
consecutive compressed valuations equal to three starting at y is

\[
\boxed{\left\lfloor\frac{\nu-1}{3}\right\rfloor.}         \tag{2}
\]

In particular, k consecutive such valuations require `nu>=3k+1`.
The extra one includes the oddness of the checkpoint after the run.

**Proof.** Iterating the affine map gives

\[
5y_k-1=\frac{3^k}{2^{3k}}(5y-1).                           \tag{3}
\]

If all k compressed valuations are three, y_k is an odd integer, so
(3) proves `nu>=3k+1`. Conversely, if this divisibility holds, for each
`0<=i<=k` the explicit affine endpoint is an integer: in the usual
iterate numerator the factor five divides automatically, and its power
of two divides by the assumed valuation. Equation (3) makes every such
endpoint odd. Hence each of the k affine steps has denominator exactly
eight, and its compressed valuation is three. The finite nonzero number
`5y-1` has `nu>=1`, giving exactly (2). QED.

There is a fixed source cofactor for this certificate. Define

\[
B_P=\sum_{i=0}^{p-1}3^{p-1-i}2^{S_i},\qquad
C_P=13\,3^p+128 B_P,\qquad D_P=5C_P-2^{58}.
\]

Then

\[
y_p=\frac{3^{L+p+2}+C_P}{2^{58}},\qquad
5y_p-1=\frac{5\,3^{L+p+2}+D_P}{2^{58}}.                    \tag{4}
\]

The odd integer D_P is fixed, independently of j. Accordingly, the
initial k-run condition is exactly

\[
5\,3^{L+p+2}+D_P\equiv0\pmod{2^{59+3k}}.                 \tag{5}
\]

This is an exact original-source congruence; it is not an assertion
about a generic symbolic word.

### Theorem 2. Initial valuation-three runs are at most linear in r

If the actual source continues after P with k consecutive valuations
three, then

\[
3k+58<11\cdot10^{17}\bigl(r+1+\ln53\bigr),\qquad
\boxed{k<10^{18}(r+1).}                                  \tag{6}
\]

**Proof.** Apply (1) with v=52 and b=3. The fixed-point exception has
already been excluded. Since `ln53<4` and r>=4,

\[
11(r+5)<30(r+1).
\]

The second inequality in (6) follows from the first. QED.

The constant is deliberately loose. What matters in this application
is the linear dependence on r, compared with `L=2*3^r+1`.

### Proposition 3. An actual all-three ramp cannot start too early

Suppose an actual odd checkpoint y_a has `a>=p` and shortcut clock
`v=1+S_a<=L`. Suppose k>=1 successive valuations are all three and
their endpoint at `t=a+k` has `delta_t<=7`. Then

\[
\boxed{
v+3>\frac{L+3a-13}{6\cdot10^{16}(r+1)+1}
\ \ge\ \frac{L+35}{6\cdot10^{16}(r+1)+1}.}               \tag{7}
\]

No nonnegative-slack hypothesis or future endpoint condition is needed
for this necessary inequality.

**Proof.** The exact inequality `log_2 3>3/2` gives

\[
U_t>L/2+3t/2-5.
\]

Use `S_t=v-1+3k` and `U_t-S_t<=7` to obtain

\[
3k>L+3a-2v-22,
\quad\text{and hence}\quad
v+3k+6>L+3a-v-16.                                       \tag{8}
\]

Because v<=L, `ln(v+1)<=ln(L+1)<2(r+1)`. Equation (1) bounds
the middle expression in (8) by
`M(v+3)`, where `M=6*10^16(r+1)`. Therefore
`L+3a-16<M(v+3)+v=(M+1)(v+3)-3`, proving the first
inequality in (7); `a>=16` gives the second. QED.

Thus replacing the fixed prefix by a different short actual prefix is
not enough to make an order-L all-three ramp possible. Its start must
already have shortcut time at least a constant times L/r. This is a
necessary entry restriction, not a bound on how often later entries
occur.

## 4. Exclusion of the complete marked family and its extensions

The frozen [marked-family construction](../../bounded-entry-carry-2026-12-08/strategy/MARKED_FORMAL_FAMILY_AND_INJECTIVITY.md)
starts after P with

\[
S^0_{p+i}=\min(51+3i,U_{p+i}-1)
\]

until its first slack-one hit at `A=p+a`. It proves

\[
a>L/4-33/2.                                               \tag{9}
\]

All a-1 valuations strictly before that hit are three. All the later
marks leave this prefix unchanged. The symbolic family theorem is
stated for L>=3500, and its injective long-past-word subfamily for
L>=6000; neither theorem asserts source actualness.

### Theorem 4. Uniform source exclusion

For every nonbase prescribed parameter j>=1, no member of the marked
family is the actual complete prefix of z_j. The same exclusion holds
for **any** positive valuation extension of its common ramp through
`p+a-1`, without imposing the marked-tail rules.

**Proof.** Such a prefix has an initial run of `k=a-1` threes and

\[
k>L/4-35/2=(2\cdot3^r-69)/4.                              \tag{10}
\]

For every integer r>=64,

\[
3^r>2\cdot10^{18}(r+1)+35.                               \tag{11}
\]

At r=64 this is an exact integer comparison. If it holds at r,
multiplication by three implies the next instance, since
`3[2*10^18(r+1)+35] > 2*10^18(r+2)+35`.
Every nonbase prescribed r is at least `4+2^54>64`. Combining
(10)--(11) gives `k>10^18(r+1)`, contradicting (6).
Any extension retains the excluded initial run. QED.

The base source r=4 has L=163 and is outside the stated marked-family
existence ranges. As a finite calibration, its actual valuation after P
is two, so it also fails any proposed continuation beginning with a
three. That base computation is not used for the nonbase theorem.

### Corollary 4.1. A proved high inverse bit on the marked family

Fix a nonbase j and write `h=bit_length(j)`. Let W be the common ramp
prefix through `p+a-1`, the prefix through A, or any positive valuation
extension of either one. Put `K=S(W)-51`, and let
`0<=J(W)<2^K` be its canonical complete-word source inverse.
Then

\[
\boxed{
J(W)\equiv j\pmod{2^h}\quad\Longrightarrow\quad J(W)\ge2^h.
}                                                         \tag{12}
\]

The nonzero bit is already forced within the common initial ramp and
survives every later refinement. No entropy or independence assumption
is involved.

**Proof.** For the ramp through `p+a-1`, `K=3(a-1)`. Equations
(9)--(10), and r>=64, give

\[
K>3L/4-105/2=3\cdot3^r/2-207/4>3^r\ge r>h.
\]

Here `h<=j<r` for ordinary j>=1. Later positive extensions only
increase K. If the hypothesis in (12) held while `J(W)<2^h`, the
two representatives in `[0,2^h)` would be equal: `J(W)=j`.
The inherited complete-word source dictionary, including terminal
oddness, would then make W the actual prefix of z_j. This contradicts
Theorem 4. Finally, inverse residues for extensions reduce to those for
their prefixes; hence a nonzero inverse bit already present in the ramp
cannot be removed by a later mark. QED.

This proves a genuine subclass of the outstanding forcing assertion.
It does not cover every first-overweight word: a general such word need
not contain this early repeated ramp.

## 5. Audit of the general forcing target and the exact final charge

Retain `m,n,q` and the original renewal partition from
[NEXT_SOURCE_TARGET.md](../../bounded-entry-carry-2026-12-08/NEXT_SOURCE_TARGET.md).
Let C_t be the completed charge through t from blocks entered at slack
at most seven. Set `T=512m-100304`. Each completed block has weight
at most 100304, and C_t is nondecreasing.

### Proposition 5. Exact strength of the first-overweight target

For a fixed nonbase parameter, the proposed high-bit assertion over all
barrier-admissible first-overweight prefixes is equivalent to

> No barrier-admissible **actual prefix through an index t<=q** has
> completed charge C_t>T.

It implies that every actual source guarded through q has `C_q<=T`.
The converse from that latter, shorter statement alone requires care:
an actual prefix can exceed T and later lose its guard before q. The
quantified first-overweight assertion also excludes such a prefix.

**Proof.** A charged trigger has a bounded-entry anchor, so the
inherited precision bound gives `K>=3^r-36>=r>h` at the trigger.
An actual first-overweight prefix therefore has `J(W)=j<2^h` and
violates the assertion. Conversely, failure of the assertion means a
formal first-overweight prefix with `J(W) congruent j mod 2^h` and
`J(W)<2^h`. Hence `J(W)=j`, so the exact complete-word dictionary
makes this prefix actual, with its stated barriers and excess charge.
If any actual barrier-admissible prefix exceeds T, monotonicity gives
its first such prefix. This proves both directions. QED.

Thus the source dictionary is an exact change of coordinates; by itself
it does not weaken the source-dependent charge theorem that remains to
be proved. The specific repeated-ramp argument above supplies additional
arithmetic content on a restricted class.

For an actual source guarded through q, let a_f be the anchor of the
unique final block in the original partition of visits p,...,q. Its
terminal index is q, whether the following crossing is actual at q+1
or the block is truncated there. Set

\[
\ell_f=q-a_f,\quad u_f=U_{a_f}-S_q,\quad
x_f=\delta_{a_f},\quad \sigma_f=\delta_q.
\]

Define `w_tail=w_(sigma_f)` exactly when
`x_f<=7`, `ell_f<=3`, `u_f+ell_f<=4`, and `0<=sigma_f<=5`;
otherwise set `w_tail=0`. Then the exact identity is

\[
\boxed{\mathcal W_{\le7}=C_q+w_{\rm tail}.}                \tag{13}
\]

It uses only the guarded prefix through q and assumes no guard at q+1.
Consequently, the necessary-and-sufficient certificate of failure of
this particular weighted budget is

\[
\boxed{C_q>512m-w_{\rm tail}.}                            \tag{14}
\]

The fixed-reserve target `C_q<=512m-100304` is sufficient but stronger
than needed whenever the last charge is less than its maximum. No claim
that the weighted budget is itself necessary for endpoint exclusion is
made: the retained actual-carry bound can be sharper than the six fixed
weights.

This section audits the frozen parent's 512m target. The present
[first-block variation credit](../dynamics/FIRST_BLOCK_VARIATION_CREDIT.md)
raises the sufficient weighted target to 1500m. Identity (13) is
unchanged, and its exact failure certificate is then
`C_q>1500m-w_tail`; a fixed first-overweight reserve would instead use
`1500m-100304`. The prefix-versus-full-horizon quantifier distinction in
Proposition 5 applies verbatim at that threshold.

## 6. Reproducible controls and next arithmetic task

`verify_early_ramp.py` writes `validation.json`. It uses exact integer
and rational arithmetic to check the terminal-oddness run formula on
small positive odd states, the fixed source cofactor at r=4, finite
modular inverses for genuine certified sources with short initial
three-runs, the formal marked-ramp join, the integer comparisons used
in (6)--(11), and the decomposition of complete and final charges.
The modular controls construct source residues directly by nested
modular exponentiation; they do not construct the astronomical nonbase
integers or replay their trajectories. Sampled L values in the formal
ramp controls are explicitly not certified source parameters.

The exact controls calibrate the identities. The uniform exclusion
rests on the inherited theorem (1), the marked-family bound (9), and
the proofs above; finite sampling does not prove those uniform inputs.
No Lean replay or independent external review is claimed.

The next arithmetic question is whether an overweight prefix can be
shown to contain an exclusion certificate with **small source height**
even after a complicated entry segment. Repeating the same estimate at
an arbitrary late clock v has a coefficient proportional to v and can
be numerically vacuous. A valid bridge must control that height, or find
a different source restriction on charge; merely replacing the early
ramp by a complicated formal prefix avoids the present exclusion.
