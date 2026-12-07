# Fixed pumping and bounded expressions cannot cover infinitely many residual anchors

## Results

Let

\[
L_r=2\cdot3^r+1,\quad N_r=2^{L_r}-1,\quad
A_{r,k}=3^k2^{L_r}-1,\qquad r,k\ge1.
\]

The Round 1 fixed-prefix obstruction extends in two directions.

1. For fixed parity words \(P,U,R\), with \(U\) nonempty, and fixed
   \(k\ge1\), the words \(PU^tR\), \(t\ge0\), can take smaller
   positive sources to \(A_{r,k}\) for only finitely many distinct
   residual indices \(r\). This includes an all-even pump.
2. At \(k=1\), every fixed bounded expression
   \(P_0U_1^{t_1}P_1\cdots U_h^{t_h}P_h\), where **each variable
   pump contains at least one odd bit**, likewise covers only finitely
   many residual indices. An exact finite recursive certificate gives
   an effective upper bound on those indices.

Both are uniform algebraic theorems. Neither assumes a global Collatz
result. The second uses only the explicit nonperiodic orbit segment
\(5\to8\to4\to2\to1\), followed by the cycle \(1\leftrightarrow2\).
It does not include arbitrary variable even-run lengths.

An application to the shape of the known positive word gives a concrete
new cutoff: **no smaller source reaches \(A_{r,1}\) for \(r\ge5\)**
through any word

\[
1^a0\,1^b0^2\,1^c0\,1^d0\,1^e0^2,
\qquad a,b,c,d,e\ge0.                              \tag{1}
\]

Thus varying all five odd runs in that construction cannot extend its
coverage arbitrarily far into the residual family. The known positive
case \((a,b,c,d,e)=(4,3,1,6,1)\), \(r=2\), is retained.

## 1. Suffix shadows and one block identity

For a word \(V\) of length \(\ell(V)\), odd count \(s(V)\), and
offset \(\beta_V\), write

\[
F_V(x)=\frac{3^{s(V)}x+\beta_V}{2^{\ell(V)}},\qquad
I_V(y)=\frac{2^{\ell(V)}y-\beta_V}{3^{s(V)}}.
\]

The integer realization lemma from Round 1 says that integer source and
integer affine endpoint enforce the entire chronological parity word.
Nonpositive integers stay nonpositive under the shortcut map.

For a fixed suffix \(V\), define

\[
Z_r=I_V(A_{r,k}),\qquad Z_0=I_V(2\cdot3^k-1).
\]

The exact difference is

\[
Z_r-Z_0=2^{\ell(V)}3^{k-s(V)}(N_r-1),\qquad
v_3(Z_r-Z_0)=r+k+1-s(V).                           \tag{2}
\]

Whenever the right side's valuation is nonnegative, an integer \(Z_r\)
forces \(Z_0\) to be an integer. Integer realization then makes
\(Z_0>0\), since it reaches the positive endpoint \(2\cdot3^k-1\).

There is also an exact shortcut when \(Z_0\) is not an integer. Its
reduced denominator is \(3^d\) for some \(d\ge1\). An integer
\(Z_r\) requires cancellation of that denominator, so the two terms
in (2) must have the same negative valuation. Hence the only possible
index is

\[
\boxed{r=s(V)-k-1-d.}                              \tag{3}
\]

It must be positive and still pass the full suffix congruence. This
argument needs no source-size comparison.

For a nonempty pump \(U\), put

\[
p=3^{s(U)},\quad q=2^{\ell(U)},\quad\beta=\beta_U,
\quad D=p-q.
\]

The equality \(p=q\) is impossible. Direct algebra gives

\[
\boxed{D I_U^t(Z)+\beta=(q/p)^t(DZ+\beta).}          \tag{4}
\]

If \(U\) contains an odd bit, \(D\) is a ternary unit. Thus integer
\(Z\) and integer \(I_U^t(Z)\) force

\[
s(U)t\le v_3(DZ+\beta),                            \tag{5}
\]

provided \(DZ+\beta\ne0\). If the integer shadow constant

\[
C_0=DZ_0+\beta
\]

is nonzero, (2) shows that the valuation stabilizes:

\[
r+k+1-s(V)>v_3(C_0)
\quad\Longrightarrow\quad
v_3(DZ_r+\beta)=v_3(C_0).                          \tag{6}
\]

Equations (5)--(6) give a uniform bound on the repetition exponent.

## 2. One pump, any fixed anchor index

**Theorem 1.** Fix \(P,U,R,k\), where \(U\) is nonempty and
\(k\ge1\). There is an effective finite bound \(B\) such that no
word \(PU^tR\), for any \(t\ge0\), takes a positive \(m<N_r\)
to \(A_{r,k}\) when \(r>B\).

**Proof.** If the suffix shadow \(I_R(2\cdot3^k-1)\) is nonintegral,
(3) already supplies at most one possible index. Assume it is integral
and hence positive. There are three cases.

**All-even pump.** Its repetitions add no odd steps. The Round 1 anchor
depth theorem gives immediately

\[
r\le s(P)+s(R)-k-2.                               \tag{7}
\]

No size estimate is needed in this case.

**Forward-expanding pump, \(p>q\).** It contains an odd bit, and
\(C_0=(p-q)Z_0+\beta>0\). Let \(v=v_3(C_0)\). For

\[
r\ge R_0=\max\{1,v+s(R)-k\},
\]

(5)--(6) give \(t\le T=\lfloor v/s(U)\rfloor\). The anchor depth
bound for the entire word then gives

\[
r\le s(P)+s(R)+s(U)T-k-2.
\]

Consequently a valid finite cutoff is

\[
B=\max\{0,R_0-1,s(P)+s(R)+s(U)T-k-2\}.            \tag{8}
\]

**Forward-contracting pump, \(p<q\), with an odd bit.** Here
\(\lambda=q/p>1\), and put \(x_* =\beta/(q-p)\). The exact inverse
iterate is

\[
I_U^t(Z)=x_*+\lambda^t(Z-x_*).                      \tag{9}
\]

Write the two fixed inverse maps as

\[
I_P(x)=a_Px-b_P,\qquad
I_R(A_{r,k})=cN_r+e,
\]

where \(a_P,c>0\) and all coefficients are explicit rationals. If
\(f=a_Px_*-b_P\), the full source is

\[
m=a_P\lambda^t(cN_r+e-x_*)+f.                     \tag{10}
\]

Choose the explicit integer threshold

\[
N_0=\max\left\{1,
\left\lceil\frac{2|e-x_*|}{c}\right\rceil,
\lceil2|f|\rceil\right\}.
\]

For \(N_r\ge N_0\), (10) and \(m<N_r\) imply

\[
\lambda^t<\frac{3}{a_Pc}=B_0.                     \tag{11}
\]

If \(B_0\le1\), no exponent is possible above that threshold. If
\(B_0>1\), Bernoulli's inequality
\(\lambda^t\ge1+t(q-p)/p\) gives the explicit integer bound

\[
t\le T=\left\lceil\frac{p(B_0-1)}{q-p}\right\rceil-1.
                                                               \tag{12}
\]

There are only finitely many residual indices below the size threshold;
above it, combine (12) with the same anchor depth bound as in (8).
The program computes the first suitable residual index without forming
\(N_r\): \(N_r\ge N_0\) is equivalent to
\(L_r\ge\operatorname{bitlength}(N_0)\). This proves an effective
finite cutoff in every case. \(\square\)

The contracting case does not assume the absence of an unknown positive
integer cycle at the shadow of a general \(k\). Its real inverse-growth
bound is valid even if \(C_0=0\).

## 3. A bounded expression of odd-containing pumps

**Theorem 2.** Fix the words \(P_0,\ldots,P_h,U_1,\ldots,U_h\),
where every \(U_i\) contains at least one odd bit. The expression

\[
P_0U_1^{t_1}P_1\cdots U_h^{t_h}P_h,
\qquad t_1,\ldots,t_h\ge0,
\]

can take smaller positive sources to \(A_{r,1}\) for only finitely
many residual indices. An effective recursive cutoff can be computed
using integer arithmetic and the fixed-word classifier from Round 1.

**Proof.** Begin with the rightmost pump and its fixed suffix \(V=P_h\).
A nonintegral shadow is handled by (3). Otherwise

\[
Z_0=I_V(5)
\]

is a positive integer and follows \(V\) to five. Its block constant
\(C_0=(p-q)Z_0+\beta\) cannot vanish. If it vanished, then
\(F_U(Z_0)=Z_0\); integer realization would make \(U\) an actual
integer cycle. Every point reached from a periodic point is periodic,
so five would be periodic. Its explicit orbit to \(1\leftrightarrow2\)
contradicts that conclusion.

Set \(v=v_3(C_0)\). Equations (5)--(6) show that, for

\[
r\ge R_0=\max\{1,v+s(V)-1\},\qquad
t_h\le T=\lfloor v/s(U_h)\rfloor.                 \tag{13}
\]

The indices \(1\le r<R_0\) are a finite exceptional set. For larger
indices branch over \(0\le t_h\le T\). In each branch the suffix

\[
V'=P_{h-1}U_h^{t_h}V
\]

is fixed. Repeat the same argument at \(U_{h-1}\). The number of pumps
decreases at every recursion, and each branch set is finite. When no
pump remains, Round 1's fixed-word classifier supplies at most one
residual index. Taking the maximum of all exceptional bounds and
leaf bounds produces the asserted cutoff. \(\square\)

The proof uses the nonperiodicity of five exactly once, to rule out the
zero block constant. The same argument works at any fixed \(k\) for
which nonperiodicity of \(2\cdot3^k-1\) has been established, for
example by a supplied finite first-hit path. No such path is assumed
for arbitrary \(k\) in Theorem 2.

## 4. Concrete certificate results

The program's recursive object records, at every node, the fixed suffix,
its integer shadow, the block constant, its exact ternary valuation,
the exceptional-index threshold, the finite exponent bound, and every
child branch. Its leaves record the fixed-word classification or the
nonintegral-shadow exclusion. The output is a reproducible finite
arithmetic certificate, not a sampled search over pump exponents.

For the known word

\[
B=\mathtt{1111011100101111110100},
\]

Theorem 1 applied to \(B^t\) has

\[
C_0=(3^{15}-2^{22})5+26438939=77211954,
\qquad v_3(C_0)=4.
\]

For every \(r\ge3\), (5) forces \(15t\le4\), hence \(t=0\),
which cannot supply a smaller source to the anchor. Thus \(B^t\)
has the explicit cutoff \(r\le2\), while \(B\) itself gives the
known positive \(r=2\) merger.

For (1), take five pumps all equal to \(1\), and fixed words

\[
(P_0,P_1,P_2,P_3,P_4,P_5)
=(\epsilon,0,00,0,0,00).
\]

The complete recursion in `receipt.json` gives the cutoff \(r\le4\).
This statement covers arbitrary nonnegative lengths of all five odd
runs. It is stronger than checking any finite box of those lengths.
It does not claim that \(r=1,3,4\) actually have sources of this form.

## 5. Verification and scope

Run

```sh
python pumping.py check
python pumping.py single '' 1111011100101111110100 '' --k 1
```

The default checks compare cutoff certificates with direct inverse
arithmetic on 2,058 single-pump families: fixed prefix and suffix lengths
zero through two; pump lengths one through three; \(k=1,2,3\);
\(t=0,\ldots,4\); and \(r=1,\ldots,6\). All **61,740** inverse
checks pass. They exercise expanding, contracting, all-even, and
nonintegral-shadow cases. Another 294 direct inverse checks cover a
two-pump control. The positive known word ensures the controls include
a genuine smaller-source merger. These finite controls check the
implementation; the uniform results follow from the preceding proofs.

Theorem 2 does not bound the number of all possible parity words or
settle arbitrary complete-phase predecessors. A pure-even variable
block has no power of three in its inverse denominator, so (5) gives no
bound on its exponent. With other variable blocks to its left, the
single-pump real-growth argument no longer has a fixed preceding
multiplier. Extending the theorem to that situation requires an
additional argument. The next round isolates that boundary using
variable odd and even runs at the same anchors.
