# An unconditional bound on repetitions at the actual tail start

**Theorem.** At the canonical checkpoint

\[
H_r=(3^{L+2}+c_r)/64,\qquad L=2\cdot3^r+1,
\quad c_r\in\{13,29\},
\]

suppose the actual parity sequence starts with `V^k`, where the
nonempty word `V` has expanding affine multiplier. Then

\[
\boxed{k<2\cdot10^{16}(r+1).}                       \tag{1}
\]

The bound is uniform in the word and its length; `V` may even be
chosen differently for each `r`. The theorem assumes only these
`k` consecutive copies. It does not assume eventual periodicity.
It does not rule out a long irregular expanding tail or prove a
coefficient crossing.

## 1. Repetition forces an exact dyadic approximation

Write `p=|V|`, let `s` be its odd count, and use its chronological
affine formula

\[
F_V(z)=\frac{3^s z+\beta}{2^p},\qquad
D=3^s-2^p>0.
\]

Then `s>=1`, `beta>0`, and `D` is odd. Iteration gives

\[
F_{V^k}(H_r)=
\frac{3^{ks}(DH_r+\beta)-2^{kp}\beta}{2^{kp}D}.
\]

Integrality of the actual endpoint therefore requires

\[
kp\le v_2(DH_r+\beta).                             \tag{2}
\]

Put `n=L+2=2*3^r+3` and `C=c_r D+64 beta`. This is a positive
odd integer, and

\[
64(DH_r+\beta)=D3^n+C.                             \tag{3}
\]

The ordered-offset bound gives
`beta<=2^(p-s)(3^s-2^s)<3^p`, while `D<3^p`. Hence

\[
0<D<C<93\cdot3^p<2^{2p+7}.                        \tag{4}
\]

## 2. Applying the original theorem at the prime two

Use the introductory bound on printed pp.241--242 of Kunrui Yu,
*Linear forms in p-adic logarithms III*, Compositio Mathematica
91 (1994), 241--276:

<https://www.numdam.org/article/CM_1994__91_3_241_0.pdf>

Those original pages were checked in the preceding arithmetic
rounds. The statement permits the prime two; it imposes no
additional congruence or multiplicative-independence assumption.
Choose two bases and exponents

\[
(\alpha_1,\alpha_2)=(3,-D/C),\qquad
(b_1,b_2)=(n,1),\qquad p_{\rm prime}=2.
\]

Both bases are rational dyadic units, so the global degree and local
ramification and residue degrees are all one. The powered product
is negative and cannot equal one. Thus

\[
\Xi=v_2\bigl(3^n(-D/C)-1\bigr)=v_2(D3^n+C).
\]

Take `h_1=2` and `h_2=2p+7`. Equation (4) bounds the second
logarithmic height by `log C<h_2`. Its principal complex logarithm
has modulus at most `log(C/D)+pi<log C+4`, which divided by ten
is below `h_2`. The conditions for the first base and `log2` are
below `h_1`; the heights are ordered. Since the second exponent
is one, Yu's refinement gives `h'=2`.

The original coefficient specializes to

\[
\Phi=22000\left(\frac{28.5}{\sqrt{\log2}}\right)^6
          \,2h_2\log40.
\]

Using `log2>1/2`, `28.5 sqrt(2)<41`, and `log40<4`,

\[
\Phi<22000\cdot41^6\cdot8h_2.
\]

Also `n<=3^(r+1)`, `n>=9`, and `log n<2(r+1)`. Thus

\[
\Xi<1672036692832000\,(2p+7)(r+1),                \tag{5}
\]

where the displayed integer is exactly `22000*41^6*16`.
Combining (2)--(3) with (5), and using `(2p+7)/p<=9`, gives

\[
\begin{aligned}
k
&<15048330235488000\,(r+1)\\
&<2\cdot10^{16}(r+1),
\end{aligned}
\]

as claimed. All constants include the word's height; it has not
been treated as a fixed constant before eliminating its length.

## 3. Scope and exact controls

For a fixed expanding word, the number of immediately repeated
copies cannot grow on the scale of `3^r`. The theorem also bounds
the initial all-odd run after `H_r` by taking `V=1`. The large
constant makes these conclusions asymptotic and does not improve
the small ranges by itself.

The adjacent checker computes the exact valuation in (2) for five
expanding words and `r=1,...,64`, using modular exponentiation
without constructing the enormous checkpoints. It then independently
replays the resulting parity prefixes from the exact residue and
checks that precisely `floor(v_2(DH_r+beta)/p)` full copies occur.
These 320 controls verify the arithmetic identity and its guards;
the uniform upper bound additionally depends on Yu's theorem.
