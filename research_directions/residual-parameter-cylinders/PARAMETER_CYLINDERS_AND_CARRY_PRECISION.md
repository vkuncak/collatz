# Parameter arithmetic and formal completions of residual carry candidates

## Status and baseline comparison

This note studies the first task only: exclusion of actual residual carries.
The original source and target remain

\[
 L=2\cdot3^r+1,\quad N=2^L-1,\quad
 H=\frac{3^{L+2}+c_r}{64},\quad b=v_2(H),\quad z=H/2^b.
\]

Here \(c_r=13\) for even \(r\), and \(29\) for odd \(r\).
The fixed objective is \(n=\lfloor17L/8\rfloor\), with deficient totals
\(s<4L-b\). No actual surviving deficient word is constructed or excluded
uniformly by the results below.

The baseline is c4fe56e9e301c65a839e419c111017dfa440881a. Its
research_report/sections/actual_parity.tex already proves that the two
nested-power checkpoint maps are bijective dyadic isometries, classifies every
finite binary word by a parameter residue, and gives an inverse bit lift.
The baseline parity_gap.tex already gives a certified bounded window and
Yu-based repetition restrictions. Those are not new claims here.

The baseline first-passage-offsets/SOURCE_FILTER.md supplies the full odd-word
source congruence. The residual-carry-lifting notes supply the integer barrier,
the exact unconditioned upper carry cap, short-suffix recovery, and the sharp
source/ternary precision tradeoff.

The incremental conclusions are:

1. An explicit two-logarithm inverse makes the normalization cost and the
   first missing source bit exact in parameter coordinates. The resulting
   height selector is precisely the old source filter unless a new bound
   for the inverse representative is supplied.
2. A feasible coordinate path gives a uniform small-step interpolation
   theorem inside every fixed-prefix, fixed-suffix formal interval.
3. Seven fixed-objective, residual-source controls demonstrate formal
   false positives for the combined relaxed tests, including the depth-nine
   bridge retained in the sibling residual-prefix-suffix branch.

The coordinate extrema used below are the fixed-end version of the baseline
monotone offset maximum; the root reconciliation branch independently develops
sharp source-conditioned extrema. The new use here is the path between the
extrema and its exact step size.

## 1. An explicit inverse of the existing parameter map

Write \(r=2u+\epsilon\), with \(\epsilon\in\{0,1\}\), and put
\(a_\epsilon=3^\epsilon\), \(c_0=13,c_1=29\). The known checkpoint is

\[
 {\cal H}_\epsilon(u)=\frac{27\,9^{a_\epsilon9^u}+c_\epsilon}{64}.
\]

Let \(\ell_9:1+8\mathbb Z_2\longrightarrow\mathbb Z_2\) be the inverse
of \(e\mapsto9^e\). No transcendence input is involved. At finite precision
\(M\ge3\), the identity

\[
 v_2(9^e-9^f)=3+v_2(e-f)
\]

shows that exponentiation is a bijection from exponents modulo \(2^{M-3}\)
to units congruent to one modulo eight, modulo \(2^M\). Lifting one bit at a
time constructs the inverse, and the compatible inverse limits define
\(\ell_9\).

For every \(h\in\mathbb Z_2\),

\[
 \boxed{\quad
 \Psi_\epsilon(h)
 =\ell_9\!\left(
   a_\epsilon^{-1}\ell_9\!\left(\frac{64h-c_\epsilon}{27}\right)
          \right).\quad}                                      \tag{1}
\]

Both logarithms have the required domain. Indeed
\(-c_\epsilon/27\equiv9^{a_\epsilon}\pmod{64}\); the first inner
logarithm is therefore congruent to \(a_\epsilon\pmod8\).
Substitution proves that (1) inverts \({\cal H}_\epsilon\).

To recover \(u\bmod2^d\), the first modular logarithm is evaluated modulo
\(2^{d+6}\), producing an exponent modulo \(2^{d+3}\); the second produces
the parameter modulo \(2^d\). This is an explicit implementation of the
existing isometry. It does not provide extra digits.

## 2. Normalized odd words, parameter height, and the exact lost bit

For a positive composition \(\mathbf a=(a_1,\ldots,a_n)\) of \(s\), put

\[
 S_i=\sum_{j=1}^i a_j,\quad
 B_n=\sum_{i=0}^{n-1}3^{n-1-i}2^{S_i},\quad
 X=\frac{3^nz+B_n}{2^s}.
\]

Let \(R(\mathbf a)\) be its least odd exact-source representative modulo
\(2^{s+1}\). The complete filter is

\[
 3^nR(\mathbf a)+B_n\equiv2^s\pmod{2^{s+1}}.
\]

For a fixed normalization exponent \(b\), define the least parameter residue

\[
 D=b+s+1,\qquad
 U_{\epsilon,b}(\mathbf a)
 =\Psi_\epsilon(2^bR(\mathbf a))\pmod{2^D},
 \quad 0\le U_{\epsilon,b}(\mathbf a)<2^D.                       \tag{2}
\]

Then \(\mathbf a\) is the actual word from the prescribed \(z\) if and only if

\[
 u\equiv U_{\epsilon,b}(\mathbf a)\pmod{2^D}.                    \tag{3}
\]

Equation (3) includes \(v_2({\cal H}_\epsilon(u))=b\), since its checkpoint
residue is \(2^b\) times an odd number. Every parameter class in (2) has
ordinary representatives, but changing the parameter changes \(L\), \(N\),
the fixed objective, and the initial growth. It does not preserve the
residual carry problem being tested.

For \(1\le h\le s+1\), isometry gives the exact equivalence

\[
 R(\mathbf a)\equiv z\pmod{2^h}
 \quad\Longleftrightarrow\quad
 U_{\epsilon,b}(\mathbf a)\equiv u\pmod{2^{b+h}}.                \tag{4}
\]

Thus fixing \(b\) consumes \(b\) parameter bits before the normalized source
bits are counted. The fact that \(u=(r-\epsilon)/2=O(\log L)\) is small
does not alter (4).

### Conditional parameter-height selector

If \(0\le u<2^d\), \(U_{\epsilon,b}(\mathbf a)<2^d\), and the two values
are congruent modulo \(2^d\), then they are equal and the full source filter
holds. The second height assumption is indispensable. Smallness of the
prescribed \(u\) alone says nothing about the higher digits of the candidate
representative in (2).

This is precisely the proposed selector's missing input. An ordinary real
inverse of the nested exponential cannot be substituted for its modular
inverse: the integer \(2^bR(\mathbf a)\) need not equal a residual checkpoint.
It is only congruent to one modulo \(2^D\). As a simple sharp warning,
the inverse permutation has an input below \(2^D\) whose least inverse
representative is \(2^D-1\). In both branches this input is odd. Its
small ordinary input height supplies no small inverse representative.

### First missing bit and endpoint defect

Suppose (3) fails, and set
\(e=v_2(U_{\epsilon,b}(\mathbf a)-u)<D\). For every odd integer \(Y\),

\[
 \boxed{\quad
 e=b+v_2(R(\mathbf a)-z)
   =b+s+v_2(X-Y).\quad}                                      \tag{5}
\]

For the first equality, replace
\({\cal H}_\epsilon(U_{\epsilon,b}(\mathbf a))\) by
\(2^bR(\mathbf a)\) modulo \(2^D\) in the isometry identity.
For the second, subtract the exact representative equation from
\(3^nz+B_n-2^sY\). The representative equation minus \(2^sY\) is
divisible by \(2^{s+1}\); its other summand has valuation \(e-b\le s\).
There is therefore no cancellation at that lower valuation.

In particular, the parameter coordinate does not conceal a precision gain.
It records exactly the same first failed source bit.

## 3. Joint parameter precision and a reconstructed suffix

Retain a parameter congruence modulo \(2^d\), where
\(b+1\le d\le b+s\), and put \(h=d-b\). If the last \(k\) valuations
have offset \(F_k(V)\), and an odd endpoint candidate \(Y\) satisfies

\[
 Y\equiv F_k(V)\pmod{3^k},
\]

then the baseline finite-lifting argument, with (4), gives

\[
 X-Y\in3^k2^{d-b-s}\mathbb Z.                                 \tag{6}
\]

Consequently a common real interval of diameter \(W\) forces \(X=Y\)
under the strict sufficient condition

\[
 d-b+k\log_2 3>s+\log_2 W.                                   \tag{7}
\]

This is the existing precision tradeoff in parameter coordinates. A small
ordinary \(u\) does not replace the depth \(d\) in (7). Logarithmically many
terminal valuations identify a carry after integrality; they need nearly
all the remaining source bits to force integrality from a fixed real
tolerance when their length stays logarithmic.

## 4. A feasible small-step interpolation of every relaxed carry interval

Use the original-target barrier from the baseline:

\[
 T_0=L+6+b,\quad
 U_i=\lfloor(L+i+2)\log_2 3\rfloor-T_0,\quad
 \Gamma_n=\frac{3^{L+n+2}}{2^{T_0+s}}.
\]

For \(r\ge4\), \(n\le3L-2\), the baseline first-crossing theorem says that
an exact-source word survives precisely when \(\Gamma_0>1\) and
\(S_i\le U_i\) at every checkpoint. We retain these inequalities even
for the formal words considered next; in particular, assume
\(\Gamma_0>1\) throughout this section.

Fix an actual prefix of length \(p\) and total \(t=S_p\), and a suffix
of length \(k\) and total \(v\). Put \(m=n-k\), \(\sigma=s-v\).
Assume \(m>p\), \(\sigma-t\ge m-p\), \(\sigma\le U_m\), and that
the fixed prefix and suffix checkpoints satisfy their barriers.
The minimum and maximum middle cumulative sums, for \(p<i<m\), are

\[
 S_i^-=t+i-p,\qquad S_i^+=\min(U_i,\sigma-m+i),                 \tag{8}
\]

with \(S_m=\sigma\). They are feasible: both component sequences of
the minimum defining \(S_i^+\) increase by at least one, while
\(U_i\ge U_p+i-p\ge t+i-p\). Positivity of all remaining letters
gives the second upper bound in (8).

Let \(F_-\) and \(F_+\) be the resulting final offsets.

### Proposition: small-step interpolation

For every real \(\tau\in[F_-,F_+]\), there is a formal completion with
the fixed prefix, fixed suffix, fixed total and every barrier, such that

\[
 0\le F_n-\tau<\Gamma_n/6.                                   \tag{9}
\]

At the last noncrossing total \(s=U_n\), the right side is less than \(1/3\).

**Proof.** Start at \(S^+\). In increasing order of \(i=p+1,\ldots,m-1\),
decrease \(S_i\) one unit at a time until it reaches \(S_i^-\).
When coordinate \(i\) is changed, its predecessor is already at its
minimum, so positivity of the preceding letter is preserved. The following
letter only increases. Every barrier is preserved because a coordinate
is decreased, and the fixed endpoint and suffix are unchanged.
This constructs a finite monotone path from \(S^+\) to \(S^-\).

One step decreases the final offset by

\[
 \Delta F_n=3^{n-1-i}2^{S_i-1-s}
 \le3^{n-1-i}2^{U_i-1-s}<\Gamma_n/6.                          \tag{10}
\]

The strict inequality follows from
\(2^{U_i}<3^{L+i+2}/2^{T_0}\). Select a path value equal to \(\tau\),
or the value immediately before the path first passes below \(\tau\).
This proves (9). Finally \(s=U_n\) gives \(1<\Gamma_n<2\). □

Apply the proposition to \(\tau=Y-3^nz/2^s\), for a carry candidate
\(Y=Y_*+2J\) lying in the fixed-end interval. Every selected word keeps
the full initial-prefix source cylinder modulo \(2^{t+1}\), hence the
parameter cylinder modulo \(2^{b+t+1}\). It also keeps the suffix
residue modulo \(3^k\). All formal checkpoint heights remain above
the original \(N\), because every original cumulative coefficient is
greater than one and its formal affine offset is nonnegative.

If the suffix was reconstructed from \(Y\), that separate positive odd
suffix remains genuinely actual. It need not meet the formal middle at
the same source. Equation (9) does not assert that \(X=Y\).

This explains why relaxed fixed-end intervals naturally contain near
formal realizations. Improving ordinary tolerance to a fixed small constant
does not by itself supply the missing exact middle/source match.

## 5. Fixed-objective residual controls

The exact driver constructs seven examples at \(s=U_n\). All preserve the
same prescribed residual source \(z\), original threshold \(N\), actual
initial prefix, formal barriers and height guards, global carry cap,
unique suffix-selected candidate carry, and an actual backward suffix
whose every checkpoint is at least \(N\). The required prefix offset lies
between the sharp extrema with the true initial prefix fixed.

Every example has \(0<X-Y<1/3\), but fails the complete source filter.
The full least inverse parameter representatives have 640–641 bits for
\(r=4\), and 1919–1920 bits for \(r=5\), while the prescribed parameter
is \(u=2\) in both cases.

| r | n | s | Fixed prefix length | Suffix length | Candidate J | Exact source bits matched | Exact parameter bits matched | Enclosure for X−Y |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 4 | 346 | 639 | 6 | 4 | 76 | 20 | 21 | [0.027527, 0.027528) |
| 4 | 346 | 639 | 25 | 4 | 71 | 66 | 67 | [0.083272, 0.083273) |
| 4 | 346 | 639 | 76 | 4 | 59 | 166 | 167 | [0.041003, 0.041004) |
| 5 | 1034 | 1919 | 8 | 5 | 224 | 17 | 18 | [0.051416, 0.051417) |
| 5 | 1034 | 1919 | 31 | 5 | 221 | 65 | 66 | [0.069556, 0.069557) |
| 5 | 1034 | 1919 | 253 | 5 | 169 | 488 | 489 | [0.050756, 0.050757) |
| 4 | 346 | 639 | 16 | 9 | 71 | 52 | 53 | [0.027321, 0.027322) |

The enclosures are exact rational enclosures with denominator one million,
not floating-point estimates. In the two long-prefix controls the requested
source precision is already \(h=L\). Thus the failure is not confined to
an extremely short initial prefix.

### Cross-branch depth-nine witness

The last row uses the retained bridge from
residual-prefix-suffix/r4_J71_bridge_witness.json. Its actual prefix is

\[
 (4,3,3,1,4,4,5,3,3,2,2,6,5,2,3,1),\qquad t=51,
\]

and its chronological suffix is

\[
 (2,2,4,1,1,2,3,2,2),\qquad v=19.
\]

Here \(m=337,\sigma=620\), so the unknown middle has 321 valuations and
total 569. Start at (8) and descend along the coordinate path. After
134 unit changes, stop before lowering \(S_{19}=120\). The word begins
with the actual prefix and then

\[
 (1,1,67,3,1,2,1,2,2,\ldots).
\]

The complete run-length encoded word, exact numerator of \(X-Y\) over
\(2^{639}\), parameter representative, and bridge endpoints are in
receipt.json. Its source filter matches exactly 52 bits; its parameter
class matches \(u=2\) exactly through 53 bits and fails the next bit.
The genuinely actual source first descends at odd index 216, before
the fixed objective 346. For \(r=5\) that first-descent index is 661,
before 1034. The driver independently replays both facts.

These are formal false positives for relaxed filters, not actual residual
survivors and not counterexamples to the desired carry exclusion.

## 6. What this angle rules out and what it leaves

The following proposed shortcut has no mathematical gain:
invert the source residue, note that the actual parameter has only
\(O(\log r)\) binary digits, and treat its missing high digits as zero.
Those are digits of the prescribed parameter, not of the candidate inverse
class. Proving their equality is exactly the missing source assertion.
Equations (4)–(7) quantify that distinction.

The formal interpolation theorem and the residual controls also rule out
replacing the final source match by a coarse real neighborhood, even after
the original guards, sharp endpoint extrema, short carry decoder, and a
true local suffix have been retained. They do not rule out an exact
middle-word congruence or representation argument.

The useful next target is therefore arithmetic separation of the particular
integer numerator required by a retained bridge from the admissible ordered
middle numerators. A source-specific bound on the inverse representatives
would also suffice, but it would be substantive new information, not a
consequence of the parameter isometry or ordinary smallness of \(u\).
The parameter-only branch should not be promoted as an independent
exclusion mechanism.

## Verification scope

The exact driver verifies finite logarithms, the explicit inverse against
independent bit lifting, normalized word cylinders, their projections,
small exhaustive fixed-end classes, feasible coordinate paths, and all seven
residual controls. It stores complete witness words and exact integers.
The controls support the written proofs; finite replay does not establish
an all-index residual exclusion.
