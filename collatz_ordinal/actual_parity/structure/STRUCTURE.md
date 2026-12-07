# Actual residual tails as exact parameter residue classes

## Established result and scope

For the residual inputs

\[
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1,\qquad r\ge1,
\]

there is a common actual checkpoint at shortcut time \(L_r+6\). On each
parity branch of \(r\), its dependence on the remaining parameter is a
bijection and an isometry of the 2-adic integers. Consequently **every
finite binary word is an actual parity prefix after that checkpoint**, for
exactly one parameter residue class of the expected modulus.

This gives a constructive, exact recurrence for lifting a desired actual
word. It also identifies a limitation of a residue-tree search: the tree
has the full binary language, including an infinite all-odd branch whose
2-adic parameter is not a nonnegative integer. Neither the existence of
that branch nor exact finite word frequencies proves an integer
counterexample, uniform descent, or a bound on the first coefficient
crossing.

All Collatz iterates below use the unrestricted shortcut map
\(C(n)=n/2\) for even \(n\), and \((3n+1)/2\) for odd \(n\). In
particular the ordinary \(1,2\) cycle is continued when parity words are
discussed.

## 1. A common checkpoint after the known initial run

The first two full phases reach

\[
W_r=\frac{3^{L_r+1}-1}{2^{D_r}},\qquad
D_r=\begin{cases}5&r\text{ odd},\\4&r\text{ even}.\end{cases}
\tag{1}
\]

Here \(v_2(3^{L_r+1}-1)=2+v_2(L_r+1)=D_r\). The first phase is
\(1^{L_r}0\). Its odd endpoint has an odd run of length one, followed by
\(D_r-2\) even steps. Thus \(W_r\) occurs at time \(L_r+D_r\), with
\(L_r+1\) odd steps already taken.

Define

\[
H_r=\begin{cases}C(W_r)&r\text{ odd},\\C^2(W_r)&r\text{ even}.
\end{cases}
\tag{2}
\]

The even branch has \(W_r\equiv1\pmod4\), so its two displayed steps
have actual word \(10\). On the odd branch the one extra step is odd.
Both branches therefore have the same time and odd count:

\[
\boxed{H_r=C^{L_r+6}(N_r),\qquad
       (t_0,s_0)=(L_r+6,L_r+2).}
\tag{3}
\]

More explicitly, the actual initial words and endpoints are

| Parameter branch | Actual word through \(H_r\) | Endpoint |
|---|---|---|
| odd \(r\) | \(1^{L_r}010001\) | \((3^{L_r+2}+29)/64\) |
| even \(r\) | \(1^{L_r}010010\) | \((3^{L_r+2}+13)/64\) |

For the even branch put \(r=2u\), initially \(u\ge1\); for the odd
branch put \(r=2u+1\), initially \(u\ge0\). The formulas become

\[
\boxed{\mathcal H_0(u)=\frac{3\,9^{9^u+1}+13}{64},\qquad
\mathcal H_1(u)=\frac{3\,9^{3\cdot9^u+1}+29}{64}.}
\tag{4}
\]

The value \(\mathcal H_0(0)=4\), corresponding to the auxiliary index
\(r=0\), is used only to represent a residue class. Every such class
also contains infinitely many admissible positive even indices.

## 2. Exact valuation and period theorem

**Theorem 1.** For \(\epsilon\in\{0,1\}\) and distinct nonnegative
integers \(u,v\),

\[
\boxed{v_2(\mathcal H_\epsilon(u)-\mathcal H_\epsilon(v))
       =v_2(u-v).}
\tag{5}
\]

Each \(\mathcal H_\epsilon\) extends uniquely to a bijective isometry
\(\mathbb Z_2\to\mathbb Z_2\). Its reduction modulo \(2^q\) is a
permutation for every \(q\ge0\).

**Proof.** The elementary lifting identity is

\[
v_2(9^a-9^b)=3+v_2(a-b)\qquad(a\ne b).
\]

In (4), first apply this identity to \(9^u-9^v\), and then to the
outer powers of nine. The factor multiplying \(9^u\) in the outer
exponent is one or three, hence odd. The numerator difference has
valuation \(6+v_2(u-v)\). Division by 64 proves (5).

Both initial values, \(\mathcal H_0(0)=4\) and
\(\mathcal H_1(0)=308\), are integers. Formula (5) gives compatible
injective maps on each finite residue ring, hence bijections because the
domain and codomain each have \(2^q\) elements. Their inverse limits give
the asserted extension and its inverse. This argument also defines the
2-adic meaning of the iterated exponentials without assuming real
exponentiation for a 2-adic argument. \(\square\)

Before this normalization, for distinct indices of the same parity,

\[
v_2(W_r-W_s)=
\begin{cases}
v_2(r-s),&r,s\text{ odd},\\
v_2(r-s)+1,&r,s\text{ even}.
\end{cases}
\tag{6}
\]

Thus odd indices modulo \(2^q\) give every odd \(W\)-residue modulo
\(2^q\) exactly once. For \(q\ge2\), even indices modulo
\(2^{q-1}\) give every \(W\)-residue congruent to one modulo four
exactly once. The common checkpoint removes these forced initial bits.

## 3. Every finite tail word has exactly one parameter class

For \(x\in\mathbb Z_2\), let

\[
\operatorname{par}_q(x)
 =(x\bmod2,C(x)\bmod2,\ldots,C^{q-1}(x)\bmod2).
\]

The usual parity coding has the following elementary exact property: if
\(v_2(x-y)=d<\infty\), the two parity sequences share exactly their
first \(d\) bits. As long as their parities agree, one application of
\(C\) multiplies their difference by either \(1/2\) or \(3/2\),
reducing its valuation by one. At time \(d\) the difference is odd.

Combining this fact with Theorem 1 gives the family-specific statement.

**Theorem 2 (actual word classifier).** Fix a parameter parity
\(\epsilon\) and a word \(w\in\{0,1\}^q\). There is exactly one
residue \(u_w\pmod{2^q}\) such that

\[
\operatorname{par}_q(\mathcal H_\epsilon(u))=w
\quad\Longleftrightarrow\quad u\equiv u_w\pmod{2^q}.
\tag{7}
\]

Equivalently, the admissible original indices form exactly one class

\[
r\equiv2u_w+\epsilon\pmod{2^{q+1}}.
\tag{8}
\]

For distinct \(u,v\), the longest common prefix after their respective
\(H\) checkpoints has length **exactly** \(v_2(u-v)\). In particular,
the complete \(q\)-bit word as a function of \(u\) has exact period
\(2^q\); on a fixed parity branch of \(r\), the exact admissible period
is \(2^{q+1}\).

The finite statement has no exceptional words, discarded branches, or
unproved positivity guard. Each residue class in (8) contains infinitely
many positive original indices, and (3) connects its word to the actual
trajectory of \(N_r\).

At the earlier \(W\) checkpoint this says:

- for odd \(r\), every length-\(q\) word starting in \(1\) occurs in
  exactly one odd index class modulo \(2^q\);
- for even \(r\) and \(q\ge2\), every length-\(q\) word starting in
  \(10\) occurs in exactly one even index class modulo \(2^{q-1}\).

These are statements about initial words of fixed length, not about the
later dynamics of a single parameter.

## 4. Constructive binary lifting with small modular arithmetic

Suppose \(u_q\in[0,2^q)\) already realizes the first \(q\) desired
bits. Define

\[
\eta_q=C^q(\mathcal H_\epsilon(u_q))\bmod2.
\]

The next residue is exactly

\[
\boxed{u_{q+1}=u_q+2^q(w_q\mathbin{\mathrm{xor}}\eta_q),
       \qquad u_0=0.}
\tag{9}
\]

Indeed, \(u_q\) and \(u_q+2^q\) have the same first \(q\) tail bits
and opposite next bits. The full integers in (9) need never be built:
\(\eta_q\) requires only \(\mathcal H_\epsilon(u_q)\bmod2^{q+1}\).

For precision \(p\), set \((a,c)=(1,13)\) or \((3,29)\) according
to the branch. One exact evaluation is

\[
e=\bigl(a(9^u\bmod2^{p+3})+1\bigr)\bmod2^{p+3},
\]
\[
\mathcal H_\epsilon(u)\bmod2^p
 =\frac{(3(9^e\bmod2^{p+6})+c)\bmod2^{p+6}}{64}.
\tag{10}
\]

The division is exact. The order of nine modulo \(2^{p+6}\) is
\(2^{p+3}\), which justifies the exponent reduction. This handles very
large index representatives using integers of size proportional to the
requested precision; it does not construct \(L_r\), \(W_r\), or
\(N_r\).

There is an independent word-to-residue check. If a chronological word
has length \(q\), odd count \(s\), and affine offset \(\beta_w\),
its unique starting residue is

\[
x_w\equiv-3^{-s}\beta_w\pmod{2^q}.
\tag{11}
\]

Lifting \(\mathcal H_\epsilon(u)\equiv x_w\pmod{2^q}\) by its value
bits gives the same residue as the actual-parity recurrence (9). The
checker uses both routes.

For illustration, the least nonnegative representatives giving an
all-odd tail of the displayed length are:

| Tail length \(q\) | Even index \(r\) | Odd index \(r\) |
|---:|---:|---:|
| 4 | 26 | 15 |
| 8 | 250 | 271 |
| 16 | 36,090 | 63,247 |
| 32 | 6,837,669,114 | 1,933,637,391 |

Each row specifies a full class modulo \(2^{q+1}\), not a single
observed input. The receipt also includes 64- and 128-bit lifts.

## 5. Exact phase frequencies and the noninteger all-odd branch

Among a complete set of \(2^q\) parameter residues on either branch,
the number whose next \(q\) steps contain exactly \(s\) odd steps is
\(\binom qs\). This is an exact finite counting consequence of (7).
It is not an independence assumption about successive windows of one
fixed trajectory.

The first full phase starting at \(W_r\) has a particularly simple
classification. Write its maximal odd and even lengths as \((h,e)\).

- Among odd original indices, every pair \((h,e)\) with \(h,e\ge1\)
  occupies exactly one class modulo \(2^{h+e+1}\), namely the class
  with word \(1^h0^e1\) at \(W\). Its density relative to odd indices
  is exactly \(2^{-(h+e)}\).
- Among even original indices, \(h=1\) always. The condition \(e=b\)
  occupies exactly one even class modulo \(2^{b+1}\), with relative
  density \(2^{-b}\).

The corresponding valuation form is also exact. Let
\(u_{\epsilon,-1}\in\mathbb Z_2\) be the unique solution of
\(\mathcal H_\epsilon(u)=-1\), and let \(u_{0,0}\) solve
\(\mathcal H_0(u)=0\). Then

\[
h=1+v_2(u-u_{1,-1})\quad(r=2u+1),\qquad
e=1+v_2(u-u_{0,0})\quad(r=2u).
\tag{12}
\]

For the first identity, \(\mathcal H_1(u)+1=3(W_r+1)/2\).
For the second, \(C(W_r)=2\mathcal H_0(u)\). Apply (5).

On either branch, all the words \(1^q\) are compatible under lifting.
Their index residues converge to \(u_{\epsilon,-1}\), because the
2-adic integer with all-odd Collatz itinerary is \(-1\). Directly,
\(q\) consecutive odd steps are equivalent to
\(x\equiv-1\pmod{2^q}\). However,

\[
\mathcal H_\epsilon(u)>0\qquad(u\in\mathbb Z_{\ge0}),
\]

so this limiting parameter is **not a nonnegative integer**. Every
finite prefix is realized by infinitely many admissible indices, while
no single nonnegative parameter realizes the all-odd infinite branch.
Passing from finite solvability to an actual integer counterexample
would therefore be invalid.

## 6. The exact crossing question left by this normalization

The common initial multiplier at \(H_r\) is

\[
\mu_r=\frac{3^{L_r+2}}{2^{L_r+6}}
     =\frac9{64}(3/2)^{L_r}>1.
\tag{13}
\]

Every earlier initial multiplier is also at least one. The first
\(L_r\) multipliers are powers of \(3/2\); among prefixes of the two
six-bit suffixes the relative multiplier is at least \(3/32\).
Since \(L_r\ge7\), even this minimum gives
\((3/32)(3/2)^{L_r}\ge6561/4096>1\). A subsequent actual tail with
length \(q\) and odd count \(s\) crosses the original coefficient
precisely when

\[
\boxed{2^{L_r+6+q}>3^{L_r+2+s}.}
\tag{14}
\]

Equivalently, its gain \(q\log2-s\log3\) must exceed
\(\log\mu_r\). The ordered-offset threshold established earlier in
the project can then be applied at the *first* such crossing.

For any fixed \(q\), even the formal all-even tail cannot pay this
initial multiplier for all sufficiently large \(r\). Thus a fixed
additive tail budget is already excluded by size. The isometry result
adds a different fact: no finite word can be ruled out merely because
the input belongs to this residual family, once the forced initial bits
have been removed. The exact word classifier does not supply a
parameter-dependent bound on when (14) happens.

A finite catalogue of fixed contracting tail prefixes cannot cover all
positive parameter indices: the all-odd branch has no such prefix, and
every finite neighborhood of it contains positive original indices.
This does not exclude a growing word description, a polynomial bound in
\(L_r\), or an argument using ordinary size together with parameter
congruences. Exact finite binomial counts likewise do not supply a
crossing bound for every parameter or prove a density-one statement
with the growing threshold \(\log\mu_r\).

## 7. Provenance and checks

General 2-adic parity coding and its conjugacy with the binary shift are
classical. See Daniel J. Bernstein and Jeffrey C. Lagarias, *The 3x + 1
Conjugacy Map*, Canadian Journal of Mathematics **48** (1996), 1154–1169,
DOI [10.4153/CJM-1996-060-x](https://doi.org/10.4153/CJM-1996-060-x).
The [publisher page](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13)
states the conjugacy and the finite residue permutations. The proof of
the parity-prefix fact needed here is given above; no additional result
from that paper is assumed. The particular checkpoint formulas,
parameter isometries, and family-specific lifting statements are derived
here.

Run `python collatz_ordinal/actual_parity/structure/structure.py` from the
repository root. The checker uses only Python's standard library and
does not import a repository Collatz implementation. It checks:

- direct integer trajectories through the common checkpoint for
  \(r=1,\ldots,8\), including every actual bit and the absence of an
  earlier coefficient crossing;
- the nested-power modular evaluator against a separate base-three
  exponent evaluation;
- the exact valuation formulas at many independent parameter pairs;
- every parameter residue at every tail length up to twelve, with
  bijectivity and exact binomial word counts;
- actual-parity lifting against affine word inversion followed by value
  lifting, including 128-bit structured and hash-derived words;
- the initial full-phase residue classifications and the displayed
  all-odd examples.

The adjacent receipt records exact counts and hashes. These controls
check the implementation; the all-parameter claims rest on the proofs
above.
