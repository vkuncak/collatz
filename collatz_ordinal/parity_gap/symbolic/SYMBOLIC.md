# What bounded repetitions do and do not imply about parity balance

## Established conclusions

There is an explicit infinite binary word with all of the following
properties:

1. Every nonempty prefix has strictly expanding Collatz coefficient.
2. Every odd run has length two or three, and every even run has length
   one.
3. No factor is a fourth power of a nonempty word, at any position.
4. Its factor complexity is linear in the factor length.
5. Every finite prefix is realized at the canonical checkpoint of
   infinitely many positive residual indices.

Thus bounded individual runs and bounded repeated words, even in a much
stronger form than the established Yu repetition bound, do not imply
cumulative balance as assertions about binary words.

The same example also has a useful arithmetic resolution. Its unique
2-adic Collatz seed is irrational, and no residual checkpoint can follow
it for as many as \(21L_r+45\) steps. This particular infinite symbolic
obstruction is therefore **not an integer counterexample**. The
irrationality and finite-prefix exclusion use the arithmetic of the
whole word; the local repetition bounds do not supply them.

A precise low-complexity condition does imply a crossing: if the entire
actual infinite tail has at most \(n\) distinct factors of length
\(n\), it is eventually periodic with preperiod plus period at most
\(n\). Positivity then forces the period to contract. Section 6 gives
an explicit crossing bound and distinguishes this condition from the
mere linear complexity of the constructed word.

## 1. The word and its coefficient growth

Let \(t=(t_j)_{j\ge0}\) be the Thue--Morse sequence,

\[
t_j=\operatorname{popcount}(j)\bmod2,
\qquad t_{2j}=t_j,\quad t_{2j+1}=1-t_j.
\]

Use the two chronological Collatz words

\[
A=110,\qquad B=1110,
\]

and define

\[
\mathcal W=h(t),\qquad h(0)=A,\quad h(1)=B.
\tag{1}
\]

It starts

```text
110111011101101110110110111011101101101110110111...
```

The block multipliers are \(9/8\) and \(27/16\), both greater than
one. Inside either block the odd steps first increase the multiplier;
the final even step leaves it above its value at the block start.
Hence every nonempty prefix expands.

There is also a direct count statement. If a prefix of length \(q\)
has \(s(q)\) ones, then

\[
\boxed{3s(q)\ge2q.}
\tag{2}
\]

Each complete block satisfies this inequality, and a partial block
consists only of ones. Therefore, for \(q>0\),

\[
3^{3s(q)}\ge9^q>8^q=2^{3q},
\qquad \frac{3^{s(q)}}{2^q}>1.
\tag{3}
\]

In fact the limiting odd density is \(5/7\). Among the first \(m\)
Thue--Morse letters the number of ones differs from \(m/2\) by at most
one half, because every aligned pair is \(01\) or \(10\). At complete
block boundaries the encoded length and odd count are respectively
\(3m+a\) and \(2m+a\), where \(|2a-m|\le1\). A partial block
changes each by at most three. Thus

\[
s(q)=\frac57q+O(1).
\tag{4}
\]

This density is larger than both the coefficient-crossing threshold
\(\log_3 2\) and the proposed canonical-tail bound \(17/32\).

## 2. An elementary cube-free proof for the control sequence

The cube-free property of Thue--Morse is classical. Here is the short
argument sufficient for this construction.

Suppose \(t\) contains a cube of period \(p\), and choose one with
the least possible \(p\).

If \(p\) is even, take every second letter of that factor. The
identities \(t_{2j}=t_j\) and \(t_{2j+1}=1-t_j\) give a cube of
period \(p/2\) in \(t\), possibly after complementing every letter.
This contradicts minimality.

If \(p\) is odd, adjacent letters at every even absolute position are
different. For an odd absolute position \(i\) among the first \(p\)
adjacencies of the cube, shift the pair by \(p\); it is now an aligned
even-position pair, still within the cube. Periodicity transfers the
inequality back. Hence the first \(p+1\) letters alternate. Since
\(p\) is odd, their first and last letters differ, contradicting
period \(p\). Both cases are impossible.

This proves that no factor of \(t\) is \(U^3\) for a nonempty
word \(U\).

## 3. Fourth powers are impossible in the encoded word

**Theorem 1.** No factor of \(\mathcal W\) is \(V^4\) for a
nonempty binary word \(V\).

**Proof.** Let \(z\) be the number of zeros in \(V\).

If \(z=0\), the alleged factor contains at least four consecutive
ones. The encoding (1) has odd runs of length at most three.

If \(z\ge1\), the factor \(V^4\) has \(4z\) zeros. Its successive
zero gaps form a sequence with period \(z\). The first \(3z\) gaps
exist because \(4z-1\ge3z\), and they form three copies of one
length-\(z\) gap block. Every zero in \(\mathcal W\) ends one code
block, so consecutive gaps are exactly the consecutive values
\(3+t_j\). Subtracting three from these \(3z\) gaps gives a cube in
the original Thue--Morse sequence, contradicting Section 2. \(\square\)

The integer power bound is sharp for this encoding: it is not
cube-free. The image of the initial control word \(0110\) is

\[
11011101110110,
\]

whose positions 1 through 12, indexed from zero, are
\((1011)^3\). In particular, no assertion of cube-freeness of the
encoded word is used.

## 4. Linear complexity and actual finite parameter lifts

Let \(p_x(n)\) denote the number of distinct length-\(n\) factors of
an infinite word \(x\). The substitution
\(\mu(0)=01,\mu(1)=10\) fixes \(t\).

Choose \(k\) with \(m\le2^k<2m\). Every length-\(m\) factor of
\(t\) is contained in \(\mu^k(ab)\) for a two-letter factor \(ab\),
starting at an offset smaller than \(2^k\). There are at most four
such pairs. Therefore

\[
p_t(m)\le4\cdot2^k<8m.
\]

A length-\(n\) factor of \(\mathcal W\) is determined by a factor of
\(t\) of length \(m=\lceil n/3\rceil+1\) and a starting offset
in \(\{0,1,2,3\}\). These \(m\) image blocks cover at least
\(n+3\) symbols. Consequently

\[
\boxed{p_{\mathcal W}(n)
 \le32\bigl(\lceil n/3\rceil+1\bigr).}
\tag{5}
\]

The word is not eventually periodic, because any eventually periodic
word contains fourth powers. The elementary low-complexity argument in
Section 6 therefore also gives \(p_{\mathcal W}(n)\ge n+1\) for
every \(n\).

The actual-tail classifier already proved in
`../../actual_parity/structure/STRUCTURE.md` applies to every finite
prefix \(\mathcal W[0:q]\). On either parity branch of the original
index \(r=2u+\epsilon\), exactly one class \(u\pmod{2^q}\) realizes
that prefix at the canonical checkpoint \(H_r\). Every class contains
infinitely many admissible positive indices.

The order of quantifiers matters: for each fixed \(q\) there are
such indices, but they change as \(q\) grows. One cannot substitute
\(q=4L_r\) after selecting the index and infer a failure of the
actual \(4L_r\) balance condition.

## 5. The exact seed is irrational: an arithmetic resolution

This section records the independently checked seed identity and the
arithmetic exclusion developed in `../approximants/RESULTS.md`.

The affine maps of the two code blocks are

\[
F_A(x)=\frac{9x+5}{8},\qquad F_B(x)=\frac{27x+19}{16}.
\]

Grouping aligned Thue--Morse pairs, the words \(AB\) and \(BA\)
both have length seven and five odd steps, with maps

\[
F_{AB}(x)=\frac{243x+287}{128},\qquad
F_{BA}(x)=\frac{243x+251}{128}.
\tag{6}
\]

Put

\[
\lambda=\frac{128}{243},\qquad
P(z)=\prod_{j\ge0}(1-z^{2^j})
     =\sum_{j\ge0}(-1)^{t_j}z^j.
\]

The unique 2-adic seed having itinerary \(\mathcal W\) is

\[
\boxed{\xi=-\frac{269}{115}-\frac2{27}P(\lambda).}
\tag{7}
\]

Indeed, the offset of the \(j\)-th seven-bit block is
\(269+18(-1)^{t_j}\). Repeated inverse affine substitution yields
\(-\frac1{243}\sum_{j\ge0}(269+18(-1)^{t_j})\lambda^j\),
which is (7). The sum converges in \(\mathbb Z_2\).

Here is the arithmetic reason this seed cannot be an integer. Set

\[
R(z)=\frac{1-2z}{1-z},\quad N=2^m,\quad
P_m(z)=\prod_{j<m}(1-z^{2^j}).
\]

The series \(P(z)-R(z)\) begins \(2z^3+2z^5+2z^6+\cdots\),
and every coefficient is zero or two. Thus for \(v_2(z)>0\),

\[
v_2(P(z)-R(z))=1+3v_2(z).
\]

The approximant \(P_m(\lambda)R(\lambda^N)=U/D\) has

\[
D=243^{N-1}(243^N-128^N),
\]
\[
U=\left(\prod_{j<m}(243^{2^j}-128^{2^j})\right)
   (243^N-2\cdot128^N).
\tag{8}
\]

For \(N\ge2\), \(0<U<D<243^{2N}\), and \(D\) is odd.
The functional product identity gives the **exact** error

\[
\boxed{v_2(P(\lambda)-U/D)=21N+1.}
\tag{9}
\]

If \(P(\lambda)=a/b\) were rational in lowest terms, both \(a\)
and \(b\) would be odd because \(P(\lambda)\) is a dyadic unit.
The nonzero integer \(aD-bU\) would then have absolute value at least
\(2^{21N+1}\), but at most \((|a|+|b|)D\). This is impossible as
\(N\to\infty\), since

\[
2^{21}>243^2.
\]

Hence \(P(\lambda)\), and therefore \(\xi\), is irrational.
No integer of either sign has the entire itinerary \(\mathcal W\).
In particular, the nested parameter classes of Section 4 converge to
a 2-adic parameter that is not a nonnegative integer.

The approximants component also proves the quantitative statement

\[
\boxed{\text{The actual tail at }H_r\text{ disagrees with }
       \mathcal W\text{ within fewer than }21L_r+45\text{ bits}.}
\tag{10}
\]

For clarity, the key comparison uses the least power of two
\(N\ge\max(8,(L_r+2)/2)\) and \(e=21N+2\). A match through
\(e+1\) bits would force valuation \(e\) for the positive integer

\[
I=3105DH_r+7263D+230U.
\]

Yet its ordinary size is strictly less than \(2^e\). This contradicts
divisibility by \(2^e\). The chosen \(N<L_r+2\) yields (10).
The complete height calculation and generalized approximants are in
the cited component.

Excluding one explicit infinite word, even with a linear disagreement
bound, does not establish cumulative parity balance for every actual
tail. It does show why arithmetic constraints on the full description
can succeed where local repetition bounds alone cannot.

## 6. A complexity condition that really does force a crossing

The threshold below is an elementary form of the classical
Morse--Hedlund theorem, followed by a Collatz-specific consequence.

**Theorem 2.** Suppose the entire actual infinite parity tail beginning
at \(H_r\) has factor complexity \(p(n)\le n\) for some \(n\ge1\).
Then the original trajectory has a coefficient crossing by time

\[
\boxed{L_r+6+n+n2^n(L_r+n).}
\tag{11}
\]

**Proof of eventual periodicity.** Factor counts of a right-infinite
word are nondecreasing, and \(p(0)=1\). The bound \(p(n)\le n\)
implies \(p(\ell+1)=p(\ell)\) for some \(\ell<n\). Every
length-\(\ell\) factor consequently has exactly one right extension.
The successive factors form a deterministic walk on at most
\(p(\ell)\le n\) states. Hence the word has the form
\(UV^\infty\) with

\[
a=|U|,\quad b=|V|\ge1,\qquad a+b\le n.
\]

**Why the eventual period contracts.** Let the positive actual state
after \(U\) be \(z\), and write
\(F_V(x)=(3^s x+\beta)/2^b\). For every \(k\), the actual
realization of \(V^k\) implies

\[
2^{kb}\mid (3^s-2^b)z+\beta.
\]

The fixed integer on the right must be zero. If \(3^s>2^b\), it is
positive, because \(z>0\) and \(\beta\ge0\). Equality of the two
powers is impossible for \(b\ge1\). Therefore \(3^s<2^b\).

**Explicit crossing time.** The original coefficient at \(H_r\) is
less than \(2^{L_r-2}\), and the prefix \(U\) multiplies it by less
than or equal to \(2^a\). The period multiplier is at most
\(1-2^{-b}\). Since

\[
(1-2^{-b})^{2^b}<\frac12,
\]

after \(2^b(L_r+a)\) period copies the original coefficient is
below one. The tail length used is
\(a+b2^b(L_r+a)\le n+n2^n(L_r+n)\), proving (11).
\(\square\)

This hypothesis concerns the factor language of the **entire** actual
tail, not a finite sample of it. No such uniform low-complexity property
has been established for the residual family. If a fixed \(n\) did
work uniformly, (11) would be linear in \(L_r\), and the existing
polynomial first-crossing threshold would give actual descent for all
sufficiently large \(r\), with smaller cases handled separately.

The constructed word \(\mathcal W\) has linear complexity but fails
\(p(n)\le n\) at every length. Thus “linear complexity” is not a
substitute for this much stronger threshold.

## 7. Sources, independent checks, and boundaries

The Thue--Morse construction and its classical stronger overlap-free
property are documented in Jean-Paul Allouche and Jeffrey Shallit,
*The Ubiquitous Prouhet--Thue--Morse Sequence*, especially Sections 2
and 3.1:

<https://cs.uwaterloo.ca/~shallit/Papers/ubiq15.pdf>

For the classical complexity criterion and its right-infinite form,
see Theorem 4 of Julien Cassaigne and François Nicolas,
*On the Morse--Hedlund complexity gap*:

<https://arxiv.org/pdf/0903.1627>

The elementary proofs needed here are included above. The special
encoding, dyadic seed, and its arithmetic consequences are derived in
this project; no generic claim about irrationality of automatic Collatz
itineraries is assumed.

Run `python collatz_ordinal/parity_gap/symbolic/verify_symbolic.py`.
The checker uses exact arithmetic and no repository imports. It checks
all possible cube or fourth-power periods in its stated finite sample,
prefix coefficient inequalities, the explicit cube witness, two routes
to the Thue--Morse generating function, the seed identity, exact Padé
error valuations, actual residual parameter lifts, and small finite
controls for the low-complexity implication. The receipt states all
finite scopes and hashes; the infinite claims rest on the proofs.
