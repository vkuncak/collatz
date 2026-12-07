# Fixed prefixes into Mersenne anchors: an exact obstruction and classifier

## Result and scope

For the residual inputs

\[
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1,\qquad r\ge1,
\]

consider an arbitrary finite parity word \(Q\) that takes a smaller
positive source to the anchor

\[
A_{L_r,k}=3^k2^{L_r}-1,\qquad k\ge1.
\]

The word need not consist of a prescribed number of complete phases.
If it has \(s\) odd steps, then

\[
\boxed{s\ge k+r+2.}                                      \tag{1}
\]

More strongly, **a fixed pair \((Q,k)\) can work for at most one residual
index \(r\)**. That index, if any, is obtained by one ternary valuation
of the word's affine offset. Thus no finite catalogue of fixed prefixes
at fixed anchor indices covers infinitely many of these residual inputs.
This rules out a concrete extension of the existing six-phase family;
it does not rule out words whose structure or length changes with \(r\).

The proofs below are ordinary finite algebraic arguments. They do not
depend on an empirical Collatz bound, a finite first-hit table, or an
unproved rational-approximation estimate. The companion code supplies
separately scoped finite checks and searches.

## 1. Affine data and parity realization

Use the shortcut map

\[
C(n)=\begin{cases}n/2,&n\equiv0\pmod2,\\(3n+1)/2,&n\equiv1\pmod2.
\end{cases}
\]

It will be convenient to extend this definition to all integers during
a proof. Nonpositive integers remain nonpositive under this extension.
The unrestricted positive orbit of one is \(1,2,1,2,\ldots\).

For a chronological parity word \(Q\) of length \(h\), with \(s\)
odd bits, write

\[
F_Q(x)=\frac{3^s x+\beta}{2^h},\qquad \beta\ge0.
                                                               \tag{2}
\]

Composition computes \(\beta\) without any orbit assumptions: initialize
\(\beta=0\); at bit position \(j\), a zero leaves it unchanged and a
one replaces it by \(3\beta+2^j\).

**Integer realization lemma.** If \(x\in\mathbb Z\) and
\(F_Q(x)\in\mathbb Z\), then the actual parity itinerary of \(x\)
for \(h\) steps is \(Q\).

Indeed, integrality in (2) selects one residue class of \(x\) modulo
\(2^h\), because \(3^s\) is odd. Each chronological parity word also
selects one such class: induct on its length, using the first parity bit
and then dividing by two. These are the same classes, or equivalently
the same induction can be applied directly to the numerator in (2).
The assertion applies to negative integers as well as positive ones.

For \(N_L=2^L-1\), define

\[
T=2^h+\beta,\qquad A=2^h3^k,\qquad D=3^s.
\]

The candidate inverse and its exact comparison are

\[
m_L=\frac{A2^L-T}{D},\qquad
D(N_L-m_L)=(D-A)2^L+T-D.                         \tag{3}
\]

Thus the comparison is an affine polynomial in \(2^L\), with its
arithmetic guard retained explicitly.

## 2. The anchor depth theorem

**Theorem 1.** Let \(N>1\) be odd, let \(S\ge0\) and \(k\ge1\)
be integers, and suppose \(N\equiv1\pmod{3^S}\). If an actual word
\(Q\) takes a positive integer \(m<N\) to

\[
3^k(N+1)-1,
\]

then its number of odd steps satisfies \(s\ge k+S+1\).

**Proof.** Suppose instead that \(s\le k+S\), and set

\[
\alpha=2^h3^{k-s},\qquad a_k=2\cdot3^k-1,\qquad
m_0=\operatorname{Inv}_Q(a_k)=m-\alpha(N-1).
                                                               \tag{4}
\]

The assumed ternary divisibility makes \(\alpha(N-1)\) an integer,
even when \(s>k\). Consequently \(m_0\) is an integer and
\(F_Q(m_0)=a_k\) is an integer. By the integer realization lemma,
the whole lifted word is actual. Since \(a_k\ge5>0\) and
nonpositive integers cannot reach a positive integer, \(m_0\ge1\).

The identity \(m=m_0+\alpha(N-1)<N\) now forces \(\alpha<1\).
On the other hand, (2) at the lifted endpoint gives

\[
m_0=\alpha(2-3^{-k})-\frac{\beta}{3^s}<2\alpha<2.
\]

Hence \(m_0=1\), but the orbit of one never reaches \(a_k\ge5\).
This contradiction proves the theorem. \(\square\)

The residue depth of the particular family is exact:

\[
N_r-1=2\bigl(4^{3^r}-1\bigr),\qquad
v_3(N_r-1)=1+r.                                    \tag{5}
\]

The last identity follows from
\(v_3(4^u-1)=1+v_3(u)\). Applying Theorem 1 with \(S=r+1\)
gives (1). This conclusion holds even when both \(Q\) and \(k\)
are allowed to vary with \(r\).

The theorem resembles the earlier lift for checkpoints inside the
original initial odd run, but has a simpler realization step. Here the
lifted endpoint \(2\cdot3^k-1\) is an ordinary integer, so all of
\(Q\) is an actual lifted itinerary. There is no formal suffix to bound.

## 3. Exact exponent guards

Suppose a smaller source exists at an anchor. Theorem 1 with \(S=0\)
first gives \(s>k\). Put

\[
d=s-k\ge1.
\]

Integer inversion in (3) forces

\[
v_3(T)=k,\qquad t=T/3^k\in\mathbb Z,\quad 3\nmid t,
                                                               \tag{6}
\]

and the remaining condition is exactly

\[
2^{h+L}\equiv t\pmod{3^d}.                         \tag{7}
\]

The order of two modulo \(3^d\) is \(2\cdot3^{d-1}\). An exponent
that gives one must be even; applying
\(v_3(4^u-1)=1+v_3(u)\) proves the stated exact order. Since this
equals the number of units modulo \(3^d\), (7) selects precisely one
exponent residue class

\[
L\equiv\ell_Q\pmod{2\cdot3^{d-1}}.                 \tag{8}
\]

If \(A<D\), positivity and the smaller-source inequality in (3)
hold for every sufficiently large positive exponent in (8), so this is
a genuine infinite guarded family. The exceptional limiting class
\(\ell_Q\equiv1\) cannot occur in this contracting situation:
it would make \(\operatorname{Inv}_Q(2\cdot3^k-1)\) an integer;
integer realization makes it positive, while (4)'s endpoint formula
makes it strictly less than two. The same orbit-of-one contradiction
then applies.

If \(A>D\), (3) permits smaller sources only below a finite size
cutoff. Equality \(A=D\) is impossible: \(2^h=3^{s-k}\) would
force \(h=0\) and \(s=k\), inconsistent with \(s=0\) and \(k\ge1\).
The theorem in the next section covers both slope cases.

## 4. At most one residual index, and its valuation formula

**Theorem 2.** Fix \(Q\) and \(k\ge1\). There is at most one
\(r\ge1\) for which its inverse source at \(A_{L_r,k}\) is a
positive integer smaller than \(N_r\).

**Proof.** If there is such a source, Theorem 1 gives

\[
d=s-k\ge r+2,\qquad 1\le r\le d-2.                 \tag{9}
\]

Within this range the numbers \(L_r=1+2\cdot3^r\) are distinct
positive integers less than \(2\cdot3^{d-1}\). They therefore have
distinct residues modulo the period in (8). That guard selects one
residue, so it can select at most one of them. \(\square\)

**Corollary 3 (direct classifier).** Assuming (6), define

\[
E=t-2^{h+1}.
\]

If \(E=0\), there is no residual hit. If \(E\ne0\), the only
possible hit is

\[
\boxed{r=v_3(E)-1,\qquad 1\le r\le d-2.}           \tag{10}
\]

One must still check (7), source positivity, and the strict comparison
in (3); the valuation condition alone is not sufficient.

To prove (10), rewrite (7) at \(L_r\) as

\[
t\equiv2^{h+1}4^{3^r}\pmod{3^d}.
\]

The difference from \(2^{h+1}\) has exact ternary valuation \(r+1\),
which is less than \(d\) by (9). Adding a multiple of \(3^d\)
cannot change it. The case \(E=0\) cannot have that finite valuation.

A catalogue of \(M\) fixed pairs \((Q,k)\) therefore covers at most
\(M\) residual indices. This remains true if its anchor indices differ.
It is stronger than saying that each pair eventually fails: each pair
can contribute only one index in the entire family.

## 5. The existing positive family as a control

The prior six-phase construction uses the five-phase prefix

\[
Q=\mathtt{1111011100101111110100},\quad
h=22,\quad s=15,\quad\beta=26438939,\quad k=1.
\]

Here

\[
T=30633243,
\quad t=10211081,
\quad E=10211081-8388608=1822473,
\quad v_3(E)=3.
\]

The classifier consequently forces \(r=2\) before constructing the
Mersenne integer. The full congruence and comparison pass, giving

\[
N_2=524287,
\quad m=459759,
\quad A_{19,1}=1572863.
\]

Its infinite exponent class remains
\(L\equiv19\pmod{3188646}\). Theorem 2 explains why changing to
another fixed prefix can give another infinite exponent class without
thereby giving an infinite subfamily of the particular \(N_r\).

## 6. A length bound for the noncontracting case

For fixed \(h,s\), the affine offset satisfies

\[
\beta\le2^{h-s}(3^s-2^s),\qquad T\le2^{h-s}3^s.     \tag{11}
\]

For the \(i\)-th odd bit, numbered from zero, its position is at most
\(h-s+i\). In the final offset its contribution is
\(2^{j_i}3^{s-1-i}\). Bounding each position and summing the geometric
difference proves (11); the extremal word is \(0^{h-s}1^s\).

If \(A>D\) but the source is smaller, (3) and \(A-D\ge1\) give

\[
2^L\le(A-D)2^L<T-D<T\le2^{h-s}3^s.
\]

Consequently

\[
\boxed{L<h-s+s\log_2 3\le h\log_2 3.}              \tag{12}
\]

Thus a prefix with inverse slope greater than one needs length
proportional to the Mersenne exponent. This supports focusing a search
for short prefix certificates on the contracting case, while retaining
the exact margin for a complete decision about any supplied word.

## 7. Verification and bounded constructive searches

The executable `prefixes.py` has three commands:

```sh
python prefixes.py check
python prefixes.py classify 1111011100101111110100 --k 1
python prefixes.py search --r 3 --k 1 --depth 64 --node-cap 2000000
```

The default finite controls compare the classifier and its integer-only
size comparisons with direct inverse arithmetic for every word of
length zero through twelve, \(k\in\{1,2,3\}\), and
\(r\in\{1,2,3\}\): **73,719 comparisons**, all passing. They also
replay the known positive length-22 word and verify (11) on every word
in that finite range. These are checks of the implementation, not the
proofs of Theorems 1 and 2.

Backward search starts at the anchor. An even predecessor is always
\(2y\); an odd predecessor exists exactly when \(y\equiv2\pmod3\)
and is \((2y-1)/3\). Breadth-first expansion considers all words,
including words that do not end at complete-phase boundaries. Earlier
visits to an identical integer subsume later visits. With \(j\) inverse
steps remaining, every possible predecessor \(x\) satisfies

\[
x+1\ge(2/3)^j(y+1).
\]

The search therefore prunes only when this lower bound already exceeds
\(N_r\), which precludes \(x<N_r\). The bound also excludes stopping
earlier, since using fewer inverse steps has a larger lower envelope.

For \(r=3\), \(L_3=55\) and \(N_3=36028797018963967\), the
following searches exhaust their full word-length cap without reaching
the two-million-node cap:

| Anchor index | Word-length cap | Visited states | Pruned branches | Smaller source |
|---|---:|---:|---:|---|
| \(k=1\) | 44 | 2,872 | 966 | None within the cap |
| \(k=2\) | 44 | 2,731 | 913 | None within the cap |
| \(k=1\) | 64 | 48,997 | 16,351 | None within the cap |
| \(k=2\) | 64 | 46,268 | 15,391 | None within the cap |

The corresponding JSON receipts state the exact caps and completion
status. This is an absence result only through length 64 for those two
anchors. It does not exclude longer prefixes or other anchor indices.

## 8. Consequence for the next research target

The fixed-prefix extension has a complete structural answer: every
successful pair has an exact exponent guard, and each pair addresses at
most one of the designated residual inputs. To reach infinitely many
\(N_r\) through these anchors, a construction must use infinitely many
different pairs and satisfy the growing lower bound (1). A useful next
question is whether a finitely described *variable* word, for example
a repeated-block family, can satisfy the offset congruence while
preserving the positive affine source margin. That question is not
answered by a larger finite catalogue.
