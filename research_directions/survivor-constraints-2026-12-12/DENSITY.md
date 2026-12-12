# Few sources have any smaller-S merger through the exit

## Theorem 3. Uniform bounds with unrestricted incoming arms

Use the shortcut map and $S=20+27\mathbb Z_{\ge0}$. For each $h\ge15$,
$u=1,2$, take the entire infinite progression
$$
P_{h,u}=\{x>0:x\equiv X=20+u3^{17}\pmod{3^{18}},\
              \text{actual prefix }(111100)^h0000011\}.
$$
Let $A=6h+7$, $B=4h+2$. The relative natural density in $P_{h,u}$ of
sources admitting **any** meeting
$$
T^a x=T^b y,\qquad 0\le a\le A,\quad 0<y<x,\quad y\in S,\quad b\ge0
$$
exists and is strictly less than

| Unit $u$ | Upper bound | Lower bound for the fraction with no such meeting |
|---:|---:|---:|
| 1 | 0.009 | 0.991 |
| 2 | 0.024 | 0.976 |

In particular neither progression admits a complete cover through the
exit, even by **arbitrary source-dependent words of unbounded length**.
The two progressions have the same step, so the upper bound for their
union is 0.0165. These are upper bounds, not estimates of the precise
density. All inequalities use the original $x$.

The same upper bounds hold as limsup bounds for the fractions in
dyadic blocks $[2^n,2^{n+1})$ with any moving $15\le h\le n/2000$.
The proof below is computer-assisted. It uses [Theorem 1](EARLY.md),
[the late endpoint lemma and Theorem 2](LATE.md) and the
[finite certificate](CHECKS.md). No assumption of randomness on
a fixed orbit or independence between different inverse words is made.

### A pointwise consequence

Every such meeting requires odd excess at least
$\max(21,v_3(x-X)-2)$. The first point at which the inverse arm has
used $B+15$ odd inversions, measured from the padded exit, has depth
at least $A+27$. These claims hold for **each** input, with no density
exception.

## 1. Cut the inverse arm at a fixed number of odd inversions

Retain the notation $z,J_j,k_j,s_j,m_j,\rho_j$ of Theorem 1.
Extend the arms to meet at $z=T^A x$ and write $q=k_d-B$.
Theorem 1 gives $q\ge16$, so the cut at the first $k_j=B+15$
exists for every meeting. The same is true of any word contributing
a nonempty eventual congruence in Theorem 2 since that word is valid
on arbitrarily large members of the progression.

At the first $k_j=B$, write $j=A+\ell$. Lemma 1 gives $2\ell=m_j\ge-2$.
Its proof applies to the whole prefix through this point, even when
$j>A$. Evaluate at the formal reference $X$, replacing $x$ in
$z=\lambda(x+65/17)+\alpha$, where $\lambda=3^B/2^A$ and
$\alpha=2135/2176$. Write $z_X$ for this rational value. We obtain
$$
2^\ell(X-12)\le J_j(z_X)<2^\ell(X+5).
$$
Indeed $|s_j|\le268\cdot2^\ell$ and $J_j(\alpha)\le 2^\ell\alpha/\lambda$.

Now denote the cut with $B+15$ odd inversions by $A+r$, so
$r\ge\ell+15\ge14$. Set $P=3^{15}$, $R_r=2^r/P$, $v=J_{A+r}(z_X)$.
Then
$$
J_{A+r}(z)=v+R_r(x-X).
$$
The perturbation is divisible by 27 and even. Thus $v$ is an odd integer
coprime to 3 since the last cut letter is $O$. In fact
$$
R_r(X-900)\le v < R_r(X+5). \tag{1}
$$
To prove the lower bound, divide every intermediate value by its current
coefficient relative to $x$. An $E$ does not change this normalized
value. An $O$ subtracts $1/(2\rho)$ where $\rho$ is the coefficient
just before the letter. The total further subtraction is at most
$2^{-\ell}((3/2)^{15}-1)<888$ by ignoring intervening doublings.
This proves (1) and the same bounds with $x$ at the actual cut.

## 2. A finite filter valid simultaneously for all h

The interval in (1) contains many impossible values. At time $A$
in the inverse word, Theorem 1 already gave the positive integer
$Q=J_A(z_X)$ with
$$
3^D(X-12)\le Q<3^D(X+5),\qquad D=B-k_A\ge0.
$$
The next $r$ inverse letters go from $Q$ to the integer $v$ and so
are actual. Equivalently $T^r v=Q$ with exactly $D+15$ odd steps.

Use $w=v-9u2^r$. This shift removes the unit since $9u2^r=R_r(X-20)$.
It preserves the first $r$ parities even when $w$ is negative, using
the same parity map on signed integers. Consequently the following
tests are necessary:
$$
\begin{aligned}
 &-880 R_r\le w\le25 R_r,\quad w\text{ odd},\quad 3\nmid w,\\
 &D=o_r(w)-15\ge0,\qquad 8\cdot3^D\le n=T^r w\le25\cdot3^D,\\
 &s_A=17n-405\cdot3^D,\qquad s_A^2\le268^2\,8^D .
\end{aligned} \tag{2}
$$
Here $Q=n+9u\,3^{15+D}$ and $m_A=3D$. Endpoints are rounded outward.

For $14\le r\le35$ the check uses all of (2) and reverses $s_A$
by the deterministic map in Lemma 1. A depth-seven root with $k_7$
odd inversions must occur after some $t=6h\ge90$ reverse steps with
$o$ odd steps satisfying $2t-3(o+k_7-2)=3D$. Including every possible
circuit is a single linear equation in the number of repeats. When
the circuit adds zero weight, the checker even allows a match that
would fail the time condition. For $36\le r\le40$ the check uses only
the first two lines of (2). For $r\ge41$ we use just (1) and oddness.
All relaxations enlarge the upper bound.

There are no candidates with $r\le26$. This proves the pointwise
depth statement. If only five or fewer further odd inversions remained,
the actual final value plus one would be at least
$(2/3)^5 (2^{27}/3^{15})(x-900)>x$ since $2^{32}>3^{20}$ and
$x>64^{15}$. This uses $O(v)+1=(2/3)(v+1)$ and $E(v)+1\ge v+1$
for positive $v$. It contradicts $y+1\le x$, proving $q\ge21$.

## 3. Pay for every possible continuation with one residue weight

Use the nonnegative integers $W_i$ in [check_density.py](check_density.py),
indexed by residues modulo 27, normalized by $f_i=W_i/W_{20}$.
They are zero on multiples of 3. The 27 integer identities checked there are
$$
4W_i=W_{2i}+3\sum_{3j+1\equiv 2i\bmod27} W_j,\qquad f_{20}=1. \tag{3}
$$
These weights can be found by solving the homogeneous system (3) with
one normalization. Only the displayed identities and signs are needed.

For a fixed $r,v$, consider the cut value as the source ranges over the
whole progression $P_{h,u}$. Its step is $27\cdot2^{A+r}$, by the
exact source step $3^{18}2^A$. For a fixed subsequent word the remaining
parameter is restricted by congruences. Within each surviving cylinder
the current value with residue $i$ ranges in a progression with step
27 times a power of two. This holds initially and is preserved under
$E$. For $O$, if $i\not\equiv2\bmod3$ no child is possible. Otherwise
the next digit splits the parameter in three equal classes giving exactly
the three residues $j$ in (3). Each child step again has the required
form. A multiple of 3 can never reach $S$ in reverse. These are exact
relative counts for each finite word.

Assign a node with coefficient $\rho$ and residue $i$ the mass
$f_i/\rho^2$ times its relative cylinder measure. An $E$ multiplies the
coefficient by 2. An $O$ multiplies it by $2/3$. Hence (3) says the
sum of child masses equals the parent mass, including both types of
inverse choice. Their cylinders can overlap. Stop a path on its first
visit to residue 20 with coefficient at most one. The mass there
dominates its cylinder measure. Summing over stopped nodes in any
finite tree and then taking the increasing limit bounds the union
of all successful suffixes by
$$
f_{v\bmod27}/R_r^2. \tag{4}
$$
Every word kept by Theorem 2 reaches such a node. Overlaps between
different prefixes giving the same $r,v$ require no new payment:
**their actual cut values are the identical function of $x$**.
Ignoring any extra prefix guards is safe. Every realizable prefix
has its cut value positive over the whole progression by (1).

## 4. Summation and transfer to ordinary integers

Sum (4) over the retained $w$ for $14\le r\le40$, using
$v=w+9u2^r$. The two upper sums rounded up to millionths are
0.007225 and 0.021506. For larger $r$, each group of 27 consecutive
odd numbers sees all residues once. The interval has length $905 R_r$,
so every residue occurs at most $905R_r/54+1$ times among odd candidates.
With $I=3^{15}/2^{41}$ the total tail is at most
$$
\left(\sum_i f_i\right)
\left(\frac{905}{54}\,2I+\frac43 I^2\right)<0.001554.
$$
The exact sums give the claimed bounds by Theorem 2. That transfer is
essential: an infinite union of small congruences alone would give no
such upper bound on the density of actual integers.

For moving $h$ in the stated range use the proof of Theorem 2 directly.
Then $A\le0.003n+7$, $z< (81/64)^h x\le U$, and the block has
$\gg H^{0.997}$ sources in the progression, uniformly for large $n$.
Lemma 2 costs $O(nH^{0.995})$ sources. The exclusion $x<2^A6^d$ for
slopes above one is still impossible when $d<L$. For the remaining
words of length below $L$, terminal congruences on the free parameter
are single residue classes modulo powers of three. They are nested
or disjoint. Keep only maximal distinct classes. Their total measure
is bounded by (4) summed as above, and rounding costs at most $2^L$.
This gives an error $O(nH^{-0.002})$ in the fraction. $\square$

## Interpretation

Even allowing arbitrarily many inversions and a different choice on
each input, most of the actual starts in these progressions **must
wait beyond the prescribed exit** for any smaller-$S$ meeting. This is
a statement about the limits of a proof mechanism. No exceptional
fraction is interpreted as evidence of divergence. A later meeting
can be common, as the [post-exit calculation](README.md) demonstrates.
