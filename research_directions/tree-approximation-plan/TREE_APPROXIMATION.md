# Least compatible inverse-tree indices and rational approximants

## Status and dependencies

This note organizes elementary consequences of the report's established
parity conjugacy, rational generator, and affine prefix identities. It makes
no claim of a new coverage theorem, a classical continued-fraction
best-approximation property, or a proof of Collatz. In particular, a bounded
index profile below is a reformulation of membership in the terminating
basin, rather than an independently established bound.

The dependencies are the report sections
`background_dyadic.tex`, `rational_coverage.tex`,
`chronological_approximants.tex`, and `trajectory_bridges.tex`, together with
`collatz_ordinal/rational_bridge/conjugacy/NOTE.md`. The underlying
conjugacy and denominator-three formulation are classical and attributed
there to Bernstein and Lagarias, *The 3x+1 Conjugacy Map* (1996).

We use the shortcut map

\[
 T(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd}.
 \end{cases}
\]

For rationals with odd reduced denominator, parity means the numerator's
parity. The unrestricted positive orbit continues around the cycle
\(1,2\) after its first visit to one. Its first hitting time is denoted
\(\tau_T\), with value infinity when no hit occurs.

## 1. Source reconstruction and address reconstruction are different

Let an infinite parity word have source \(\xi\in\mathbb Z_2\), and let
\(r_k\) be its source residue modulo \(2^k\). The minimum rational height
in that source cylinder is

\[
 H_k^{\rm src}=\min\{\max(|p|,q):\gcd(p,q)=1,\ q>0\text{ odd},\
                         p\equiv r_kq\pmod{2^k}\}.
\]

The minimum exists, is nondecreasing, and is bounded precisely when the
source \(\xi\) is an ordinary rational with odd denominator. To prove
the nontrivial direction, a bounded height ball is a finite set of reduced
rationals; its intersections with the nested nonempty cylinders have a
common member. If \(\xi\) has reduced height \(H\), then
\(2^k>2H^2\) makes it the unique cylinder representative of height at
most \(H\): the nonzero cross determinant of two such representatives
would have absolute value at most \(2H^2\) but be divisible by \(2^k\).

Thus, for a known positive integer source \(N\), this profile eventually
equals \(N\), independently of whether its Collatz orbit terminates.
It is a rational-reconstruction profile, not a termination criterion.
An implementation using the lattice \(p-r_kq\in2^k\mathbb Z\) must
retain the primitive-pair and odd-denominator conditions: cancelling an
even common factor can lose congruence precision.

The profile below instead reconstructs the **address** \(Q(N)\), where

\[
 Q(x)=\sum_{j\ge0}(T^j(x)\bmod2)2^j.
\]

The report proves that \(Q\) is an isometry of \(\mathbb Z_2\), with
inverse \(\Phi\), and that

\[
 G(b)=\Phi(-b/3),\qquad
 \mathcal B=\{b\in\mathbb Z_{>0}:3\nmid b\}.
\]

Every \(G(b)\) has a certified finite rational trajectory to one.
For positive integer \(N\), the existence of \(b\in\mathcal B\)
with \(G(b)=N\) is exactly termination of \(N\).

## 2. The least compatible index

Fix a positive integer source \(N\). For each \(k\ge0\), write

\[
 x_k=T^k(N),\qquad \epsilon_k=x_k\bmod2,\qquad
 P_k=\sum_{j<k}\epsilon_j2^j,\qquad m_k=2^k.
\]

Define

\[
 \boxed{b_k=\min\{b\in\mathcal B:b\equiv-3P_k\pmod{m_k}\},
 \qquad g_k=G(b_k).}
\]

These are finite computations from the known prefix. To find \(b_k\),
take the least positive representative \(c\in\{1,\ldots,m_k\}\)
of \(-3P_k\) modulo \(m_k\). If \(3\nmid c\), use \(c\);
otherwise use \(c+m_k\). The second candidate is not divisible by
three because \(3\nmid m_k\). In particular,

\[
 0<b_k<2m_k.
\]

### Proposition 1: compatibility and stabilization

The sequence \(b_k\) is nondecreasing, and

\[
 Q(g_k)\equiv Q(N)\pmod{2^k},\qquad
 g_k\equiv N\pmod{2^k}.
\]

For a positive integer \(N\), the following are equivalent:

\[
 (b_k)\text{ is bounded};\qquad
 (b_k)\text{ eventually stabilizes};\qquad
 N\text{ reaches }1.
\]

When they hold, its eventual value is the unique generator index
\(b=-3Q(N)\), and \(g_k=N\) eventually.

**Proof.** The congruence classes defining the feasible indices are
nested, proving monotonicity. The identity \(Q(G(b))=-b/3\) proves
address compatibility, and the isometry proves source compatibility.
A bounded nondecreasing integer sequence is eventually constant, say
at \(b\); compatibility at every precision gives \(Q(N)=-b/3\)
and hence \(N=G(b)\). Conversely, a terminating source has such a
fixed admissible index, which is feasible at every precision and bounds
all the minima. Uniqueness follows from injectivity of \(Q\).

This proposition gives no independent upper bound for \(b_k\) as a
function of \(N\). Proving such boundedness for every positive source
would prove the original coverage statement.

## 3. Only three terminal anchors occur

For the actual chronological prefix of length \(k\), let \(s_k\)
be its number of ones and let \(\beta_k\) be its affine offset:

\[
 T^k(N)=\frac{3^{s_k}N+\beta_k}{2^k},\qquad
 \beta_0=0,
\]

with updates

\[
 \beta_{k+1}=\begin{cases}\beta_k,&\epsilon_k=0,\\
                       3\beta_k+2^k,&\epsilon_k=1.
                 \end{cases}
\]

### Proposition 2: the three-anchor formula

Put

\[
 t_k=\frac{b_k+3P_k}{2^k}.
\]

Then \(t_k\in\{1,2,4\}\). More precisely, it is the least positive
integer not divisible by three that is strictly greater than
\(3P_k/2^k\). Consequently

\[
 \boxed{
 T^k(g_k)=t_k,\qquad
 g_k=\frac{2^k t_k-\beta_k}{3^{s_k}}.
 }
\]

**Proof.** Any candidate index is \(b=t2^k-3P_k\). Positivity requires
\(t>3P_k/2^k\), and \(3\nmid b\) is equivalent to \(3\nmid t\).
Since \(0\le3P_k/2^k<3\), the least allowed \(t\) is one of
\(1,2,4\). Furthermore,

\[
 S^k(Q(g_k))=\frac{-b_k/3-P_k}{2^k}=-t_k/3.
\]

Conjugacy gives \(T^k(g_k)=G(t_k)=t_k\), since
\(G(1)=1,G(2)=2,G(4)=4\). Finite affine inversion proves the formula.

Thus the least-index construction selects among completions at three
fixed small anchors. It is not an unrestricted optimization over
rational heights or periodic tails.

### Exact update table

Let \(m=2^k\), \(t=t_k\), \(s=s_k\), and
\(A=2^k t_k-\beta_k\), so that \(g_k=A/3^s\) before reduction.
The next parity bit determines all the following updates:

| \(t\) | \(\epsilon_k\) | \(t_{k+1}\) | \((b_{k+1}-b_k)/m\) | \(A_{k+1}\) | \(g_{k+1}-g_k\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 1 | \(A+m\) | \(m/3^s\) |
| 1 | 1 | 2 | 0 | \(3A\) | \(0\) |
| 2 | 0 | 1 | 0 | \(A\) | \(0\) |
| 2 | 1 | 4 | 3 | \(3A+m\) | \(m/3^{s+1}\) |
| 4 | 0 | 2 | 0 | \(A\) | \(0\) |
| 4 | 1 | 4 | 1 | \(3A-5m\) | \(-5m/3^{s+1}\) |

In every row \(s_{k+1}=s+\epsilon_k\). To verify the table, use
\(P_{k+1}=P_k+\epsilon_km\), the three intervals for
\(3P_k/m\), and

\[
 b_{k+1}-b_k=(2t_{k+1}-t_k-3\epsilon_k)m.
\]

The index can jump by \(3\cdot2^k\), not merely by \(2^k\).
It stays unchanged exactly when the next actual parity agrees with the
parity of the current anchor. Then the rational approximant also stays
unchanged. At an index change, \(N\) and \(g_k\) have equal first
\(k\) parities and different next parities, so

\[
 v_2(N-g_k)=k.
\]

Repeated agreement positions for a fixed \(g_k\) must not be counted
as distinct improving approximants.

## 4. Reduced denominator, height, and error

Set

\[
 A_k=2^k t_k-\beta_k,\qquad
 \nu_k=\min(s_k,v_3(A_k)),\qquad
 D_k=3^{s_k-\nu_k}.
\]

The numerator \(A_k\) is nonzero: \(g_k=0\) is impossible because
zero never reaches one. The reduced representation and height are

\[
 g_k=\frac{A_k/3^{\nu_k}}{D_k},\qquad
 \boxed{H(g_k)=\frac{\max(|A_k|,3^{s_k})}{3^{\nu_k}}.}
\]

The actual source identity gives the exact error and cancellation laws

\[
 \boxed{N-g_k=\frac{2^k}{3^{s_k}}(x_k-t_k),}
\]

\[
 v_2(N-g_k)=k+v_2(x_k-t_k),\qquad
 \nu_k=\min(s_k,v_3(x_k-t_k)).
\]

Both valuation formulas allow infinity when \(x_k=t_k\), in which
case \(g_k=N\). The equality alternative must not be discarded.

There is a simple exact description of the cancellation updates:

- On a plateau with \(\epsilon_k=0\), \(\nu_{k+1}=\nu_k\).
- On a plateau with \(\epsilon_k=1\), \(\nu_{k+1}=\nu_k+1\);
  the reduced denominator is unchanged because \(s_k\) also increases.
- Each jump into anchor \(4\) has \(\nu_{k+1}=0\), since its new
  numerator is \(3A+m\) or \(3A-5m\), a unit modulo three.
- At the remaining jump, \((t,\epsilon)=(1,0)\), the new cancellation
  is \(\min(s,v_3(A+m))\). If \(\nu_k>0\), this is zero; if
  \(\nu_k=0\), the incoming cancellation alone does not bound it.

For a distinct approximant, denominator clearing also gives

\[
 2^{v_2(N-g_k)}\le (N+1)H(g_k).
\]

This is a height-versus-precision consistency condition. Applied to
literal actual prefixes, it is already implied by the exact arithmetic;
an exclusion requires an additional, independently justified height bound.

## 5. Integer cancellation after the source-size threshold is an orbit hit

### Proposition 3: integer approximants have shallow depth

If \(g_k\) is an integer, then

\[
 1\le g_k\le2^k,\qquad \tau_T(g_k)\le k.
\]

**Proof.** Every generated integer is positive: zero and negative integers
cannot reach one under \(T\). If \(t_k=4\), the last prefix bit must
be one. Writing \(m=2^k\),

\[
 A_k=4m-(3\beta_{k-1}+m/2)=7m/2-3\beta_{k-1}
\]

is not divisible by three, and \(s_k\ge1\). Thus \(t_k=4\) never
gives an integer; its denominator is exactly \(3^{s_k}\).

If \(t_k=1\), the approximant is already at one at time \(k\).
If \(t_k=2\), the update table says either it came from anchor four
without changing the approximant, which is nonintegral, or it came
from anchor one without changing the approximant. In the integral case
it therefore reached one by time \(k-1\). The case \(k=0\) is
\(g_0=1\). Finally every positive shortcut step satisfies
\(T(u)\ge u/2\), so an integer reaching one in at most \(k\) steps
is at most \(2^k\).

### Corollary: conditional equivalence at a fixed finite precision

For every positive integer source \(N\),

\[
 g_k=N\quad\Longleftrightarrow\quad\tau_T(N)\le k.
\]

If additionally \(2^k\ge N\), then

\[
 \boxed{D_k=1\quad\Longleftrightarrow\quad
 g_k=N\quad\Longleftrightarrow\quad\tau_T(N)\le k.}
\]

**Proof.** If \(g_k=N\), Proposition 3 applies. Conversely, the
canonical generator index of an integer with first-hit time \(h\)
is at most \(2^h\), by the report's exact depth theorem. For
\(h\le k\), that index is the least positive member of its residue
class modulo \(2^k\), so equals \(b_k\). For the added equivalence,
an integral \(g_k\) and \(N\) both lie in \([1,2^k]\) and are
congruent modulo \(2^k\); they must be equal.

Before the source-size threshold, an integral approximant can be a
different smaller integer. For example, the all-even prefix of a source
divisible by \(2^k\) has \(g_k=2^k\). Such an approximant follows
the same finite word to one while the requested source generally ends
at a different state. It is not automatically a merger certificate.

Therefore, after \(2^k\ge N\), a proposed theorem forcing complete
denominator cancellation for all sources is already a theorem forcing
actual termination by that precision. Cancellation language alone does
not weaken the coverage obligation.

### A terminal-reset control

There is no source-independent bound on cancellation gained at the
\((t,\epsilon)=(1,0)\) resets, even when the incoming cancellation is
zero. If a terminating source has \(s\ge1\) odd steps before its first
hit at time \(h\), then \(g_h=N\) but \(g_{h-1}\ne N\). The final
parity bit is zero, so the update table forces a \((1,0)\) reset.
The outgoing cancellation is \(s\), and the incoming cancellation
must be zero: otherwise adding the unit \(2^{h-1}\) would leave a
unit modulo three and could not produce the outgoing cancellation.

Terminating sources with arbitrarily large \(s\) can be constructed
without assuming Collatz. Start at the odd unit \(y=1\), and repeatedly
choose \(a\in\{3,4,5,6,7,8\}\) with
\(2^ay\equiv4\) or \(7\pmod9\), then set
\(y'=(2^ay-1)/3\). Such a choice exists because these six powers of
two run through all units modulo nine. The new value is an odd positive
integer, is not divisible by three, and is strictly larger than \(y\).
Its next accelerated odd step returns to \(y\) with exact valuation
\(a\). Repeating this construction \(s\) times gives a first-hit path
with exactly \(s\) odd steps. These terminal controls do not satisfy
an indefinitely retained original-target condition; that condition is
additional data for any prospective estimate on surviving prefixes.

## 6. Odd checkpoints and the terminal oddness bit

Suppose the source is an odd integer \(z\), with actual odd valuations
\(a_1,\ldots,a_n\), cumulative total \(S_n\), and odd affine numerator
\(B_n\):

\[
 y_n=\frac{3^nz+B_n}{2^{S_n}},\qquad y_n\text{ odd}.
\]

To preserve the complete odd-source cylinder, evaluate the index profile
at **\(k=S_n+1\)**, including the parity bit of \(y_n\). The final
bit is one, so the update table gives \(t_k\in\{2,4\}\). At the
odd checkpoint, the corresponding anchor is

\[
 \xi_n=\frac{2t_k-1}{3}\in\{1,7/3\}.
\]

Consequently

\[
 \boxed{g_{S_n+1}=\frac{2^{S_n}\xi_n-B_n}{3^n}.}
\]

For \(\xi_n=1\), the reduced denominator is

\[
 3^{n-\min(n,v_3(y_n-1))}.
\]

For \(\xi_n=7/3\), the expression is

\[
 \frac{7\cdot2^{S_n}-3B_n}{3^{n+1}},
\]

already reduced at three, so its denominator is exactly \(3^{n+1}\).
The corresponding errors are

\[
 v_2(z-g_{S_n+1})=
 \begin{cases}
 S_n+v_2(y_n-1),&\xi_n=1,\\
 S_n+v_2(3y_n-7),&\xi_n=7/3.
 \end{cases}
\]

Both are at least \(S_n+1\), with equality cases and infinity handled
as above. Using only \(S_n\) source bits would omit the terminal
oddness requirement and allow an even endpoint for the purported odd word.

These anchors are fixed, but they are **positive terminal anchors**.
In the chronological completion notation they correspond to centers
\(-1\) and \(-7/3\). The finite phase-unit theorem assumes positive
centers at least one and cannot be applied to these signs and denominator
classes without a separate degeneracy analysis.

Under the report's established hypotheses of a nonrepeating positive odd
orbit, \(B_n/3^n\to\alpha>0\) in the reals and
\(2^{S_n}/3^n\to0\). Since the two terminal anchors are bounded,

\[
 g_{S_n+1}\longrightarrow-\alpha<0\quad\text{in }\mathbb R,
 \qquad
 g_{S_n+1}\longrightarrow z\quad\text{in }\mathbb Q_2.
\]

This is an application of the report's existing fixed-anchor observation.
It is compatible with a hypothetical nonrepeating positive orbit and gives
no contradiction between two different completions.

## 7. Exact example: source three

The shortcut orbit starts \(3,5,8,4,2,1,2,\ldots\). Its least indices
and rational approximants are:

| \(k\) | \(P_k\) | \(b_k\) | \(t_k\) | \(s_k\) | \(\beta_k\) | \(g_k\) | \(D_k\) | \(H(g_k)\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 1 | 0 | 0 | 1 | 1 | 1 |
| 1 | 1 | 1 | 2 | 1 | 1 | 1 | 1 | 1 |
| 2 | 3 | 7 | 4 | 2 | 5 | \(11/9\) | 9 | 11 |
| 3 | 3 | 7 | 2 | 2 | 5 | \(11/9\) | 9 | 11 |
| 4 | 3 | 7 | 1 | 2 | 5 | \(11/9\) | 9 | 11 |
| 5 | 3 | 23 | 1 | 2 | 5 | 3 | 1 | 3 |
| 6 | 35 | 23 | 2 | 3 | 47 | 3 | 1 | 3 |

The first approximant has error \(3-1=2\), of valuation one; the next
distinct approximant has error \(3-11/9=16/9\), of valuation four.
The jumps occur after precisely those disagreement positions. At
precision five the approximant is the source itself and its index
stabilizes at \(23\).

## 8. What this framework can legitimately add to a subsequent plan

The profile supplies exact, inexpensive coordinates for a finite actual
prefix: an address lower bound, a three-state terminal anchor, a reduced
rational height, and both local error valuations. These coordinates are
not independent restrictions on that prefix. In particular, selecting
\(g_k\) is only selecting one of the three displayed anchor completions.

A finite investigation can test whether the **cross-level cancellation
law at the \((t,\epsilon)=(1,0)\) resets**, together with the exact
source arithmetic and the prescribed endpoint position, gives a useful
bound on partial cancellation or remaining endpoint loss. The exact
uncancelled jumps into anchor four and the fixed-approximant plateaus
provide controls. Full cancellation after the source-size threshold must
be labeled as an orbit hit, not counted as an independent criterion.

For the residual family, the original descent target must remain distinct
from the normalized source \(z\). The profile does not replace the
original-target guards, the full source congruence, the fixed horizon and
valuation total, or the requirement to locate the candidate in its
prescribed real carry cell. An empirically helpful profile must be checked
against those same retained classes, including the interior bulk and the
long periodic-shadow/reset controls.

No uniform source-height bound, fixed prime-support hypothesis, or
best-height property is inferred here. A dictionary or prime set allowed
to grow with the prefix remains outside the fixed-dictionary unit theorem.
