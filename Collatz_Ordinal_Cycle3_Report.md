# Collatz from the viewpoint of ordinals: executed research results

Research cycle 3 · 6 December 2026 · Updated report and revised plan

## Outcome

This cycle completed the first uniform guarded-transfer milestone and made
the remaining switching problem more precise. Two new infinite families
follow an input's actual maximal odd and even runs into a previously proved
descent class, with the endpoint still compared against the original start.
A generic suffix-transfer theorem reuses existing class proofs. Together
they resolve all eight structural gaps highlighted in the previous report.

The ordinal analysis also advanced. Arbitrary switching among expanding
blocks sharing a rational fixed point has a single natural-number rank.
For distinct blocks in a prefix-free maximal-phase dictionary, every switch
is resonant and can reset a local valuation budget without a uniform bound.
A constructive theorem now excludes every strict one-step rank that uses
only a fixed finite list of polynomial 2-adic valuations, bit length, and fixed
low-bit residue information, regardless of its ordinal range.

The internal Lean development now proves the affine endpoint and
original-target composition lemmas. The parity-word/residue bridge and
universal certificate coverage remain open.

These results extend this research program; no publication-priority claim,
proof of universal Collatz termination, or proof-theoretic ordinal is claimed.
The source bundle preserves the first and second reports and all earlier
research modules. **Collatz_Ordinal_Revised_Plan.md** is now version 3.

## 1. Conventions and status of the results

The shortcut map is

$$
C(n)=
\begin{cases}
n/2,&n\text{ even},\\
(3n+1)/2,&n\text{ odd}.
\end{cases}
$$

Executions use positive integers and stop at 1. Unrestricted affine
identities are used only with the understanding that an earlier visit to 1
already establishes termination.

| Result | Status |
|---|---|
| Two uniform fixed-tail pullback families | General mathematical proofs and exact executable checks |
| Generic expanding-prefix suffix transfer | General mathematical proof and exact certificate checker |
| Common-centre switching bound | General mathematical proof and exact replays |
| Resonance and finite-dictionary barriers | General mathematical proofs and constructive witnesses |
| Finite-polynomial-valuation barrier | General constructive proof and an independently checked witness generator |
| Internal affine endpoint and composition soundness | Kernel checked in the Jech/ConLeche set universe |
| Full internal correctness of the Python certificate checker | Incomplete: parity syntax, residue correspondence, least representatives, and encoding remain |
| Universal coverage or a global switching rank | Open |

The baseline remains the second cycle's exact work potential and natural
flattening for a fixed independently total valid selector. Extending the
selector does not require increasing that ranking's ordinal range.

## 2. Positive progress: actual phases can transfer into known classes

### 2.1 Compute the actual phase without searching for descent

For an odd input $n>1$, write

$$
h=v_2(n+1),\qquad a=(n+1)/2^h,
$$

so $a$ is positive odd. The exact odd-run identity is

$$
C^j(n)=3^j2^{h-j}a-1\qquad(0\le j\le h).
$$

The initial maximal odd run therefore has length $h$ and ends at
$x=3^h a-1$. Put

$$
e=v_2(x),\qquad y=x/2^e.
$$

The following maximal even run has exactly $e$ steps and ends at the odd
integer $y$. Thus the actual phase is $1^h0^e$. Its computation uses closed
arithmetic and valuations, not a search for eventual descent. The endpoint
$y$ can be greater than the original $n$.

Two previously established tails are available:

| Tail class | Tail word | Affine endpoint |
|---|---|---|
| $1\bmod4$, above 1 | $10$ | $(3y+1)/4$ |
| $3\bmod16$ | $1100$ | $(9y+5)/16$ |

If a tail has length $k$, odd residue $R\bmod2^k$, and affine map
$H(y)=(My+b)/2^k$, the guard

$$
3^h a\equiv R2^e+1\pmod{2^{e+k}}
$$

forces the landing residue and makes $e$ the actual maximal even-run length.
Any additional lower-bound condition of the tail certificate must also be
checked; residue compatibility alone does not establish it. Its full endpoint is

$$
H(y)=\frac{M3^h a+b2^e-M}{2^{e+k}}.
$$

With $\Delta=2^{h+e+k}-M3^h$, the original-target test is exactly

$$
\boxed{H(y)<2^h a-1
\quad\Longleftrightarrow\quad
\Delta a>(2^k+b)2^e-M.}
$$

When the phase increases the integer, the tail's inequality $H(y)<y$ alone
does not establish the required original-target inequality.

### 2.2 Uniform transfer to 1 modulo 4

For every $h\ge2$, try $1\le e\le h$ and set

$$
r=(2^e+1)3^{-h}\pmod{2^{e+2}},
\qquad
\Delta=2^{h+e+2}-3^{h+1},
$$

with $r$ the positive normalized residue. Choose the first trial satisfying

$$
\Delta>0,\qquad \Delta r>5\cdot2^e-3.
$$

Every positive integer in

$$
n\equiv2^h r-1\pmod{2^{h+e+2}}
$$

has actual maximal phase $1^h0^e$, lands in $1\bmod4$ above 1, and then
follows the fixed tail $10$ to an endpoint below its original start.

The constructor is independently total. At $e=h$,

$$
\Delta=4^{h+1}-3^{h+1}
\ge7\cdot4^{h-1}
\ge7\cdot2^h>5\cdot2^h-3.
$$

Since $r\ge1$, this trial succeeds. The landing point is above 1 because
$(3^h-1)/2^h>1$ for $h\ge2$, so the tail's lower-bound guard is respected.

A useful example is the entire family

$$
\boxed{
256t+79\xrightarrow{111100}324t+101
\xrightarrow{10}243t+76<256t+79
}\qquad(t\ge0).
$$

The first phase increases the integer. The composite comparison is what
establishes descent.

### 2.3 Uniform transfer to 3 modulo 16

For every $h\ge2$, try $1\le e\le h$ and put

$$
r=(3\cdot2^e+1)3^{-h}\pmod{2^{e+4}},
\qquad
\Delta=2^{h+e+4}-3^{h+2}.
$$

Choose the first trial with

$$
\Delta>0,\qquad \Delta r>21\cdot2^e-9.
$$

Every positive integer in

$$
n\equiv2^h r-1\pmod{2^{h+e+4}}
$$

has the actual phase $1^h0^e$, lands in $3\bmod16$, and follows $1100$ to a
value below its original start.

Again $e=h$ always succeeds:

$$
\Delta=4^{h+2}-3^{h+2}
\ge7\cdot4^h
\ge28\cdot2^h>21\cdot2^h-9.
$$

This yields, for all $t\ge0$,

$$
\boxed{
256t+39\xrightarrow{1110}432t+67
\xrightarrow{1100}243t+38<256t+39,
}
$$

and

$$
\boxed{
128t+59\xrightarrow{110}144t+67
\xrightarrow{1100}81t+38<128t+59.
}
$$

These are parameter-uniform switches into fixed known classes. The
variable even run occurs before the fixed tail and is certified to be
the input's actual run.

### 2.4 A generic suffix-transfer theorem

Let an accepted source certificate have word $w=pv$, length $k$, cylinder
depth $\ell\ge k$, and least eligible input $m$. Suppose $p$ has length
$1\le j<k$ and strictly expanding affine slope. Let its image of $m$ be $u$
and let the full certified endpoint be $z$. Then

$$
z<m<u.
$$

The suffix $v$ is a valid descent certificate on

$$
y\equiv u\pmod{2^{\ell-j}},\qquad y\ge u.
$$

The lower bound $u$ is retained. The suffix slope is the full slope divided
by the expanding prefix slope, so it is below one. Its least eligible
representative is $u$, and its endpoint there is $z<u$. The affine
inequality consequently extends to the entire new guarded cylinder,
including members that are not exact prefix images of source members.

Applied to every expanding proper prefix of the existing 59-step
certificate for $27\bmod2^{59}$, this rule produces 58 checked class
certificates. Prefix cuts at 3, 4, 5, and 11 give least images 31, 47, 71,
and 91. Their certified suffix endpoints are all 23.

This is a general rule applied to an existing class proof. Its finite
instantiation does not establish global coverage, and dropping a suffix
certificate's lower bound would invalidate the argument.

### 2.5 One actual phase followed by a nonrecursive source lookup

The extended selector first checks the prior structural grammar, the two
new pullback families, and the finite suffix bank. If no direct certificate
applies, it computes one actual maximal odd/even phase and tests the same
source grammar at its endpoint.

Downstream lookup does not recursively apply the phase rule. At most one
prior-selector result, two pullbacks, and 58 suffix certificates are
considered. Each composite is checked against the original start. This
finite nonrecursive design proves selector totality independently of
Collatz, while permitting an explicit gap.

For example,

$$
63\xrightarrow{111111000}91\longrightarrow23<63
$$

is accepted. In contrast, the phase $31\to121$ followed by the known tail
$121\to91$ is rejected: $91<121$ does not imply $91<31$. The separate
suffix-transfer certificate is what handles 31.

## 3. A positive switching theorem and the exact location of resets

### 3.1 Defects and common fixed points

For an expanding parity block $P$ write

$$
F_P(n)=\frac{A_Pn+b_P}{d_P},\quad d_P=2^{k_P},\quad A_P>d_P,
$$

and define

$$
\delta_P=A_P-d_P,\qquad E_P(n)=\delta_Pn+b_P.
$$

The coefficient $\delta_P$ is positive odd. The previous cycle proved

$$
v_2(E_P(F_P(n)))=v_2(E_P(n))-k_P.
$$

For two blocks set

$$
K_{PQ}=\delta_Pb_Q-\delta_Qb_P.
$$

Then

$$
\boxed{\delta_PE_Q(n)=\delta_QE_P(n)+K_{PQ}.}
$$

Their rational fixed points $-b_P/\delta_P$ and $-b_Q/\delta_Q$ agree
exactly when $K_{PQ}=0$.

**Common-centre theorem.** If all blocks in a dictionary share that fixed
point, choose a reference block $R$. Then

$$
V(n)=v_2(E_R(n))
$$

decreases by exactly $k_P$ whenever any compatible block $P$ is chosen.
Thus arbitrary switching performs at most $V(n_0)$ shortcut steps.

The proof is immediate from the boxed identity: all deltas are odd, so all
defect valuations agree before and after each step. No scheduling or orbit
search hypothesis is needed.

This is termination of the restricted dictionary execution. It may stop
because no permitted block applies, at an integer above 1. Exact-bound
examples use the words $1,11,111$ at centre $-1$ for 30 shortcut steps and
$110,(110)^2,(110)^3$ at centre $-5$ for 36 steps.

### 3.2 Distinct centres and resonance

For $K_{PQ}\ne0$, put $c=v_2(K_{PQ})$, using the absolute value for a signed
nonzero integer. If $u=v_2(E_P(n))\ne c$, the two terms on the right have
unequal valuations, giving

$$
v_2(E_Q(n))=\min(u,c).
$$

When $u=c$, cancellation can produce a larger target valuation. Writing
$E_P(n)=2^c a$ with odd $a$ gives the exact formula

$$
v_2(E_Q(n))
=c+v_2\!\left(\delta_Qa+K_{PQ}/2^c\right).
$$

The target block's applicability becomes an explicit congruence on $a$.

The same calculation handles a finite actual bridge
$G(n)=(Mn+b)/2^j$. Define

$$
J=\delta_P(\delta_Qb+2^j b_Q)-\delta_QMb_P.
$$

Then

$$
\delta_P2^jE_Q(G(n))=\delta_QM E_P(n)+J.
$$

If $J\ne0$ and $v_2(E_P(n))\ne v_2(J)$, the new valuation is exactly
$\min(v_2(E_P(n)),v_2(J))-j$. If $J=0$, it is $v_2(E_P(n))-j$.
These are guarded arithmetic facts, not an automatically decreasing
global measure.

### 3.3 Prefix-free switching necessarily uses resonance

A dictionary is prefix-free if no distinct word is a prefix of another.
For distinct words $P,Q$ in such a dictionary,

$$
v_2(K_{PQ})
=\text{length of their common initial parity prefix}
<\min(k_P,k_Q).
$$

This follows from the parity/residue bijection and the odd deltas in the
fixed-point residues.

Suppose maximal consecutive repetition of $P$ has ended at $x$ and $Q$
is now compatible. The residual valuation of $E_P(x)$ is below $k_P$,
whereas $v_2(E_Q(x))\ge k_Q$. The nonresonant formula would make the latter
at most $v_2(K_{PQ})<k_Q$. Hence

$$
\boxed{v_2(E_P(x))=v_2(K_{PQ}).}
$$

Every such cross-block switch is resonant. A policy that simply excludes
resonance would prohibit all switches between distinct exhausted phases in
this calculus. The prefix-free hypothesis is essential to this statement.

## 4. Constructive obstructions to combining local countdowns

### 4.1 Arbitrarily large phase resets

For distinct prefix-free expanding blocks $P,Q$ and any $t\ge1$, take the
finite parity prefix $PQ^tP$. Its dyadic cylinder has positive lifts. One
such lift has exactly one maximal copy of $P$, followed by exactly $t$
maximal copies of $Q$.

Thus a local repeat-count vector can change from $(1,0)$ to $(0,t)$ across
one maximal phase. Its maximum, sum, or sorted multiset can increase without
bound. A higher priority could in principle handle this reset, but it must
be proved rather than inferred from the termination of each local phase.

A stronger feature collision occurs in the dictionary
$[110,101,011,111]$:

$$
4331\xrightarrow{110}4873\xrightarrow{101}5483.
$$

Both phases are maximal single copies, and the raw valuation vectors are

$$
(4,1,0,2)\ \longrightarrow\ (1,4,0,1)\
\longrightarrow\ (4,1,0,2).
$$

The endpoints also have bit length 13, residue 43 modulo 64, and the same
active block label. No ordinal function of those features can decrease on
every transition of this restricted maximal-phase calculus.

The general raw-vector collision uses the prefix $PQPQ$: both the initial
state and the state after $PQ$ begin with the same next two phases, which
fixes every component of a prefix-free dictionary's valuation vector.

Arbitrarily long finite alternating prefixes are not an infinite positive
orbit. A fixed periodic alternation is itself an expanding composite block,
whose defect valuation bounds repetition. An infinite execution of a
general finite expanding dictionary would give an exponentially growing
Collatz orbit; neither its existence nor its impossibility has been proved
here.

### 4.2 Unbounded resets while the original target is still unresolved

The earlier example at 27 belongs to the uniform family

$$
n_j=\frac{2^{6j+2}-13}{9},\qquad
C^3(n_j)=2^{6j-1}-1,\qquad j\ge1.
$$

The actual phase is always $110$: its initial odd-run budget is 2 and its
following even-run budget is 1. The next odd-run budget is $6j-1$.
Moreover,

$$
C^3(n_j)-n_j=\frac{2^{6j-1}+4}{9}>0.
$$

No descent below the original target has occurred. The reset is arbitrarily
large even under that restriction. The first input is 27; the second is
1819, which remains outside the current selector.

### 4.3 A general theorem for every finite polynomial valuation template

**Theorem.** Fix any finite list of nonzero integer polynomials
$f_1,\ldots,f_s$ and any fixed nonnegative integer $r$. There exist
$1<n<m=C^k(n)$, along a
nonterminal actual shortcut segment, such that

$$
\operatorname{bitlength}(n)=\operatorname{bitlength}(m),\qquad
n\equiv m\pmod{2^r},
$$

$$
v_2(f_i(n))=v_2(f_i(m))\qquad\text{for every }i.
$$

All polynomial values at the endpoints are nonzero.

Therefore no function of this finite feature vector, into any strict
well-order, can be a strict rank on every shortcut step. The theorem covers
arbitrary nonlinear combinations and arbitrary ordinal codomains, not only
linear weights or a particular lexicographic order.

**Construction.** For $h\ge2$, take

$$
A=3^h,\quad k=\lfloor\log_2A\rfloor,\quad d=2^k,\quad
b=3^h-2^h,\quad\delta=A-d.
$$

The word $P_h=1^h0^{k-h}$ has expansion factor between 1 and 2 and fixed
point $\eta_h=-b/\delta$. These fixed points are distinct because

$$
v_2(\eta_h+1)=h.
$$

If $D=\sum_i\deg(f_i)$, one of $h=2,\ldots,D+2$ avoids every polynomial root.
For a polynomial of degree $e_i$, compute

$$
J_i=\delta^{e_i}f_i(-b/\delta)\ne0.
$$

Choose

$$
M=k+\max(r,1,1+\max_i v_2(J_i)).
$$

The empty-list maximum is defined as $-1$. Pick a positive
$n\equiv-b\delta^{-1}\pmod{2^M}$. Its defect is divisible by $2^M$, and
the endpoint defect is divisible by $2^{M-k}$. The identity

$$
\delta^{e_i}f_i(x)\equiv J_i\pmod{\delta x+b}
$$

at the positive endpoints therefore makes both polynomial valuations equal
to $v_2(J_i)$.

To force equal bit length, set

$$
L=\operatorname{bitlength}(A2^M+b)+1,\qquad X=2^{L-1},
$$

and choose the least $n\ge X$ in the specified residue. Then
$X\le n<X+2^M$, while $X>A2^M+b$ and $2d-A\ge1$ imply
$n<m<2X$. The low-bit residues also match. All searches are explicitly
bounded by the finite polynomial data.

For $f_1(n)=n+1$, $f_2(n)=n+5$, and $r=4$, the implementation produces

$$
\boxed{8423\to12635\to18953\to28430\to14215.}
$$

Both endpoints have bit length 14, residue 7 modulo 16, and valuations
$(3,2)$.

This theorem excludes a specified stepwise template. It does not exclude
checkpoint measures that increase inside a block, a history-dependent
construction, unbounded input-dependent counter families, or other
information about the integer. It does not force a transfinite
proof-theoretic strength.

## 5. Internal affine soundness is now kernel checked

Three new Lean modules establish the arithmetic core of certificate
soundness inside the same internal set universe as the earlier dynamics.
All parameters below are internal finite ordinals.

The principal theorem **affine_descent_sound** proves

$$
\boxed{
m\le n,\qquad Am+b<dm,\qquad dx=An+b
\quad\Longrightarrow\quad x<n.
}
$$

The subtraction-free strict threshold itself implies $A<d$. The proof
writes $n=m+t$ with an internal finite remainder and propagates the base
inequality:

$$
An+b=(Am+b)+At<dm+At\le dm+dt=dn.
$$

Finite multiplication monotonicity then yields $x<n$.

Further theorems give class-wide soundness for an arbitrary eligibility
predicate with a proved lower bound, and specialize the output to the
actual internal shortcut iterate. The exact affine iterate identity is an
explicit premise; it is not silently derived from an unfinished parity
checker.

Composition is also checked:

$$
dx=An+b,\qquad ey=Ux+c
\quad\Longrightarrow\quad
(de)y=(UA)n+(Ub+dc).
$$

The composed endpoint criterion retains the original start $n$. Iteration
wrappers connect it to the actual internal iterate at $k+j$.

As a nonvacuous instantiation, the new development derives the even-input
case from the actual shortcut definition with $A=1,b=0,d=2,m=2$. It proves
the required premises, including $2C(n)=n$, and applies the new general
criterion to every internal positive even input.

### Exact formalization boundary

This is complete internal formalization of the endpoint and transport
lemmas, plus the even-family application. It is not yet a correctness
theorem for the entire Python checker. Remaining parts are internal
parity-word syntax/evaluation, general residue correspondence, least
eligible representatives, certificate encoding, and their connection to
the explicit affine identities.

The new record contains 19 theorems and 2 definitions: 21 audited public
declarations. There are now 155 across the three cycles, comprising
127 theorems and 28 definitions.

Lean 4.36.0 was used with Jech companion revision

    d1e620e5f5ba43c73579f1689542a2fde6886944

The normal upstream build and replay completed successfully. Eleven
principal representation roots passed the internal-use audit; no host
natural-number substitution was used for the mathematical objects. The
only recorded kernel axioms are **propext**, **Classical.choice**, and
**Quot.sound**. The explicit **[ConLeche.SetTheory V]** hypothesis and
upstream bootstrap assumptions remain in force. No new Collatz premise
or unfinished proof was introduced.

## 6. Exact evidence, coverage limits, and integration

### 6.1 All previously highlighted gaps now have certificates

| Start | New mechanism | Certified endpoint below the start |
|---:|---|---:|
| 31 | Suffix transfer | 23 |
| 39 | Pullback to $3\bmod16$ | 38 |
| 47 | Suffix transfer | 23 |
| 59 | Pullback to $3\bmod16$ | 38 |
| 63 | Actual phase to 91, then suffix transfer | 23 |
| 71 | Suffix transfer | 23 |
| 79 | Pullback to $1\bmod4$ | 76 |
| 91 | Suffix transfer | 23 |

These endpoints need not be the earliest descent. Integrated runs with
fallback disabled reach 1 from all eight starts under both leftmost and
rightmost rewrite schedules. The previous run 95→91 now continues to 1 too.

The replay retains 7 and 27 and exposes gaps at 159 and 1819. Across 26 selected
runs, 5,510 ranked events were checked: 5,374 rewrites and 136 renewals.
Twenty-two runs reached 1, four reported the intended gaps, and none hit the
event limit. The unchanged cycle-2 exact-work, ordinal, and natural ranks
were used throughout.

### 6.2 Full-selector audit and direct-grammar density

On all 99,999 starts from 2 through 100,000, with fallback disabled:

| Selected source | Count |
|---|---:|
| Previous selector | 90,127 |
| Pullback to $3\bmod16$ | 1,285 |
| Pullback to $1\bmod4$ | 405 |
| Suffix transfer | 12 |
| Actual-phase transfer | 1,407 |
| Explicit gap | 6,763 |

Thus 93,236 tested inputs receive structural certificates. The first gaps
are 159, 199, 231, 239, 303, 327, 359, 367, 411, 415, 423, and 447. No divergence is asserted
for any gap.

The new families overlap old ones, so their densities were not added.
An exact residue trie computes the union of 376 stored cylinders for the
**direct source grammar**, excluding the extra actual-phase rule. Its
natural density is approximately

$$
\boxed{0.91813738152406614.}
$$

The corresponding previous direct density was approximately
$0.90122549767589126$. The exact rational partial union through $h,t\le64$
has remaining tail at most

$$
2^{-65}+\frac1{7\cdot2^{248}}.
$$

This bounds the exact partial union, not rounding error in the displayed
decimal. The finitely many lower bounds on suffix classes affect only
finitely many integers, so they do not alter direct-grammar density.

For the **full selector including actual-phase transfers**, only the finite
audit above is claimed. No exact density or existence-of-density conclusion
is drawn from it. The original depth-20 sieve already covered
$15957/16384\approx0.97394$; these figures describe the expanded compact
grammar, not a new best finite-sieve density.

### 6.3 Reproducibility

All 22 added Python test groups and all four experiment replays passed.
The suites contain 7 switching-family tests, 7 geometry tests, 6 dictionary
tests, and 2 integration tests. They include negative original-target
controls, overlap-aware union checks, nonzero polynomial root avoidance,
80 deterministic nonlinear polynomial examples, 3,528 pairwise geometry
cases, high-precision residues, long finite resets, and full rank traces.

The earlier 44 groups and their receipts remain intact. All 79 earlier
research files present in the second-cycle archive were checked byte for
byte against that archive. Formal source/log hashes and prior dependency
hashes were checked across all three cycles.

From the extracted bundle root:

    python3 verify_research.py
    python3 verify_cycle2.py
    python3 verify_cycle3.py

Python 3.10 or newer and the standard library suffice. Lean has separate
pinned replay scripts in each formal directory. The bundle includes the
research modules and audit records; it does not duplicate the upstream
repository or toolchain.

## 7. What the revised plan now asks for

The first uniform guarded-transfer milestone is complete. The next positive
target is a rule for **controlled repeated transfers or recursive source
dependencies**, with an independent decrease proof. A nonrecursive lookup
is already total; making it recursively call itself would create a new
proof obligation.

The current results guide that construction:

- Common-centre block choices already have a finite bound.
- Distinct prefix-free phases require resonant transitions.
- Such transitions can reset local budgets arbitrarily while the original
  target remains unresolved.
- A fixed finite list of polynomial valuation counters cannot supply a
  strict arithmetic one-step rank even with bit length and fixed low bits.
- The ordinal size of an existing bounded certificate does not establish
  universal coverage.

An admissible next rule must preserve the original target, retain actual
phase and lower-bound guards, provide applicable successors for its claimed
domain, and prove that recursive dependencies are smaller without assuming
their termination. The complement must remain visible.

Larger ordinal expressions remain possible for a construction with genuine
nested dependencies or branching. No result here says that such an ordinal
is necessary, or that a simpler independently total measure is impossible.

## 8. Source map and related work

| Location | Cycle-3 contribution |
|---|---|
| collatz_ordinal/switching_families | Pullback and suffix-transfer proofs, selector, density union and finite audit |
| collatz_ordinal/switching_geometry | Polynomial-feature barrier, exact bridge identity, unbounded unresolved-target reset |
| collatz_ordinal/switching_barriers | Common-centre theorem, prefix-free resonance, dictionary counterexamples |
| collatz_ordinal/formal_cycle3 | Internal endpoint and composition soundness, even-family example, audits |
| collatz_ordinal/integration_cycle3 | Full traces under the unchanged compressed ranks |
| verification_cycle3 | Separate execution receipt, source/result hashes, baseline-preservation record |

The parity/2-adic viewpoint is established in Daniel J. Bernstein and
Jeffrey C. Lagarias, *The 3x+1 Conjugacy Map*, Canadian Journal of
Mathematics 48 (1996), 1154–1169,
[DOI 10.4153/CJM-1996-060-x](https://doi.org/10.4153/CJM-1996-060-x).
The constructive obstruction here is proved with finite integer
congruences; it does not take the conjugacy theorem as an unexamined premise.

Related work identified in the literature check includes Hiroyuki
Nashida's 2026 preprint, *Expanding cycles are not enough: a dichotomy for
termination certificates of generalized Collatz maps*.
Its [author repository](https://github.com/harappa/collatz-termination-certificate-dichotomy)
distinguishes the certificate soundness/results formalized there from
nonexistence results proved in the paper. This project does not rely on
those latter claims, and no claim of novelty relative to that literature
is made.

The mixed-base rewrite framework and the earlier formal basis are documented
in the preserved cycle-1 and cycle-2 reports. All new general assertions
have proofs in the component reports, with the kernel-checked subset
identified separately. Universal Collatz coverage remains unresolved.
