# Related work: dyadic coding, rational cycles, and holomorphic extensions

Research review dated 8 December 2026. Starting repository checkpoint:
`e233cd99b644b1af21c5cf280910b0e2f9b7a3fa`, the recovery documentation
following `main` at `b8b503f677b09b732b8782438d9797366065ca09`.

## Outcome and entry points

The requested four-paper audit clarifies three exact interfaces:

1. The classical inverse series is already the project's dyadic
   completion. Rationality of the parity code remains a separate condition
   from rationality of the state.
2. Lagarias's 1985 first-crossing theorem leaves the least representative
   of a parity cylinder unresolved. At any first coefficient crossing,
   the project's Mersenne source is precisely that representative.
3. A finite word always has a rational periodic completion, but its
   compatibility with the prescribed source is still an exact dyadic
   congruence. The terminal oddness bit and original descent target remain
   necessary.

The real/complex discussion is preserved as related work, together with a
standalone numerical explorer in [PR #24](https://github.com/vkuncak/collatz/pull/24).
It supplies a different geometric reformulation, not a new bound for the
residual carry.

| Record | Contents |
|---|---|
| [Bernstein 1994 and Bernstein-Lagarias 1996](BERNSTEIN_1994_1996.md) | Primary-paper locations, two iteration clocks, conjugacy direction, inverse-series proofs, rationality and denominator-three conditions, actualness, and a parameter-normalization warning. |
| [Lagarias 1985](LAGARIAS_1985.md) | Theorem E's exact residual-source exception, density versus prescribed sources, and a guarded logarithmic-form comparison. |
| [Lagarias 1990](LAGARIAS_1990.md) | Full-paper audit, rational cycle parametrization, reduced denominators, source cylinders, fixed negative-anchor precision, and modulus restrictions in counting theorems. |
| [Holomorphic extensions](HOLOMORPHIC_EXTENSIONS.md) | The cosine and critical-integer extensions, exact complex examples, stability, and the conditional wandering-domain bridge. |
| [Interactive explorer](https://github.com/vkuncak/collatz/blob/18938a3122345f6ff31ffd01f0bef65365ba19bd/complex-explorer/README.md) | Offline, single-file JavaScript canvas explorer in its own repository subdirectory. |
| [Report integration note](../../research_report/RELATED_WORK_NOTES.md) | Suggested placement and concise related-work text for a subsequent report revision. |
| [Additional bibliography entries](references.bib) | Entries missing from the report's existing bibliography; existing keys are retained. |
| [Verification](VERIFICATION.md) | What was actually reviewed and checked in this round. |

## 1. One dictionary for the two coding directions

Write `T` for the shortcut map and `S` for binary shifting on `Z_2`.
Use

\[
Q(x)=\sum_{j\ge0}(T^j(x)\bmod2)2^j,
\qquad \Phi=Q^{-1},\qquad
Q T=S Q,\qquad T\Phi=\Phi S.
\tag{R1}
\]

`Q` sends a state to its parity code. The chronological positive sum
called `Q_n` elsewhere in the project is written `A_n` below to avoid
confusing these different objects.

For a code whose one-bits have positions `d_0<d_1<...`,

\[
\Phi\left(\sum_j2^{d_j}\right)
=-\sum_j\frac{2^{d_j}}{3^{j+1}}.
\tag{R2}
\]

The [Bernstein review](BERNSTEIN_1994_1996.md) proves the finite remainder
identity and this limit in the project's conventions. Its rationality
directions are

\[
Q(x)\in\mathbb Q\cap\mathbb Z_2
\quad\Longleftrightarrow\quad
T^j(x)\text{ is eventually periodic},
\]

\[
\Phi(\mathbb Q\cap\mathbb Z_2)\subseteq
\mathbb Q\cap\mathbb Z_2.
\tag{R3}
\]

The reverse inclusion is the Periodicity Conjecture; it is not a theorem
being imported. On positive integer states the exact stronger criterion is

\[
n\text{ reaches }1
\quad\Longleftrightarrow\quad 3Q(n)\in\mathbb Z,
\tag{R4}
\]

where `Z` is the ordinary integers. Membership in `Z_2` would be automatic.

Bernstein's 1994 conjugacy theorem uses the ordinary odd step `3n+1` and
a different code operation. The same inverse series yields (R1) after
compressing each odd step and its forced even step. The 1996 paper uses
the shortcut convention directly. Its main permutation-cycle theorems
iterate `Phi`, not `T`; no ordinary-size bound follows just by changing
the name of that iteration.

## 2. An exact prefix-and-tail identity

The following proof is included as an explanatory synthesis, without a
novelty claim. Let `P` be a binary prefix of length `h`, with `0<=P<2^h`
and `s` one-bits. For every `q` in `Z_2`, splitting the series (R2) gives

\[
\boxed{\Phi(P+2^h q)=\Phi(P)+\frac{2^h}{3^s}\Phi(q).}
\tag{R5}
\]

There is no carry between `P` and `2^h q`. The one-bits in the tail
have positions shifted by `h` and their indices shifted by `s`, which
proves the formula term by term.

For an odd valuation prefix `a_1,...,a_m`, put

\[
S_j=a_1+\cdots+a_j,\quad S_0=0,\qquad
P_m=\sum_{j=0}^{m-1}2^{S_j},\qquad
A_m=\sum_{j=0}^{m-1}\frac{2^{S_j}}{3^{j+1}},\qquad
t_m=\frac{2^{S_m}}{3^m}.
\]

Then `Phi(P_m)=-A_m`. Completing the state endpoint with `-c` gives

\[
\Phi\bigl(P_m+2^{S_m}Q(-c)\bigr)
=-A_m-ct_m=-R_m(c).
\tag{R6}
\]

This proves that a chronological completion at a known periodic anchor
`-c` is exactly the inverse image of an eventually periodic parity code.
If that anchor is odd, the terminal bit at `S_m` is also one. If it is
even, the terminal oddness condition has not been imposed.

For `c` in `Q ∩ Z_2`, the finite affine expression is rational, but
eventual periodicity of the tail `Q(-c)` is not supplied by this identity.
The parity map `Q(-c)` requires that odd-denominator domain; the finite
affine expression alone can also be formed for other rational centers.
In particular the project's target center `c=-N` must not
be declared periodic without a separate argument. This is consistent with
the existing [cross-coordinate bridge](../trajectory-bridges/CROSS_COORDINATE_BRIDGES.md).

## 3. Periodic completion retains the exact source test

For a binary word `w` of length `h`, odd count `s`, and affine numerator
`B_w`, define

\[
T_w(x)=\frac{3^s x+B_w}{2^h},\qquad
p_w=\frac{B_w}{2^h-3^s}.
\]

The [rational-cycle review](LAGARIAS_1990.md) proves that `p_w` has
the actual repeating parity word `w`, with least period dividing `h`,
and that

\[
z\text{ follows }w
\quad\Longleftrightarrow\quad
v_2(z-p_w)\ge h.
\tag{R7}
\]

If `y=T^h(z)` for such an actual prefix, subtract its affine equation
from the fixed-point equation to get the additional exact identity

\[
\boxed{z-p_w=\frac{2^h(z-y)}{2^h-3^s}.}
\tag{R8}
\]

The denominator is odd. Thus, whenever `z!=y`,

\[
v_2(z-p_w)=h+v_2(z-y).
\tag{R9}
\]

The equality also extends with `v_2(0)=+infinity` when `z=y`.
For an odd-to-odd segment both endpoints are odd, so the extra terminal
bit is visible directly. There is no newly independent estimate in
(R8): the ordinary size of `z-p_w` is fixed by the same endpoint and
affine multiplier.

In particular, if the word contains an odd input and `3^s>2^h`, its
periodic completion is negative. A positive integer source can share
many parity bits with it while being far away on the real line. Dyadic
closeness must not be used as a complex perturbation bound.

The full review proves the fixed-anchor repetition budget. For an odd
periodic anchor `p=-u/d<0`, with `d` odd, a valuation block of total
`S` can be repeated `k` times from an odd source `z` exactly only if

\[
kS+1\le v_2(dz+u).
\tag{R10}
\]

For a fixed positive `z` and fixed negative anchor this is finite.
Letting the source or anchor vary changes the budget; it does not
produce a uniform contradiction for the growing residual family.

## 4. The exact first-crossing exception

Lagarias's 1985 Theorem E applies to admissible words at their first
coefficient crossing. For sufficiently long such words it settles first
descent for every integer in the associated cylinder except possibly its
least representative. The [1985 review](LAGARIAS_1985.md) proves the
project-specific comparison in full:

\[
L=2\cdot3^r+1,\qquad N_r=2^L-1,\qquad r\ge1,
\]

\[
k=\omega(N_r)<\infty
\Longrightarrow k>L+6
\Longrightarrow 0<N_r<2^k.
\]

Therefore that cylinder is exactly

\[
\{N_r+2^k t:t\ge0\}.
\tag{R11}
\]

When the theorem's additional lower bound `k>=k_0` holds, it proves
descent for `t>=1` while leaving `t=0` available as the exception. It
does not claim that `N_r` actually is exceptional. The missing sign at
this first crossing is still

\[
B_w<(2^k-3^s)N_r.
\tag{R12}
\]

This diagnosis explains why another result for all sufficiently large
representatives of each cylinder can miss precisely the intended input.

## 5. Why the rational and holomorphic extensions differ

Here is an elementary topological obstruction that makes the distinction
explicit. There is **no continuous real function** agreeing everywhere
with the parity-defined shortcut map on odd-denominator rationals.

To prove it, fix any real `x` and let odd positive denominators `b` tend
to infinity. Choose an even integer `a_0` and an odd integer `a_1`, each
within distance one of `bx`. Then both `a_0/b` and `a_1/b` tend to `x`,
and their rational parities are respectively even and odd. Cancellation
by an odd common divisor preserves that parity. Their shortcut images
therefore tend to

\[
x/2\quad\text{and}\quad(3x+1)/2.
\]

Continuity at `x` would require these limits to agree, which happens
only at `x=-1/2`. A continuous function on the entire line is impossible.
In particular no entire complex function can agree with this rational
extension at all of its rational inputs.

The mismatch already appears at a small positive rational:

\[
T(1/3)=1,\qquad F(1/3)=3/8.
\tag{R13}
\]

The cosine interpolant agrees on integers, not on all dyadic rationals.
The dyadic conjugacy and holomorphic extension share the integer
trajectories while using different ambient domains and topologies.

For raw `F`, the negative integer `-1` is repelling and hence belongs
to its Julia set. Thus the all-integer Fatou theorem for the modified
`G` actually fails for `F`; it is not merely a theorem awaiting transfer.

## 6. What this changes in the research plan

The report already contains the inverse series, source-cylinder machinery,
rational fixed-point formula, and nested-power isometry. Their classical
attribution should be made more explicit, with the 1994 clock normalized
and the 1985 first-representative exception added to the discussion.

The most concrete research question remains a restriction on the actual
source-selected word. The reviews identify two useful checks for any
proposed next theorem:

1. Does it control the least representative in (R11), rather than only
   other members of the same parity class?
2. Does it retain the actual source condition, including its terminal
   oddness bit, the moving horizon, and the original target `N`?

The exact source account remains

\[
2^{6+b+E_i}C_i
=2^{6+b}P_i+(3^{L+2}+c_r)D_i,
\]

with all the guards in [CONTINUATION.md](../../CONTINUATION.md).
Neither these literature results nor the fractal explorer recover the
missing late proofs or establish the required carry exclusion.

The 1990 numerator-distribution theorems additionally require moduli
coprime to three. They cannot directly be applied at the ternary moduli
`3^j` in the project's offset problem. Their fixed-word counts also do
not exclude a single word selected by full source conditioning.

## 7. Scope of the deliverable

The user requested a note for related work and an examination of the four
papers, followed by an offline HTML explorer in the same repository. This
review supplies the notes and independent derivations. The companion
explorer is proposed in a separate PR, with its own `complex-explorer/`
directory and validation record. The report integration note is a prepared
editorial addition; the historical 305-page report and its frozen source
manifest are preserved. No new theorem is represented as peer-reviewed,
and no new Lean replay is claimed.
