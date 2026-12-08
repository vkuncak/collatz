# A guarded short window removes every odd lattice divisor

Date: 8 December 2026. Integration parent:
`6146085ec1b70d95f1de7d68700fbf9e4b517b67`.

## Result and scope

A guarded anchor of slack at most nine that has 25 further guarded
valuations before the declared cut supplies a nonneutral complete word
of total at most 49. A single suitably chosen endpoint bounds the odd
part of the endpoint lattice's gcd by 511. If every intermediate
endpoint of that short window is included, the odd part is exactly one.
Immediately after a completed charged block, the corresponding bounds
are 17 valuations, total 33, and single-endpoint odd part at most 63.

These are consequences of the original guards and integer word
identities. They apply to positive formal profiles with those original
barriers, as well as to actual prescribed-source prefixes satisfying
them. They are not a source occupation bound. An integer lattice can
stabilize while later congruences carry higher dyadic precision, and
removing an odd common divisor does not prevent numerical cancellation
in a linear combination.

## 1. Retained contract

Keep the prescribed source

\[
r=4+2^{54}j,\quad j\ge0,\quad L=2\cdot3^r+1,\quad N=2^L-1,
\quad z=(3^{L+2}+13)/128,
\]

the protected prefix P of length p=16 and total S_p=51, the shortcut
clock starting at 2z, and the original cut
`n=floor(17L/8)`, `m=n-p`, `d=floor(3m/4)`, `q=p+d`.
The original barriers and slacks are

\[
U_i=\lfloor(L+i+2)\kappa\rfloor-L-7,\qquad
\delta_i=U_i-S_i,\qquad\kappa=\log_2 3.
\]

Assume positive valuations and `S_i<=U_i` through the stated indices
at most q. In the retained range these are the actual original-target
guards when the prefix is actual. No guard at q+1 is assumed.

At a fixed incoming anchor a, retain

\[
Q=2^{S_a+7},\quad M_a=C_a-Q,\quad C_0=13,
\quad C_{i+1}=3C_i+2^{S_i+7}.
\]

For the first k following valuations, let V_k be their total, B_k
their ordered affine numerator, and

\[
T_k=3^k+B_k-2^{V_k},\quad T_0=0.
\]

The [shifted recurrence](../dynamics/NORMALIZED_COFACTOR_POTENTIAL.md)
gives

\[
M_{a+k}=3^kM_a+QT_k,\qquad
T_k=3T_{k-1}+2^{V_{k-1}}(4-2^{a_{a+k}}).             \tag{1}
\]

The [integer lattice theorem](../arithmetic/ELIMINATION_LIMITATION.md)
includes the incoming row `(1,M_a)`. For any selected complete endpoints,
its lattice is `D=A M_a+Qg z`, where g is the nonnegative gcd of
their T values. For **primitive lattice coordinates** `(A,z)` with A
odd, it gives `gcd(A,D)=gcd(A,g)`. Primitivity here refers to (A,z),
not merely to a chosen vector of row coefficients.

## 2. A bounded first nonneutral endpoint

### Theorem 1

Let p<=a and consider either row of this table:

| Entry hypothesis | Required guarded window | Complete-word total bound | Odd part bound from one endpoint |
|---|---:|---:|---:|
| `0<=delta_a<=9` | `a+25<=q` | 49 | 511 |
| `0<=delta_a<=6` | `a+17<=q` | 33 | 63 |

There is a first following valuation A different from two within that
window. If h is the number of initial twos, its prefix word is
`G=(2,...,2,A)`, of length k=h+1 and total V=2h+A. In the first row,
k<=25, V<=49 and A<=11; in the second, k<=17, V<=33 and A<=8.
Its nonzero word target is

\[
\boxed{T_G=4^h(4-2^A).}                               \tag{2}
\]

Writing `nu=v_2(T_G)` and `t=|T_G|/2^nu`, one has

\[
t=\begin{cases}
1,&A=1,\\
2^{A-2}-1,&A\ge3,
\end{cases}
\]

so t<=511 or t<=63, respectively. If this endpoint is included among
nested endpoints from a, the odd part of their gcd g divides t.

**Proof.** The exact comparisons

\[
3^{25}<2^{40},\qquad 3^{17}<2^{27}                    \tag{3}
\]

give `U_(a+25)-U_a<=40` and `U_(a+17)-U_a<=27` for every
phase. The guard therefore bounds the full window's total by
`9+40=49` or `6+27=33`. A word with every valuation at least two
would instead have total at least 50 or 34. In particular the window
contains a valuation one, and hence a first valuation different from two.

During the initial twos, slack changes by `w_i-2<=0`, since each
barrier increment w_i is one or two. The guard at the first different
step therefore gives

\[
A\le\delta_{a+h}+w_{a+h+1}\le\delta_a+2.
\]

Its prefix total is at most the full-window total. Formula (1) has
zero increments during all the initial twos, giving (2) at the first
different valuation. Factoring (2) proves the odd-part statement.
Since g divides this particular nonzero target, its odd part divides
t. QED.

At a guarded crossing of an original charged block, the next slack is
at most `sigma+w_b-a_b<=5+2-1=6`. Thus the second row applies at
that next anchor if 17 more guarded valuations are available. It does
not assume that the following charged block occurs within 17 steps.
The selected endpoint is an ordinary complete-prefix endpoint, not
necessarily a renewal crossing.

This removes a short-gap requirement for the **odd common divisor**:
the single nonneutral witness can be chosen from the immediate guarded
continuation, independently of how far away another selected charged
block lies. It does not bound numerical cancellation in D.

## 3. Exact odd gcd when every intermediate endpoint is included

For a nonzero integer u define `odd(u)=|u|/2^(v_2(u))`, and set
`odd(0)=0` only for gcd notation in this section.

### Lemma 2. Full-prefix odd gcd

For any nonempty positive valuation word of length K, put
`g_K=gcd(T_1,...,T_K)`. If every valuation is two, then g_K=0.
Otherwise

\[
\boxed{
\operatorname{odd}(g_K)=
\gcd_{1\le i\le K}\operatorname{odd}(4-2^{a_{a+i}}).
}                                                       \tag{4}
\]

If some valuation is one, the value in (4) is one. If no valuation
is one and the word is not all twos, it is instead

\[
\boxed{\operatorname{odd}(g_K)=2^u-1,\qquad
u=\gcd\{a_{a+i}-2:a_{a+i}\ne2\}.}                      \tag{5}
\]

**Proof.** The recurrence (1) is an integer triangular row change
with diagonal one between the lists

\[
(T_1,\ldots,T_K)
\quad\text{and}\quad
\bigl(2^{V_{i-1}}(4-2^{a_{a+i}})\bigr)_{i=1}^K.
\]

Both lists therefore have the same gcd. Removing their powers of two
gives (4). A valuation one contributes odd part one. Otherwise each
nonzero contribution has odd part `2^(a_(a+i)-2)-1`.
The identity
`gcd(2^u-1,2^v-1)=2^(gcd(u,v))-1` follows by the ordinary Euclidean
algorithm on the exponents, and iteration proves (5). QED.

### Corollary 2.1. A full short window has no odd common divisor

Under either row of Theorem 1, include **every** endpoint from a+1
through a+25 or a+17, respectively. Then

\[
\boxed{g=2^\nu>0,}                                    \tag{6}
\]

where nu is the first-departure valuation in the shifted-cofactor
theorem. Thus any primitive lattice coordinates (A,z) with odd A
give

\[
\boxed{\gcd(A,D)=1.}                                  \tag{7}
\]

Additional nested complete endpoints along the same positive
continuation do not change this integer row lattice.

**Proof.** The full short window contains a valuation one by the
total-budget argument in Theorem 1, so Lemma 2 gives odd part one.
Before the first departure from two the targets vanish. At and after
that departure, all prefix targets have the same finite dyadic
valuation nu, by the first-departure formula. Hence their gcd is
exactly `2^nu`. Equation (7) is the primitive odd-A lattice theorem.
Every later nested target still has valuation nu, so adjoining it
leaves the gcd and the integer lattice unchanged. QED.

The last assertion concerns the lattice of integer row combinations,
not their attached congruence precisions. A later endpoint can have a
larger valuation total and a stronger dyadic congruence. Expressing its
row using earlier generators can require large or highly divisible
coefficients. Those precision and height effects must still be tracked.
Neither (6) nor (7) prevents small numerical values of `A M_a+Qg z`.

## 4. Source inversion and the terminal boundary

The complete short windows have total at most 49 or 33, so every
prefix in them lies within the parent's common 55-bit inverse-slope
theorem. For inversion beyond sixteen bits use the full slope

\[
d_*\equiv23644743928389883\pmod{2^{55}},
\]

reduced to the required precision; the sixteen-bit value 8443 cannot
simply be reused at higher precision. The incoming complete prefix,
canonical parameter cylinder, and terminal oddness remain part of
that theorem. The availability of these inverses supplies no count
of zero refinements.

The window hypotheses must remain explicit. For an arbitrary guarded
anchor a<=q, failure of `a+25<=q` means that fewer than 25 valuations
remain. There are at most **25** such index positions, including a=q.
If a is an anchor of a block completed by q, then a<=q-1 and at most
**24** such positions remain. The corresponding numbers for the
17-step statement are **17** arbitrary anchor positions or **16**
completed-block anchor positions. This is a bound on positions in
the terminal window, not a bound on all charged blocks.

The unique final block truncated at q+1 remains separate. Its charge
is accounted for by the exact final-weight identity; this note does
not assert a guard or a complete-word dictionary for its unseen
crossing. Future critical total, central endpoint, source-family
coverage, and the source occupation bound remain open obligations.

## 5. Exact controls and attribution

`verify_bounded_odd_gcd.py` records focused exact controls in
`validation.json`. The proof uses the existing shifted-word identities
and lattice description; its new input is the bounded guarded window
selection and the resulting odd-gcd restriction. Exact finite tests
calibrate first departures, complete-prefix gcds, phase boundaries,
inverse precision ranges, and terminal indexing. They do not establish
the uniform result by sampling or provide a prescribed-source count.
No full nonbase source, historical-suite replay, Lean proof, or external
peer review is claimed.
