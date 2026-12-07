# Precision resets and a source-height bound for phase runs

This note continues the common-trajectory comparison in PR #17. Its
reset law is a translation of the report's existing
`rewriting_barriers.tex`, subsection `bar:resonance`, into odd-checkpoint
and completion-center coordinates. The existing report already proves
unbounded resonant resets, forced resonance for maximal prefix-free
switches, and examples that reset before descent. Those facts are not
claimed as new here.

The additions are an explicit binary-pattern control that enters the
previous `(1,2)^k` shadow family, and a bound on the length of any actual
phase-labelled prefix in terms of its source height and its number of
nonzero phase defects. The latter combines with the separate finite-center
unit-equation theorem; no quantitative bound for all actual Collatz
sources follows without its fixed-dictionary and fixed-prime hypotheses.

## 1. Source precision at a change of center

Let c and c' be distinct positive rational numbers with odd reduced
numerators and denominators. Let y be a positive odd integer and put

    e = v2(y+c),  h = v2(c'-c),  e' = v2(y+c').

All these valuations are finite, and e,h,e' are at least one. The
ultrametric rule gives exactly three alternatives:

    e<h  => e'=e;
    e>h  => e'=h;
    e=h  => e'>h.

The final case follows because, after removing 2^h, the two summands
are odd dyadic integers. Their sum is nonzero because y+c'>0. Its
extra valuation can be arbitrarily large. Thus a precision gain occurs
exactly at resonance; the center separation bounds the incoming
precision at a gain, not the outgoing precision.

For an actual run of m copies of a zero-defect word U with length ell
and valuation total s, source z and center c, the terminal state obeys

    y+c = 3^(m ell) (z+c) / 2^(ms).

Write e0=v2(z+c), w=(z+c)/2^e0, delta=(c'-c)/2^h.
If a following zero-defect word V at center c' is to repeat n times,
with total valuation ns' >= h, then actualness requires
v2(y+c') >= ns'+1 > h. The three alternatives force

    ms=e0-h,
    v2(y+c')=h+v2(3^(m ell)w+delta),
    3^(m ell)w+delta == 0 mod 2^(ns'+1-h).

For a fixed source and two centers, a sufficiently long second shadow
therefore fixes the first shadow's stopping point exactly and imposes a
congruence on the same source cofactor. This is the odd-checkpoint form
of the report's existing resonance/source-coupling calculation. The +1
retains terminal oddness; the older binary-block countdown may end at an
even state and uses a different endpoint convention.

## 2. An explicit unbounded reset into the existing shadow family

For k>=0 define

    z_k = (2^(6k+5)-11)/3 = ((10)^(3k) 0111)_2.

The exponent 6k+5 is odd, so the numerator is divisible by three.
The binary formula follows by summing the geometric series of the
alternating prefix. Leading zeros in the k=0 display are ignored.
The source is a positive odd integer and

    z_k+1 = 8(2^(6k+2)-1)/3,
    v2(z_k+1)=3.

Its first actual valuation is one, and the next state is

    x_k=(3z_k+1)/2=2^(6k+4)-5.

This is exactly the previous shadow family with parameter n=2k+1.
The next valuations are n copies of (1,2), followed by valuation 3.
At the switching state x_k,

    v2(x_k+1)=2,
    v2(5-1)=2,
    v2(x_k+5)=6k+4.

One resonant center change therefore increases the available precision
by 6k+2, although both the source's center-1 precision and the separation
of the two centers are fixed. The total valuation in the displayed
prefix is 6k+4, and its exact budget is

    6k+4 = initial_precision 3 + reset_gain (6k+2)
           - terminal_precision 1.

Every displayed shortcut state stays at least z_k. The first odd step
increases a positive input; the subsequent full (1,2) blocks increase
their positive inputs, and their intervening even states are larger than
the final odd state. The exit after these blocks need not imply descent,
and no termination claim is made for the entire family.

As a labelled phase path, choose center 1 initially, then 5,7,5,7,... .
Exactly one transition has a nonzero phase defect: the initial step has
1+2*5-3*1=8; all the remaining displayed transitions have zero defect.
The initial shifted numerator is 8(2^(6k+2)-1)/3. Its prime support varies
with k; the family does not establish smoothness in a prescribed finite
prime set for all parameters.

This is a concrete control against a source-independent reset budget.
It does not refute the source-height bound below, since the binary source
length grows linearly with k.

## 3. Phase-defect count controls the length of an actual prefix

Fix a finite nonempty dictionary C of rational centers c=u/d >=1,
in reduced form with positive odd u,d. Put U=max_C u. Consider any
finite actual odd trajectory

    y_0,y_1,...,y_n,  2^(a_i) y_(i+1)=3y_i+1,

and select any c_i=u_i/d_i in C at each checkpoint. Define

    Z_i=d_i y_i+u_i,
    Delta_i=1+2^(a_i)c_(i+1)-3c_i,
    q=#{i : Delta_i != 0}.

Every Z_i is a positive even integer. On a zero-defect edge,

    2^(a_i) d_i Z_(i+1)=3 d_(i+1) Z_i,
    v2(Z_(i+1))=v2(Z_i)-a_i.

The denominators may change; their oddness preserves this exact valuation
identity. On a consecutive zero-defect run of r transitions beginning
at checkpoint i, terminal oddness gives

    r <= sum a_j <= v2(Z_i)-1.

The basic growth bound of the actual positive orbit is

    y_(i+1)+1 <= (3/2)(y_i+1).

Because c_i>=1 gives d_i<=u_i<=U,

    Z_i <= U(y_i+1),
    v2(Z_i) <= H+(kappa-1)i,
    H=log2(U(y_0+1)),  kappa=log2(3).

Partition the prefix at its q nonzero-defect edges. If a zero run starts
at index i and is followed by one nonzero edge, the next start i' obeys

    i' <= i + [H+(kappa-1)i-1] + 1 = kappa i+H.

Starting with i=0 and iterating at most q times gives

    i_q <= H(1+kappa+...+kappa^(q-1)).

The final zero run has no following nonzero edge. Its endpoint therefore
satisfies the source-height bound

    n+1 <= H(1+kappa+...+kappa^q)
         = H (kappa^(q+1)-1)/(kappa-1).                    (A)

No distinct-state, smoothness, infinite-orbit, or no-descent assumption
is needed for (A). Actual positive odd states are essential. Repeated
states may increase q repeatedly, so (A) by itself does not exclude a
positive cycle.

There is an exact integer-only weaker version. Let

    H0=floor(log2(U(y_0+1))).

Replacing the one-step growth factor 3/2 by 2 gives

    n+1 <= H0 (2^(q+1)-1).                               (B)

Its proof uses the same partition and the integer recursion i'<=2i+H0.
This version is convenient for exact finite verification. Conversely,
a long actual prefix forces at least

    q >= log_kappa(1+(kappa-1)(n+1)/H)-1

nonzero phase events, with the integer ceiling understood. This count
bound does not control their locations or sizes.

## 4. What the unit theorem adds, and what remains missing

Suppose every checkpoint is covered by a center c_i whose integer
numerator Z_i is supported on a fixed finite prime set S containing 2.
For fixed centers c=u/d,c'=u'/d', the transition equation is

    3d'Z + du' 2^a - d 2^a Z' = d'(3u-d).

The finite-center companion note applies the Evertse--Schlickewei--Schmidt
theorem to the nondegenerate transitions. The right side is positive;
the only possible vanishing subsum is 3d'Z-d2^a Z'=0, exactly the
zero-defect phase relation. The other apparent cancellation forces
y'=0 and is excluded by positivity.

Let B(C,S) be any valid bound on the number of nonzero-defect covered
transitions over all ordered center pairs. On a finite run with distinct
odd states, these transitions cannot repeat, so q<=B(C,S). Substitution
in (A) or (B) gives a uniform O_(C,S)(log(y_0+1)) bound for a fully
covered distinct-state run. This is a bound on the length of an entire
covered run from its source; it is not a bound on the time of the last
exception along an arbitrary orbit.

The constant inherited from the unit theorem is enormous. The result
does not show that actual residual trajectories are covered by a fixed
dictionary or fixed prime set, and an allowed dictionary or prime set
growing with the horizon invalidates that uniform conclusion. The
current linear-in-source-bitlength residual objective also does not
contradict a logarithmic bound with an unspecified or enormous constant.

The J71 formal candidate cannot inherit (A) after its first wrong odd
checkpoint: its purported endpoint 17 is even, and endpoint 18 is
nonintegral. The verification explicitly retains that guard.

## Verification scope

`verify_reset_budget.py` uses integer and Fraction arithmetic. It checks
the resonant-reset law, actual periodic shadows, the binary reset family,
the exact zero-run valuation budget, and (B) over phase labels chosen by
dynamic programming to minimize q. Small cases independently enumerate
all labels and check that minimum. It also reconstructs the stored J71
word and identifies the first loss of the positive-odd-integer guard.

The finite checks do not prove the unit theorem or its infinite
consequences. Formula (A) is established by the displayed proof; no
floating-point comparison is used as its certification.
