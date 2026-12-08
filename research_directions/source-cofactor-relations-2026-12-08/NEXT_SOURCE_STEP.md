# The next source-dependent upper-bound step

The outstanding task remains a contradiction for the actual prescribed
source under the full retained critical central-endpoint contract.
Use the endpoint-filtered task in the [parent note](../entry-cutoff-envelope-2026-12-08/arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md):
at the declared cut, retain completed charge plus the exact final charge.
An arbitrary first-overweight assertion over every earlier guarded prefix
is stronger and must not be silently substituted for that task.

Two sufficient weight budgets are available from the frozen ledgers:
`W_(<=7)<=1500m` and `W_(<=9)<=2100m`. Their charged classes differ.
The current work proves neither budget. Other bands, totals, parameter
classes and universal coverage remain separate even after this case.

## Information the next proof must retain

At an anchor a the full source decomposition is

    E = 3^(L+a+2), Q = 2^(S_a+7), M_a = C_a-Q,
    C_0 = 13, C_(i+1) = 3 C_i + 2^(S_i+7).

Complete terminal-odd source congruences involve E+M, not an independently
reset cofactor. At precision K the canonical actual inverse residue is
j modulo 2^K. At the shallow anchors of the nonbase source task,
K>bitlength(j), so that residue is exactly j and its higher bits are zero.
The common short inverse slope and exact source curvature are available,
but dependent zero refinements cannot be counted as independent trials.

The normalized potential X=e-1/Gamma has both signs of drift on actual
guarded base blocks. A charged neutral block can have zero potential
change under local hypotheses that omit the exact initial cofactor.
For nonneutral blocks in the heavy range, normalization still leaves a
reduced denominator exponential in the elapsed valuation sum. These facts
identify assumptions a stronger potential proof must use; they do not
exclude a potential depending on additional source or endpoint data.

## A surviving-combination direction

For nested complete endpoints b_i relative to a, exact transport gives

    M_(b_i) = 3^(b_i-a) M_a + Q T_i.

Including the incoming endpoint, every integer combination has

    D = A M_a + Q g z,  g = gcd(T_1,...,T_s).

Identically setting A=0 removes the incoming power E along with M_a.
A useful source-preserving combination must keep A nonzero. It must also
control its rational target **after reduction**, and track the surviving
dyadic precision after every coefficient factor. Large heights of the
individual cofactors do not imply that every combination is large.

The [bounded-window theorem](strategy/BOUNDED_ODD_GCD.md) supplies an
additional structural fact. From slack at most nine, a surviving guarded
25-step window has total at most 49 and must contain a valuation one.
When every intermediate endpoint is included, the word-target gcd is
exactly a power of two. Primitive lattice coordinates (A,z) with odd A
therefore give gcd(A,D)=1; further nested endpoints leave this integer
lattice unchanged. The corresponding window after a completed charged
block is 17 steps with total at most 33. A single selected witness gives
the weaker odd-divisor bounds 511 and 63. The last short window and the
unseen final crossing have their stated exceptions.

This stabilization concerns the integer rows alone. Later endpoints
still carry stronger dyadic congruences, and rewriting them in an early
basis can require large or divisible coefficients. Their height and
precision must remain attached to the rows. In particular the stabilized
integer lattice is not itself a bounded-height source certificate.

The main unproved implication is concrete: can sufficiently large actual
charge, together with the full endpoint contract and fixed C_0=13 source,
force a combination whose reduced height is small enough relative to
its retained precision to contradict a valid arithmetic bound?
Neither the exact lattice nor its bounded short-word gcd proves this.
Coefficients chosen using separate source data are allowed, but that data
and its height remain part of the proof obligation.

Any successful argument must also explain why its selection follows from
heavy charge. Producing an isolated low-height rational, an ordinary
integer word, a formal compatible endpoint interval, or a small
combination for a non-source placeholder does not supply that implication.

## The explicit sufficient arithmetic certificate

The [small-combination theorem](arithmetic/SMALL_COMBINATION_CERTIFICATE.md)
now makes one sufficient target numerical. Choose actual complete
endpoints `p<=a<=b_i<=q` with the selected guards, and integers lambda_i.
Set

    A = sum_i lambda_i * 3^(b_i-a),
    D = sum_i lambda_i * M_(b_i),
    B = min_(lambda_i != 0) (S_(b_i)+8+v_2(lambda_i)).

Require A odd. Then D and eta=gcd(|A|,|D|) are odd. Define the reduced
bit-height parameter

    H = max(2, bitlength(|A/eta|), bitlength(|D/eta|)).

Actual terminal oddness makes B a guaranteed lower bound on the dyadic
valuation of `A*3^(L+a+2)+D`. It need not be its exact valuation.
The proved certificate says that every such actual combination obeys

    B < 1672036692832000 * H * (r+2).

It applies the inherited two-logarithm theorem with every current
height, sign and exponent hypothesis checked. It also handles exact
zero separately: selected guards imply B<4L, whereas an exactly zero
expression has reduced height H>L. Actual zero combinations exist,
so this exception cannot simply be omitted.

Thus excessive source charge would be impossible if it forced an
odd-A combination meeting the reverse inequality. The existence of
that combination is **unproved**. The small height must be established
after reduction while preserving the coefficient-weighted precision.
The theorem permits coefficients that use separate source information;
it measures the resulting height instead of assuming the coefficients
are independent of that source. A sharper proved lower bound on the
combined valuation may be useful only with its own nonvanishing or
zero-case argument: the cap B<4L uses the displayed coefficient minimum.
The present criterion is sufficient, not a necessary form of every
possible arithmetic certificate.
