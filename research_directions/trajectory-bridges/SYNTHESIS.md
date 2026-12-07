# Bridges that retain the same source and ordered word

## 1. The useful distinction

Some apparent approaches are exact coordinate changes. They are valuable
for exposition and for choosing a useful quantity, but their inequalities
must not be treated as independent information. Other connections combine
existing bounds to produce an additional restriction. This pass records
both kinds explicitly.

For one chronological valuation prefix from an odd source z, put

    t_n = 2^S_n / 3^n,   Q_n = B_n / 3^n,
    x_n = (z+Q_n)/t_n,   R_n(c) = Q_n+c t_n.

Then the terminal offset is Q_n/t_n, the inverse at an anchor A is
`-R_n(-A)`, and the correction product is `(z+Q_n)/z`.
For the residual normalization, slack occupation is precisely

    Q_n/Gamma_0 = (1/3) sum_(i<n) Gamma_i^(-1).

The full original-target score is

    D_N(n) = 1 - (z+R_n(-N))/(Gamma_0 N).

These are algebraic identities, valid even for a formal positive word.
Actualness requires the congruence modulo `2^(S_n+1)`, not merely
an endpoint near an integer or an endpoint integral modulo `2^S_n`.

## 2. Additional restrictions obtained from the connections

**Slack measures height.** In the residual range `r>=4`,
`n<=3L-2`, with `Gamma_0>1` and every prefix coefficient guard,

    2^D_n N < x_n < 2^(D_n+1) N.

The lower bound is the leading coefficient. For the upper bound append
`D_n+1` formal even letters and apply the existing first-crossing offset
estimate and threshold. Their last letter crosses; no actualness of these
appended letters is claimed. The short proof is in the report and the
cross-coordinate note.

**A source error freezes approximation.** If
`E_j=3^j z+B_j-2^S_j` has valuation `m<=S_j`, its valuation remains m
under every positive formal continuation. Once `S_i>m`, the endpoint
has valuation `m-S_i`, and `v2(R_i(c)+z)=m` for every dyadically integral
rational c. This relates the terminal denominator to the first wrong
source bit and prevents interpreting nominal word length as source
approximation precision after a failure.

**Fixed centers constrain each other.** For `N=2^L-1`, the shifted states
`y+1` and `y-N` differ by `2^L`. Their odd parts are coprime, so at
least one corresponding completion retains its full ternary denominator.
At least one has dyadic precision no greater than `S_n+L`.

**The target completion has its own barrier.** On a hypothetical
nonrepeating positive orbit, at an actual guarded critical checkpoint
with `v3(y-N)<n`, its natural product is

    P_n(-N)=2^(-v2(y-N)) 3^(-v3(y-N)) (T_n+N) > 1.

The critical height band supplies `0<y-N<N`; `T_n>1` comes from the
report's infinite chronological result. The ternary condition is automatic
at the stated residual objective. This limits this completion and these
forms; it is not an obstruction to all rational approximation arguments.

**One center means one primitive period.** The defect

    K_c(W)=d C_W+u(2^s-3^ell),  c=u/d,

appears in both the shifted-state recurrence and the change of R_n(c).
All zero-defect words at a given periodic center are powers of one
primitive word. Their inverse affine maps commute; finite parity
injectivity and the elementary word-commutation lemma give the result.
For an actual source, their combined division total is bounded by
`v2(dy+u)-1`, unless the source is the periodic anchor itself.

## 3. The two controls

The residual input `N=2^163-1` reaches its normalized source after 170
shortcut steps. The actual path first descends at original time 604,
reaches the first descended odd checkpoint at 605 (odd index 216), and
reaches one at time 1306.

The stored J71 formal word agrees for sixteen odd transitions. Its next
claimed valuation 1 should be 2. The purported odd checkpoint at residual
time 52 is even; the next wrong branch produces a half-integer at time 53.
Its final denominator is `2^587`, and all integral-center approximations
retain exactly 52 bits of source precision. Yet all its formal real guards
pass and its endpoint lies within `(0.027321,0.027322)` above an admitted
odd carry candidate. Its real closeness and exact nine-step backward
suffix do not fill the missing middle. Full decoding follows the actual
source and fails the barrier at odd index 216.

The second control is symbolic and entirely actual for its displayed
prefix:

    x0(k)=2^(3k+1)-5=(1^(3k-2)011)_2.

It shadows the rational periodic anchor -5 for exactly k valuation blocks
`(1,2)`. At block boundaries the center-5 completion is the single number
5, with cofactor 1. At intermediate phases, changing the center to 7
preserves the same completion and smooth shifted values. At fixed center
5 an additive defect remains; for the small trajectory `11,17,13`, its
shifts are `16,22,18`, whereas the phase shifts are `16,24,18`.
The next valuation is 3, but need not give immediate descent; k=9 supplies
an explicit control. This construction proves finite survival, not
termination or nontermination of every member of the family.

## 4. The remaining quantitative connection

For a hypothetical nonrepeating positive orbit, the approximation error
is the absolutely convergent sum

    alpha-R_n(c) = sum_j t_(n_j) K_c(W_j)/(d 3^(ell_j)).

At c=1 the singleton terms are nonnegative and record exits. At c>1
they carry signs. The identity exposes the quantitative cancellation
problem without estimating it relative to the reduced height.

The finite missing-middle problem and this global approximation problem
should be connected through actual source arithmetic on the same blocks.
A useful next lemma must control separated block numerators or defects
beyond their known interval hull, while retaining the complete source
congruence and every original-target guard. A controlled phase dictionary
may supply the fixed-coordinate interface, but its existence and height
conditions are not automatic; a dictionary with finitely many entries is
also different from an expression with a fixed number of terms.

Two necessary controls follow from the examples. An alleged gain must
reject a formal long word whose source precision froze early. It must also
allow long finite periodic shadows whose source height grows with their
agreement length. No source-dependent all-index bound satisfying these
requirements is proved in this pass. The uniform residual objective and
universal reduction coverage remain open.
