# Exact short carry certificates and a limitation of fixed-modulus sieves

## Results and scope

This continuation applies the previous report's sharp source-conditioned
extrema to the retained `r=4, J=71` carry. It produces two short exact
exclusions:

- With the already retained nine-step suffix, **prefix 19** excludes every
  possible guarded middle. Prefix 18 still leaves the endpoint in the
  exact interval hull.
- Without fixing any suffix, **prefix 32** excludes that same endpoint
  among all guarded words of the specified length and total. Prefix 31
  still leaves it in the exact interval hull.

The first certificate uses just the three additional actual valuations
`(2,1,1)` after the earlier 16-step prefix. This is stronger than rejecting
one displayed formal completion: it excludes every middle to the specified
endpoint/suffix. It does not exclude every carry or prove the residual
family's uniform descent objective.

The second result is a limitation of adding fixed congruences away from
the primes 2 and 3. A large family of formal words preserves the actual
16-step prefix, the nine-step suffix, the total, and every original-target
barrier. Its real endpoint diameter is less than `5.565e-20`, while its
numerators attain every residue modulo each integer `M<=161` coprime to
6. Exact controls also prove full coverage modulo 385, 5005, and 85085.
**This narrow interval lies about 141.299 below the J71 endpoint.** It is
not a completion near J71, and it does not prove saturation inside an
arbitrary specified carry cell.

Baseline: research snapshot `8fba8d779b66948be807599c34426549449409cd`,
report head `26c321103b81bb3ec3edb2148248a322162c15f3` (PR #17).
The mathematical inputs are the exact source filter, source-conditioned
extrema, and the J71 bridge data already in:

- `research_directions/residual-prefix-suffix/PREFIX_SUFFIX_BRIDGES.md`;
- `research_directions/residual-carry-reconciliation/SOURCE_CONDITIONED_EXTREMA.md`;
- `research_directions/trajectory-bridges/COMPARATIVE_TRACE.md`;
- `research_directions/trajectory-bridges/GLOBAL_BRIDGES.md`.

No literature priority, formal proof-assistant certification, or new
infinite-orbit theorem is claimed.

## 1. An exact loss budget for a fixed carry

Use the report's original residual target N, normalized source z, horizon
n, cumulative valuations S_i, terminal total s, and barriers U_i. A
formal n-step word has numerator

    B_n = sum_(i=0)^(n-1) 3^(n-1-i) 2^S_i,

and endpoint `(3^n z+B_n)/2^s`.

Fix an actual prefix of length p and a suffix of length k and total v.
Put `m=n-k`, `sigma=s-v`. At unknown interior indices `p<i<m`, the
sharp upper cumulative positions are

    V_i = min(U_i, sigma-m+i).

The fixed prefix, positions V_i, fixed endpoint S_m=sigma, and fixed
suffix define the maximizing word when the feasibility hypotheses of the
previous extrema theorem hold. Write its final endpoint as M_p. For an
odd carry endpoint Y, define the **remaining upper headroom**

    H_p(Y)=M_p-Y.

After exposing the actual prefix through q, with `p<q<m`, the exact loss
in the upper endpoint is

    L_(p,q) = 2^(-s) sum_(i=p+1)^q
               3^(n-1-i) (2^V_i-2^S_i).                    (1)

All summands are nonnegative. The future ceiling V_i is unchanged by the
extension, so

    H_q(Y)=H_p(Y)-L_(p,q).                                  (2)

If `L_(p,q)>H_p(Y)`, no guarded word through that actual prefix can reach
Y with the fixed suffix, length, and total. If the actual prefix itself
violates a ceiling or remaining-total condition, infeasibility is already
established before applying the displayed formula.

This is an exact monotone exclusion budget. It is a reformulation of the
existing extrema and slack-loss formulas, not an additional independent
inequality. It is useful because it isolates how few source bits suffice
to exclude a particular carry after its suffix has been fixed.

### Center-defect interpretation

For any reduced rational center `c=u/d`, the full-word defect is

    K_c(W)=d B_n(W)+u(2^s-3^n).

Let `D_Y=2^s Y-3^n z` be the required numerator. It need not be attained
by any word. Its algebraic required defect is

    K_c^req(Y)=d D_Y+u(2^s-3^n).

For the maximizing completion W_p^+,

    K_c(W_p^+)-K_c^req(Y) = d 2^s H_p(Y).                  (3)

The defect decrease when exposing more actual coordinates is exactly
`d 2^s L_(p,q)`, independently of the center. Comparing words of the
same length and total therefore converts the signed center-defect
comparison into the nonnegative coordinate loss (1). The unknown required
numerator is never called an actual word merely because its defect can
be written down.

## 2. A short exclusion of J71 with its nine-step suffix

The parameters are

    N=2^163-1, z=(3^165+13)/128,
    n=346, s=639, p=16, S_p=51.

The fixed chronological suffix is

    (2,2,4,1,1,2,3,2,2),

with length 9 and total 19. Its target endpoint is

    Y=22058905633630625559373681329974072510627341517875.

The suffix lifts Y to the positive odd source

    Z=587574024124621928226027975264413276860833593950273.

Its actualness and original-target guards are checked independently.
The preceding full prefix must therefore have length 337 and total 620.

At the original p=16 cut, the sharp maximum endpoint is about
`Y+1.294510621378...`. The next actual valuations are `(2,1,1)`, so

    S_17=53, S_18=54, S_19=55,

whereas their upper positions are

    V_17=118, V_18=120, V_19=121.

These three coordinates consume about `1.469938942272...` of upper
headroom. Exact rational margins are:

| Exposed actual prefix | Upper endpoint minus Y |
|---|---:|
| 16 | between 1.294510621378 and 1.294510621379 |
| 18 | between 0.230072076974 and 0.230072076975 |
| 19 | between -0.175428320894 and -0.175428320893 |

Thus every guarded middle for this suffix is excluded after prefix 19.
The prefix-18 minimum is still below Y and its maximum above Y, so this
is the first exclusion by these nested sharp interval tests.

The previous prefix used `S_16+1=52` normalized-source bits. The new
certificate uses `S_19+1=56`, only **four additional source bits**. This
is distinct from the earlier fact that the displayed J71 formal word
first mismatches at bit 52: rejecting that one word did not by itself
exclude all other middle words.

The exact positive integer

    2^639 Y-3^346 z-B_max,19 > 0

and a word attaining B_max,19 are saved in
`r4_j71_short_certificates.json`. Its positivity is the finite certificate.
No trajectory information beyond the exposed actual prefix is needed.

## 3. Excluding the endpoint without fixing a suffix

Set k=v=0, so the unknown ceiling is simply

    V_i=min(U_i,s-n+i)=U_i,  i<n.

The same calculation gives:

| Exposed actual prefix | Upper endpoint minus Y |
|---|---:|
| 31 | between 0.252857020050 and 0.252857020051 |
| 32 | between -0.280532995894 and -0.280532995893 |

The prefix-31 minimum is below Y, so its interval still contains the
endpoint. Prefix 32 excludes Y for **every suffix**, subject to the same
length n=346, total s=639, source, and original-target guards.

Here `S_32=82`, hence 83 normalized-source bits suffice. The earlier
analysis followed the prescribed source to odd checkpoint 216 to see its
first barrier failure. That long replay remains a valid control, but is
not needed for these particular carry exclusions. Other carry endpoints
and other terminal totals remain separate questions.

## 4. A modular saturation theorem inside a narrow formal interval

Assume a feasible formal word contains q consecutive pair slots after a
fixed p-step prefix with cumulative total t. In each slot independently
choose `(1,2)` or `(2,1)`. The slots have equal odd lengths and equal
division totals, so all later cumulative positions are unchanged. Suppose
both choices satisfy the barriers in each slot; for the residual Beatty
barriers this follows, for example, from starting slack at least one.

Let the full length and total remain n,s. Switching slot j (indexed from
zero) from `(1,2)` to `(2,1)` changes the numerator by

    delta_j = 2^(t+3j+1) 3^(n-p-2j-2).                     (4)

The changes at different slots add exactly. The resulting `2^q` words
preserve their fixed ends, total, barriers, and the original prefix source
cylinder. For any modulus M coprime to 6, each delta_j is a unit modulo M.

**Saturation theorem.** If `q>=M-1`, the attainable numerators cover every
residue modulo M.

**Proof.** Let A_j be the subset sums of the first j increments modulo M.
Then `A_(j+1)=A_j union (A_j+delta_j)`. If A_j is a proper nonempty subset
and its union does not grow, it is invariant under translation by the
unit delta_j. That translation generates the whole additive group, so
A_j would be the whole group, a contradiction. Thus the cardinality grows
by at least one until it reaches M. It starts at one, proving the claim.
This proof uses no equidistribution assumption. QED.

### Exact real diameter

Write `Lambda=3^(n-p)/2^(s-t)`. The normalized first increment is
`delta_0/2^s=2 Lambda/9`, and the ratio of successive increments is 8/9.
The total endpoint diameter is therefore exactly

    width = 2 Lambda (1-(8/9)^q) < 2 Lambda.                (5)

The words can consequently fill every fixed coprime residue while their
real endpoints occupy a very narrow interval. This does not impose the
complete dyadic source congruence, which is a different condition.

### Concrete r=4 control, and its essential limitation

Use the actual first 16 valuations, then 160 switchable pair slots, then
one valuation 89, then the fixed nine-step suffix from Section 2. The
length is `16+320+1+9=346`, and the total is `51+480+89+19=639`.
Every choice satisfies every original coefficient barrier. The large
valuation is **after** the pair slots; placing it immediately after the
known prefix would not preserve those guards.

The width bound is

    2 Lambda = 2*3^330/2^588 < 5.565e-20.

Every residue modulo every M<=161 coprime to 6 occurs. The exact finite
driver additionally finds full residue coverage modulo

    385=5*7*11,
    5005=5*7*11*13,
    85085=5*7*11*13*17,

the last after 26 pair slots. These larger-modulus facts are finite
controls, not a theorem extending the threshold `q>=M-1`.

For each tested modulus, the receipt gives switch positions whose
numerator matches the required J71 numerator modulo M. They also preserve
the 52-bit source cylinder and the suffix residue modulo 3^9. Nevertheless
the entire narrow family has

    -141.298557262205 < X-Y < -141.298557262204.

Thus none of these words approximates the J71 endpoint. This family
shows why fixed coprime congruences plus some narrow real interval do not
generically provide a source selector. It does **not** show that such
congruences are useless inside the particular carry cell required by a
given endpoint. In the J71 fixed-suffix class, reserving even two of these
low pair slots already puts the sharp upper endpoint below Y; the short
certificate explains this rigidity.

For orientation, the zero-carry endpoint in the original window
`J=0,...,78` is `Y_0=Y-142`. The narrow family is between
`0.701442737795` and `0.701442737796` above Y_0. However, Y_0 is already
below the sharp prefix-16 lower interval **with the fixed J71 suffix**
and does not satisfy that suffix congruence. Without fixing the suffix,
the broader prefix-16 interval does retain Y_0: its lower endpoint is
about `Y_0-0.108304958127...`. The numerical proximity therefore supplies
no integer endpoint retained by the full fixed-suffix class and no
stronger attainability assertion.

## 5. Relation to block order and the actual-shadow control

For two valuation blocks A,B, put

    d_A=3^ell_A-2^s_A, c_A=C_A/d_A,
    d_B=3^ell_B-2^s_B, c_B=C_B/d_B.

Their order changes the numerator by

    C_(AB)-C_(BA)=d_B C_A-d_A C_B=d_A d_B(c_A-c_B).          (6)

Since both denominators d_A,d_B are odd, its dyadic valuation is the
valuation of the center difference. For unequal concatenated parity
words, it is exactly the first shortcut-bit position where AB and BA
differ. A prefix before the swap adds its cumulative division total to
that precision; a fixed suffix multiplies the difference by a power of
three. This supports the exact unit increments (4), and is consistent
with the report's existing common-center and source-error lemmas.

The actual family `2^(3k+1)-5` retains its `(1,2)^k` prefix and never
descends during that prefix. The driver rechecks k=1,...,40 and the next
valuation 3. The modular saturation family is expressly formal; it does
not turn these actual shadows into spurious exclusions. No bound
independent of source height is inferred.

## 6. Verification

Run `verify_separated_blocks.py --repo /path/to/checkout`. It writes the
short certificates and `separated_blocks_receipt.json`. It uses exact
integers and rational comparisons; decimal enclosures are obtained by
integer division. The core finite exclusions require only 32 actual odd
steps after the independently checked canonical prefix.

The controls also exhaust small guarded completion classes, check center
loss identities, test block commutators against the first differing
parity bit, verify generic finite subset-sum growth, and reconstruct
residue-matching members of the narrow formal family. Counts overlap and
are not a count of distinct tested sources. The ordinary written proofs
carry the general statements; finite controls supplement them.
