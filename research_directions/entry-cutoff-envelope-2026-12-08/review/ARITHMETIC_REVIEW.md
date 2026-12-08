# Independent review of endpoint filtering and charged-prefix height

Date: 8 December 2026. Reviewer: parallel source-strategy workstream.
Parent checkpoint: `d47c63095e608ea2668aef52ec867f17a90574c1`.

**Outcome: accepted with its stated hypotheses.** The proof in
`../arithmetic/ENDPOINT_FILTER_AND_COFACTOR_HEIGHT.md`, its report
fragment, and the checker retain the full source and distinguish the
necessary endpoint filter from exact source feasibility. The height
lower bound is a valid diagnostic; it is not an occupation upper bound.

## 1. Cutoff-nine inversion and the endpoint scope

The 130 internal words and 910 complete words remain coarse envelopes.
The crossing bound uses a guarded next checkpoint and is not applied
to an unseen final crossing. The total at most sixteen fits within the
inherited common-slope theorem's 55-bit precision. Direct reduction of
its exact constant gives `23644743928389883 mod 2^16 = 8443`.
The refinement formula retains the entire incoming word, which the
final text explicitly requires to extend P. The terminal oddness bit
accounts for the division by two in that formula.

The source task is correctly restricted to actual q-prefixes whose
**actual** continuation satisfies every retained feasible endpoint
hypothesis. The exact completed-plus-final identity avoids requiring
an unnecessary maximum-weight reserve. It neither introduces a guard
at q+1 nor substitutes mere formal extendibility for actual continuation.

## 2. Inherited suffix extrema and the necessary interval test

The remaining total `M=U_n-S_q` is at least the suffix length `t=n-q`,
because the incoming prefix is guarded and each barrier increment is
at least one. Hence both extremal formal suffixes exist. The minimum
uses unit increments until its positive last increment. The maximum
joins directly to the first remaining barrier and thereafter follows
each barrier. Every free cumulative total enters the affine endpoint
with a positive coefficient, so coordinatewise monotonicity supplies
the stated attained extrema. The geometric minimum and the
`lambda_q/3 + Gamma H_tail/3` maximum include the incoming visit
correctly, including the edge case t=1.

The intersection with the central band, original lower target, and
residues 1 or 5 modulo six is necessary only. For incoming value 23,
length two, total five and barriers (2,4,5), direct enumeration gives
the four stated endpoints and confirms that 7 lies strictly in their
interval but is not attained. Conversely, an exact odd integral affine
endpoint from an actual odd state does enforce the full valuation word;
the proof does not treat that stronger predicate as an independent
cheap source filter. The inherited status of the extrema is explicit.

## 3. Completed charge and the reduced late target

Each completed charged block has a distinct terminal c<a, with level
at most five. Its last visit contributes strictly more than 1/192,
because `f_c>1/2`. These contributions all belong to `e_a-e_p`;
the positive incoming carry `e_p` preserves strictness, including
the zero-block case. Since no terminal weight exceeds 100304,

\[
e_a>\mathfrak C_a^{(9)}/19258368.
\]

For the height theorem, the **incoming guard alone** is sufficient.
With `e_a>=2^16`, a nonempty positive candidate word, and `V<=16`,

\[
\frac{D_{a,G}}{2^{S_a+7}}
=3^k\Gamma_a e_a+B(G)-2^V
\ge3e_a+1-2^{16}>2e_a.
\]

Thus no guard at the candidate endpoint is needed. The source cofactor
is odd and the added term even, so D is odd. Its positivity and strict
size give `D>2^(S_a+24)`. The fraction -1/D is already reduced,
so its logarithmic height is exactly ln D; the lower bound is not
lost through cancellation in rational reduction.

For an actual incoming checkpoint, multiplying the full terminal-odd
condition by `2^(S_a+7)` gives modulus `2^(S_a+V+8)`, exactly as
stated. The associated two-logarithm target is nonzero because D is
positive. The proof establishes height **at least linear** in S_a;
it does not establish a charge upper bound or rule out a different
identity that genuinely eliminates the evolving cofactor.

## 4. The heavy-case threshold

The exact product is

\[
2^{16}\cdot192\cdot100304=1262116405248,
\]

and `2100*601007860-100304` exceeds it by 448. The completed-charge
inequality therefore guarantees the height theorem's carry hypothesis
at the stated size. The comparison index r=18 gives m=1646537064,
and every nonbase prescribed parameter is larger. This threshold is
kept separate from the smaller cutoff-ledger threshold 658614.
The exact final-weight cap makes every relevant nonbase weight-budget
failure satisfy the needed completed-charge lower bound.

## 5. Exact checks and final bindings

The canonical arithmetic checker was read and its **5,969** assertions
replayed without rewriting its receipt. It uses finite source-cylinder
residues for all 910 candidate words and explicitly avoids inferring
moving guards at their new parameters. Its original-scale formal carry
profile and its algebraic height examples are separately labelled.
Importing frozen modular helper functions does not execute their
historical test suite.

The separate review driver passed **5,356** exact controls. These
include formal suffix extrema at several lengths and phases, the
interval negative example, complete-word congruence equivalence from
the actual base prefix, constructed odd-cofactor height boundary
cases, the charged-terminal lower bound, and both threshold products.
The constructed cofactors test only the normalized algebraic hypotheses;
they are not claimed to be reachable prescribed-source prefixes.

The final proof explicitly requires the incoming word to extend P,
uses the lower-bound wording for the height, and fixes the interval
typesetting. No remaining mathematical or verification-scope issue
was found. `arithmetic_review.json` identifies the exact reviewed
versions. No nonbase full trajectory, historical-suite replay, Lean
proof, or external peer review is claimed.
