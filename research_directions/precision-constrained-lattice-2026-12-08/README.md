# Precision-preserving relations and the remaining height bound

Date: 8 December 2026. This checkpoint follows [PR #38](https://github.com/vkuncak/collatz/pull/38)
at `0e3e9c06777035cccd206d6218cc34d20705dec0`; the parent mathematical
component remains frozen at `cba54f8743c93f79a779454a1b716afacc4784ce`.

**Main result.** After a valuation-one witness, all integer endpoint
combinations preserving a specified binary precision form exactly one
congruence lattice. Four weighted rows already generate it. This closes
the stated coefficientwise precision question and makes the remaining
small-height selection exact. It does not establish a charge bound.

| Result | Proved conclusion | Required scope |
|---|---|---|
| [Exact precision lattice](arithmetic/PRECISION_CONSTRAINED_LATTICE.md) | At target B, the weighted rows generate exactly `D+E_0 A == 0 mod 2^B`; the index is `2^B`, and four rows suffice constructively. | Include the incoming row and a valuation one whose incoming precision is at most B; B cannot exceed the final endpoint precision. |
| Odd-factor reduction and height | Every reduced odd pair in that congruence has a new precision-preserving row representation. Small reduced height is equivalent to a bounded coprime odd pair. | No bound on the representing coefficients or implication from heavy charge is asserted. |
| [Sharp odd-coefficient geometry](geometry/ODD_COEFFICIENT_SELECTION.md) | For B>=3 the universal odd-pair norm bound is `2^(B-2)+1`, attained by a free odd residue; its minimum bit height is B-1. | The extremal residue is not an actual high-charge source example at the retained precision scale. |
| Pigeonhole parity and zero | The ordinary square-root construction has explicit parity and precision effects. Under the actual source cut its exponential expression cannot be zero. | Its generic height guarantee does not give the required certificate; a special source-dependent improvement remains possible. |
| [Eligible anchors and direct certificate](NEXT_SOURCE_STEP.md) | A weight violation at the retained threshold leaves at least one early anchor where the lattice theorem applies. Odd pairs satisfying a capped source congruence obey `B < 1672036692832000 H(r+2)`. | The direct-pair proof handles exact zero with the explicit cap `B<=S_q+8`; no guard at q+1 or future endpoint is inferred. |
| [Fixed odd source divisor](strategy/FIXED_ODD_SOURCE_DIVISOR.md) | All prescribed sources have an exact shared odd-modulus class, transported through a fixed word. At j>=2 its full-height-strip residue relaxation still has more than `L_j^2` representatives. | A disposition of this fixed-modulus capacity route only; narrow endpoint intervals and growing or combined moduli remain open. |

## Exact next source task

The sufficient source alternatives remain `W_(<=7)<=1500m` and
`W_(<=9)<=2100m`, with different charged classes. For cutoff nine, one
sufficient missing implication is that a heavy actual prefix in the
full retained endpoint failure case forces an eligible anchor and a
precision B admitting a coprime odd pair of height at most
`floor(B/[1672036692832000(r+2)])`. Such a pair would contradict the
proved arithmetic estimate.

The [next-step note](NEXT_SOURCE_STEP.md) gives the full quantifiers,
terminal-charge count, direct-pair derivation, and remaining gap.
Neither the number of rows nor the number of eligible anchors proves
that implication. The source residue and all dependence between its
prefixes must remain in any proposed argument.

## Proof and verification

The uniform claims have written ordinary proofs. The arithmetic checker
has **12,852** exact controls and the geometry checker **2,224**; these
**15,076 primary controls** check identities, constructive recovery,
boundary failures, parity loss and the manageable base. They do not
prove uniform claims by sampling. The root applicability and fixed
divisor notes use their ordinary derivations and separate proof reviews.

Run the aggregate from the repository root:

```sh
python research_directions/precision-constrained-lattice-2026-12-08/validate.py
```

The [review](REVIEW.md), [provenance](PROVENANCE.md), and
[aggregate receipt](validation.json) record independent review controls,
input bindings, preservation and exact limitations. The report integration
is separate from this mathematical component.

No nonbase full source is materialized. Frozen parent sources and
historical receipts remain unchanged. No historical-suite replay, Lean
replay, new external theorem, external peer review, source occupation
bound, universal coverage or Collatz proof is claimed.
