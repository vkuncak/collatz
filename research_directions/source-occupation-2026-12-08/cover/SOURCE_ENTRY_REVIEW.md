# Independent internal review of the source-entry component

Date: 8 December 2026. Reviewer: the cover-geometry research subagent,
separate from the source-arithmetic author. This is an internal assistant
review, not external peer review, formal verification, or a new audit of
Yu's published theorem.

## Reviewed files and binding

The following files under `../source/` were read in full:

| File | SHA-256 |
| --- | --- |
| `SOURCE_TIME_AND_SHALLOW_ENTRY.md` | `ff2943015985104462d05304154d0ffaaf43d6e622f1cdc0a770ef1d1b937667` |
| `report_fragment.tex` | `8b9a4617022d9ed7f8f80dd8857c27c23a67c62c809c4e52d1f43515c905db43` |
| `verify_source_entry.py` | `297e85561c1e27bc8f381eac3a020abc7443792ae9e5f1c0e0044a200783c1a8` |
| `validation.json` | `730e763328bac96478def74cd6192d54883cc753351d4f5999c3dd51cf022cf3` |

The chat provenance was also read. The source receipt records **49,006**
passing exact assertions and seven source bindings. I independently
recomputed those seven hashes and found them current. I did not rerun
the suite or count its assertions a second time.

## Mathematical findings

The proof and report transcription pass the following checks:

- The shortcut clock starts at `H_r=2z`; the first halving is included.
  The odd checkpoint clock is `1+S_i`, and the following even run starts
  at `S_i+2`. Thus the imported inequality becomes exactly
  `V_(i+1)+4<C V_i(r+1+ln V_i)` with `V_i=S_i+3`. The case of valuation
  one is handled separately instead of applying a theorem to an empty run.
- The integer logarithmic envelope uses a strict integer upper bound and
  subtracts five. Monotonicity of the moving height and the elementary
  `ln 2<7/10` certificate justify that rounding.
- The new shallow-free proof is an induction on the actual trajectory,
  without assuming its future barriers. The threshold
  `A_r=3^r+21` follows correctly from `kappa>3/2` at every index at least
  seventeen. The logarithmic window and its all-integer lower bound have
  the stated exponent budget and retain the distinction between a lower
  bound on first-entry time and an assertion of entry at the next index.
- The early window lies below the retained horizon; fixed-prefix and
  newly proved barriers give the original-target guards. Intermediate
  shortcut states cannot be smaller than both adjacent odd endpoints.
- The immediate slack-one valuation, its `+58` clock constant, the
  comparison at `r=42`, its exponential propagation, and the sole base
  replay are consistent. Every nonbase certified parameter falls in the
  proved exclusion range.
- The asymptotic window is `o(m)` and is not described as a central-band
  exclusion. The late-time redundancy threshold and bounded-valuation
  controls correctly concern only the imported scalar necessary inequality.
  Delayed formal continuations retain their separate source-congruence gap.

## Code and evidence scope

The arbitrary odd-source cylinders in the driver test clocks and terminal
oddness; they do not assert the source-sensitive Yu estimate for substitute
sources. The finite logarithmic checks use outward rational enclosures,
and the adjacent power comparisons certify the stated integer floors.
The only actual prescribed-source replay is the base member's seventeen
valuations. The receipt makes no nonbase full-trajectory, external-input
verification, or Lean replay claim.

**Verdict:** no mathematical, transcription, clock, or evidence-scope issue
was found in the bound files.
