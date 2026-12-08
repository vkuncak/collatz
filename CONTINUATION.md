# Current continuation checkpoint

Recovery date: 8 December 2026.

## Related-work review: 8 December 2026

The user requested that the real/complex interpolation discussion be
recorded in related work and asked for examination of Bernstein (1994),
Bernstein-Lagarias (1996), and Lagarias (1985, 1990). The resulting
[review and independent comparisons](research_directions/related-work-dyadic-holomorphic-2026-12-08/README.md)
have a [prepared report integration note](research_report/RELATED_WORK_NOTES.md).

The principal source-specific comparison is that any first coefficient
crossing for `N_r=2^L-1` occurs after `L+6`, so `N_r<2^k`: it is exactly
the least parity-cylinder representative left potentially exceptional by
Lagarias's Theorem E, when that theorem's additional `k>=k_0` applies.
The review preserves the inverse-series rationality direction, the
1994/1996 clock distinction, the rational-cycle source congruence, and the
extra terminal oddness bit. None of these comparisons supplies the missing
terminal carry exclusion or recovers the late proof claims below.

The real/complex interpolation discussion is preserved in the review.
A separately proposed [complex-plane explorer](https://github.com/vkuncak/collatz/blob/18938a3122345f6ff31ffd01f0bef65365ba19bd/complex-explorer/README.md)
provides a numerical companion; the review does not depend on its plotted
classifications for any mathematical claim.

This round preserves the frozen report/PDF and historical source hashes.
See its [verification record](research_directions/related-work-dyadic-holomorphic-2026-12-08/VERIFICATION.md)
for what was actually checked. The underlying approximation research
objective and unrecovered claims remain as stated below.

## Read first

The established baseline is `main` at
`b8b503f677b09b732b8782438d9797366065ca09`, after merged
[PR #21](https://github.com/vkuncak/collatz/pull/21) and
[PR #22](https://github.com/vkuncak/collatz/pull/22).
The current report is [research_report/collatz_ordinal_report.pdf](research_report/collatz_ordinal_report.pdf),
305 pages, dated 7 December 2026. Its frozen research-source snapshot is
`cf3019338266c720037660da2b5e70965ac04706`; this snapshot differs from the later
report-packaging and merge commits.

The user supplied a PDF after the previous conversation reached its length
limit. It is byte-for-byte identical to the report already in the repository.
The user also supplied later progress notes. These describe stronger results
whose statements and proofs were not found in the supplied PDF or the fetched
repository sources during this recovery.

Read the [recovery record](research_directions/session-recovery-2026-12-08/RECOVERY.md)
and the [verbatim supplied notes](research_directions/session-recovery-2026-12-08/progress-notes.md).
The latter are research leads with missing proof material, not additions to
the report's established theorem set.

## Latest requested research direction

Focus on the first source-dependent approximation target, explore multiple
angles, and reconcile the outcomes. Its precise starting point is report
Section 32.11, equation (32.9), on pages 192--193:

\[
2^{6+b+E_i}C_i
=2^{6+b}P_i+(3^{L+2}+c_r)D_i,
\qquad L=2\cdot3^r+1.
\]

Here `z=(3^(L+2)+c_r)/2^(6+b)` is the prescribed normalized residual source,
`P_i/D_i` is the reduced chronological completion, and
`2^E_i C_i=P_i+zD_i` is the intrinsic source account. Preserve the original
target `N=2^L-1` separately from `z`. Eliminating `z` between two accounts
only recovers an existing determinant identity; it is not a second saving.

Primary entry points:

1. [Approximation changes and reset control](research_directions/approximation-height-diagnostics/APPROXIMATION_CHANGES.md)
   and report Section 30, pages 176--178.
2. [Finite-center escape](research_directions/phase-dictionary-units/FINITE_CENTER_ESCAPE.md)
   and report Section 29, especially Section 29.5, page 176.
3. [Interior block/source precision](research_directions/interior-block-phase-defects/INTERIOR_BLOCKS.md)
   and report Section 31, pages 178--181.
4. [Next source-selection task](research_report/sections/source_selection_next.tex)
   and report Section 32.11.

## What is established and what remains to recover

- The reduced determinant and source-cofactor accounts in Proposition 30.1
  are proved in the report and component source.
- Proposition 30.2 gives a generic actual prefix with one nonzero reset and
  two freely varying parameters. It expressly does not give a residual-source
  family or the later claimed construction with two separated resets.
- Section 29.5 gives a qualitative escape consequence for a sufficiently large
  surviving residual objective prefix: at least one checkpoint is simultaneously
  uncovered for every center in the fixed dictionary over a fixed finite prime
  set. Its cutoff is explicitly ineffective.
- The supplied late notes announce an explicit `r>=30` result at every guarded
  checkpoint for each of four centers, a variable-prime support-weight bound,
  and compatible residual two-reset constructions. Their complete statements,
  horizons, constants, constructions, and proofs are missing from the recovered
  sources. Do not use them as premises until recovered or independently proved.

## Next concrete steps

1. Reconstruct or recover the exact source-specific logarithmic-form estimate.
   Specify its nonzero form, height/exponent costs, quantitative input,
   checkpoint range, and all guards before attempting to certify the announced
   cutoff `r=30`. A cofactor lower bound alone does not exclude powers of 19.
2. Reconstruct or recover the claimed residual construction with two separated
   resets. Verify actual valuations and all original-target guards, and charge
   overlapping precision conditions on the same source bits correctly.
3. Define the announced support weight and reconcile its full cost with that
   construction. Record which of the late claims survive independent review.
4. Use any resulting restriction at the moving objective
   `n=floor(17L/8)` and the exact terminal carry/middle-numerator condition.
   An approximation restriction without a new carry exclusion remains a
   restriction, not a proof of residual descent.

The report's established finite-horizon guard equivalence uses `r>=4` and
`n<=3L-2`, together with complete actualness and the original-target barriers.
Do not silently assign this range to the unrecorded late theorem.
Uniform residual descent and universal Collatz convergence remain open.

## Complex-plane explorer: 8 December 2026

The standalone [complex explorer](complex-explorer/index.html) compares the
cosine extension and the specified critical-integer extension. Download
and open the HTML locally. Its [README](complex-explorer/README.md) describes
zooming, panning, orbit inspection, and editing `EXPLORER_CONFIG` near the
start of the script. No server or package installation is required.

The [validation record](complex-explorer/VALIDATION.md) records numerical
formula comparisons, shared worker/inspector computation, configuration
propagation, and interaction-harness checks. A browser layout preview was
unavailable. The plotted classes are finite numerical observations;
threshold crossings are not proofs of escape. This companion does not
change the research objective, frozen report, or missing proof obligations.

## Session and repository operations

This recovery adds documentation and preserves the supplied notes. It does
not change the report, its PDF, mathematical implementations, or frozen proofs.
The associated recovery branch is `docs/recover-session-handoff-2026-12-08`.
See the recovery receipt for verification that was actually run.

Read/write repository authorization was available in the recovery session.
No credential is stored in this checkpoint. Later sessions must use their
available authorized connection; historical credential or schedule claims
in older status files are not evidence of current operational state.

Follow [AGENTS.md](AGENTS.md): keep the complete research record in the
repository and use concise chat updates with commit/PR links after recording it.
