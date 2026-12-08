# Result-weight analysis and editorial consequences

Date: 8 December 2026.

## Assessment

The long-switch theorem is the principal new mathematical result of this
edition. It proves a uniform endpoint exclusion for an entire growing
family within the report's declared carry problem, with every remaining
completion allowed. This is a substantive advance beyond the earlier
finite controls, exact decoder, and proposed aggregate-loss inequality.
It deserves the abstract, the opening reading guide, and a self-contained
early technical chapter.

Its weight should be stated in relation to the active source-arithmetic
program. It does not make the older infinite certificate families or
formally checked soundness interfaces secondary mathematical facts, and
there is no useful single ordering in which it is the report's globally
strongest theorem. The precise description is **a new uniform endpoint
theorem that completes a structured part of the predeclared contract**.
The remaining actual-word coverage problem remains essential.

The new Part I immediately after the introduction is an appropriate
editorial decision, provided that it defines its source, clocks, formal
completion class, and endpoint band before relying on later foundations.
The existing foundations and certificate results should remain available
through a clear dependency route. The late reassessment should explain
the resulting change in the next research task, rather than continue to
announce the now-completed structured estimate as a future proposal.

This analysis is an internal mathematical and editorial assessment. It
does not claim external review, a new execution of the component tests,
or a new formal verification.

## 1. The exact advance that should lead the report

The retained data are not arbitrary. They include the progression
`r=4+2^54*j`, the original Mersenne target `N=2^L-1`, the normalized
source `z=(3^(L+2)+13)/128`, the actual prefix of sixteen valuations
with total 51, the odd horizon `n=floor(17L/8)`, the critical total
`s=U_n`, and the previously declared central band. The depth parameter
`k=9` defines that band; the exclusion does not fix a suffix.

Set `m=n-16`. After the retained prefix, allow `q` consecutive slots,
each independently chosen from `(1,2)` and `(2,1)`, and then allow
**every** remaining positive valuation word satisfying the fixed total
and every barrier. The theorem works on the domain
`1<=q<=floor((m-1)/2)`, so at least one trailing valuation remains.

The sharp offset maximum of this entire class is

\[
C_q=7\Lambda-\frac{20}{3}\Lambda(8/9)^q
     +\frac{\Gamma}{3}H_{\rm tail}.
\]

This maximum is attained formally by all `(2,1)` slots followed by the
upper barrier profile. Therefore the proof has optimized over the full
declared family, rather than inspected a selected candidate or assumed
an unproved completion bound. Formal attainment does not assert that
the maximizing word is actual from the prescribed source.

The explicit sufficient threshold is

\[
q_*(m)=\left\lceil
\frac{36341(m-1)+1545000}{108477}
\right\rceil.
\]

For `q>=q_*(m)` in the stated domain, the maximum lies strictly below
the lower edge of the real central band. The inequality excludes all
exact-source words in that class as a consequence. Any separately fixed
compatible suffix is already included as a subset; no additional suffix
enumeration is required.

The effective slope is approximately `0.3350111*m` slots, or
`0.6700222*m` individual odd positions. For every nonbase member of
the certified progression, this falls before the original three-quarter
cut. Thus the earlier aggregate-loss contract is proved on this entire
structured branch, with its source, target, horizon, total, band, and
guards retained.

The theorem does not require a bound on the number of runs, low factor
complexity, a finite prime support, or one fixed switch pattern. It
handles all `2^q` initial switch patterns at a length `q` growing with
the source parameter, together with their unrestricted trailing words.
That breadth is the main reason the result should not be presented as
another finite decoder experiment.

## 2. What changed in the proof status

| Object or claim | Status before the new endpoint result | Current status and appropriate weight |
| --- | --- | --- |
| Exact source congruence and terminal oddness | Established foundation | Remain the actualness criterion; not newly proved by the endpoint theorem. |
| Fixed-base three-bit decoder | Proved for a declared fixed family | Remains useful local arithmetic; decoding itself does not supply the new upper endpoint estimate. |
| Every fixed finite switch pattern occurs on a parameter cylinder | Proved, with density `4^(-q)` for the union at fixed `q` | Explains why a bounded forbidden-pattern argument fails; it does not contradict the growing-horizon endpoint theorem. |
| Maximum over a long initial pair language and every remaining completion | No corresponding whole-family endpoint exclusion established in the preceding contract | Now attained exactly and bounded uniformly below the central band at `q>=q_*`. This is the main new theorem. |
| Aggregate loss at the original declared cut | Unproved for arbitrary actual prefixes | Proved for prefixes remaining in the pair language long enough, with the separate base treatment retained; still open for the complement. |
| One-third asymptotic slot threshold | Not identified for this new formal maximum | Now sharp for this formal endpoint relaxation, with distinct upper-exclusion and lower-near-completion statements. The asymptotic statement gives no numerical cutoff for a chosen margin. |
| Few constant-switch runs on the actual residual source | Subject to the prior cumulative repetition estimate | The new note is an explicit source-dependent specialization with its preceding-prefix cost, not a new logarithmic-form theorem. |
| Near-target occupation and signed short returns | Missing aggregate bound was only a general target | New proved necessary conditions for a surviving endpoint, and hence explicit sufficient exclusion criteria if a contrary upper bound is found. The upper bound is not supplied. |
| Generic near-target occupation | Could not be inferred from the existing unit restrictions | A new actual counterfamily shows that distinctness and complete fixed-dictionary escape can coexist with dense visits at the same targets when the source is changed. It is not a residual-source counterexample. |
| Exhaustive coverage of all relevant actual words | Open | Still open: leaving the pair language is not descent, and no cover of all candidate words is established. |
| Actual coefficient crossing in the safe budget | Open | Still open uniformly. The established crossing-to-descent implication remains available. |
| All residual inputs descend, or universal Collatz coverage | Open | Neither follows from this structured endpoint exclusion. |

This status table is preferable to placing the result in a category that
combines a finite check with an exclusion of any one model. The new
exclusion is uniform in an unbounded parameter family, at a growing
horizon, over exponentially many initial patterns, and over all allowed
trailing words. Its limitation is the absence of an exhaustive actual
word cover, rather than a lack of uniform proof for its stated family.

## 3. Quantifiers that must remain visible

### All completions is a substantial part of the conclusion

The report should say that the **maximum over all remaining completions**
is below the band. Saying only that a switch family is incompatible can
hide the distinction from the earlier situation in which every valuation
outside the switches was fixed. The suffix-free maximum is precisely
the useful endpoint transfer the workplan demanded.

The word “formal” does not make this exclusion weaker for the actual
subclass: excluding a containing formal class excludes every actual word
inside it. It does matter when describing the attaining maximum and the
near-completion witnesses, which need not satisfy the full source filter.

### The prescribed source is retained without a new actual-membership law

The theorem preserves the prescribed source through its certified prefix
and contract data, including the bounds on the prefix coefficient. The
argument for the endpoint exclusion is a deterministic extremal estimate;
it does not prove a new law for the source's later binary digits or force
the actual continuation into the pair language.

Consequently, “uniform endpoint exclusion in the prescribed-source
contract” is accurate. An unqualified claim that the source's full
arithmetic now rules out every bad word is not. The theorem's actual
consequence is conditional: **if** an actual critical-total survivor ends
in the central band, it must leave this initial pair language before the
threshold. No unconditional deadline for leaving the language or for
descent is proved.

### Fixed-pattern density cannot be inserted at a moving horizon

For each fixed slot count, the earlier isometry gives exact parameter
cylinders and a relative natural density. Substituting the parameter's
own growing length into that density is not a pointwise exclusion
argument. The new theorem avoids that invalid substitution: it proves
an endpoint inequality uniformly under the full length, total, and
central-band hypotheses.

The two facts should appear together as compatible results. Every fixed
finite pattern can occur somewhere on the progression, while an actual
full survivor with the specified endpoint cannot retain the language
for the required growing number of slots.

### One third is the formal threshold, with a separate effective bound

For each fixed positive margin, counts above `(1/3+epsilon)*m` exclude
the entire formal family eventually. Below `(1/3-epsilon)*m`, every
pattern has a barrier-respecting formal near-completion above one common
admissible integer endpoint, at distance less than `Gamma/6<1/3`.

The lower statement does not prove exact endpoint equality, prescribed
source compatibility, or an actual survivor. It establishes sharpness
of this formal upper-endpoint relaxation. It does not show that stronger
arithmetic methods cannot exclude actual words at fewer slots.

The report must keep the effective all-length certificate `q_*` separate
from the qualitative, eventual one-third boundary. No explicit cutoff
for an arbitrary asymptotic margin is supplied by the latter proof.

### The base case has two distinct kinds of finite evidence

At `r=4`, the actual trajectory fails a barrier at odd index 216 before
the original cut. Independently, the new extremal calculation excludes
eligible odd central endpoints from 123 slots, although the real band
bottom is not yet excluded at that count. The whole real band is excluded
from 124 slots, and the conservative uniform formula gives 125.

These conclusions should not be combined into a single rounded cutoff.
The integer-spacing comparison at 123 and actual infeasibility at 216
have different objects and proofs.

## 4. Recommended report hierarchy and reader route

The new opening Part I should establish the main result and its scope
before the lengthy historical development. A reader should be able to
learn, in that opening route:

1. Which original source and target are retained, and which clock counts
   odd transitions rather than individual shortcut steps.
2. What the central-band candidate problem is, and what “formal” versus
   “actual” means in its completion class.
3. The attained maximum and the explicit `q_*` exclusion theorem.
4. Why all patterns and all trailing words are covered, and why the
   original cut is respected.
5. What the formal one-third boundary says, followed immediately by the
   actual-membership and remaining-coverage gap.

The reader route can then branch according to purpose. A reader checking
the arithmetic should proceed to the affine source test, the residual
checkpoint and barriers, and the sharp extrema and rotation bounds. A
reader assessing the global strategy should proceed to the revised
remaining-coverage section, then to the certificate and safe-crossing
interfaces. Supporting unit, repetition, approximation, and occupation
results remain valuable as constraints and alternative routes; they
should not obscure the new endpoint theorem by receiving equal headline
weight in an undifferentiated inventory.

The abstract should lead with the uniform family exclusion and summarize
the attained maximum, growing threshold, and all-completions scope in
its first two paragraphs. It should state the remaining actual-word
coverage obligation near that claim. Historical foundations and other
programs can follow, with the broad Collatz status stated clearly.

A title or subtitle mentioning uniform switch or endpoint exclusion is
justified. “Principal new result of this edition” is a safer and more
informative description than “strongest theorem” without qualification.
The original project theme of guarded reduction certificates and rational
coverage should remain recognizable.

## 5. Concrete changes needed in the earlier framing

| Existing report location | Consequence of the new result |
| --- | --- |
| Cover, metadata, abstract | Name the new endpoint advance prominently and identify the updated edition; the literature/reassessment integration is no longer the main new contribution. |
| Introduction's three-direction table | Add the proved structured endpoint exclusion to actual parity/source arithmetic, while keeping arbitrary-word coverage as the missing implication. |
| Introduction's reading guide | Route readers to the new opening result and its dependencies; do not send them first through hundreds of pages before encountering it. |
| Late reassessment's inventory | Add the attained all-completions maximum and uniform growing-family exclusion as positive results, distinct from necessary conditions and model obstructions. |
| Reassessment's success hierarchy | Separate finite evidence from a uniform growing-family endpoint theorem, and both from complete actual critical-band exclusion and residual descent. |
| Reassessment's aggregate contract | Replace the blanket statement that the strict lower bound is wholly missing with its current split: proved for the long pair-prefix family, open for arbitrary actual continuations. |
| Restricted decoder discussion | Preserve the earlier theorem and warnings, then point to the new maximum-based endpoint argument that resolves the long structured branch without relying on decoding alone. |
| `source_selection_next.tex` | Replace the instruction to formulate the now-proved candidate with the remaining task: handle words leaving the language early, or construct an exhaustive cover with valid endpoint bounds. Retain other carries, deficient totals, and parameters. |
| Reassessment's final status | A blanket “no uniform carry-exclusion theorem is claimed” is now an understatement. State the exact family exclusion and the open full-source crossing problem separately. |
| Report README and continuation | Update the current edition and reader route; archive prior metadata honestly and avoid carrying old page numbers into the new build. |

The original first-pass assessments and historical component sources
should remain frozen. The current report may explain how later proofs
change their recommendations, without retroactively changing what those
assessments had established.

## 6. Remaining next theorem

The next endpoint task is no longer simply to find some growing family
for which the aggregate estimate has a transfer. That has been done.
The primary new gap is to control the complementary actual words that
exit the pair language earlier, or to prove a family cover that includes
them while retaining quantitative endpoint exclusion.

The occupation and signed-return conditions give one concrete route for
that complement: a source-dependent upper bound violating their required
counts would force aggregate loss. Their necessary counts alone do not
provide the upper bound. The generic counterfamily explains why replacing
the prescribed source by only actualness, distinctness, target height,
and finite-dictionary escape is insufficient.

Even a complete critical-total central-band result would still require
the remaining carries, deficient totals, and residual parameters before
the fixed-horizon residual theorem follows. The broader safe-budget
crossing target remains a separate strategic option. Descent throughout
the residual family would still not establish universal reduction
coverage without the additional coverage or closure argument.

## 7. Review of the integrated report

The revised front matter and introduction give the result appropriate
prominence. They identify it as the principal new result of this edition,
state the growing threshold and all-completions quantifier, and keep the
remaining actual-word coverage problem near the headline. The abstract
separates the hypotheses for long-prefix complexity from those for
central-band occupation. The staged plan now records the structured
milestone as achieved while retaining its unrestricted benchmark.

The new opening chapter, `sections/growing_switch_exclusion.tex`, has
been independently read in full against the frozen component proofs.
Its self-contained setup defines the original target, normalized source,
shortcut and odd-transition clocks, complete source filter, barriers,
critical total, and central band before the new argument. The following
are the substantive review conclusions.

| Point checked | Assessment |
| --- | --- |
| Maximum over the family | The coefficient normalization and ordered-numerator calculation give the stated attained maximum. The proof maximizes every pattern position and every free trailing position, rather than only a selected completion. |
| Nonempty trailing word | The domain retains at least one trailing valuation. This is exactly what supplies the boundary contribution `Lambda*rho/3`; a separately fixed suffix only restricts the optimized class. |
| Strict effective threshold | The disjoint-interval rotation estimate reaches at least 20, while the normalized required quantity is strictly below 20. Thus the ceiling introduces no unproved equality case. The range and original-cut comparisons are correctly separated from the base exception. |
| Formal one-third boundary | The uniform rotation proof controls all phases and all sublengths. The lower statement brackets a common eligible integer for every pattern, then uses positive unit coordinate decreases of size less than `Gamma/6`. It asserts near-completion, not source-compatible equality or an actual counterexample. |
| Source pattern and run statements | Fixed-length parameter cylinders are not substituted at a growing length. The constant-run estimate retains tail time 52, its initial factor 55, and the prior theorem's cumulative prefix cost. Its role as a specialization is stated. |
| Occupation and signed returns | The selected visits retain their original-target transfer to `[N,17N)`. Short gaps use the exact 52-comparison separation; the 243 bound applies to short returns inside a whole constant-sign run. The chapter identifies these as coefficient signs and visit counts. |
| Direct source precision | `T_i=S_i-51` makes `54+T_i+w=S_i+w+3`, so the stated moduli for `j` and `r` agree. This is a complete-word cylinder cost, not a universal lower bound on symbolic proof methods. |
| Generic occupation obstruction | The construction preserves the same numerical target but explicitly varies the source. The exponential cylinder count, polynomial smoothness exclusion, and distinctness argument establish the claimed counterfamily without purporting to retain the residual prefix, later cut, critical total, or terminal band. |
| Global implications | The chapter concludes with the complementary family and coverage task. It does not turn language exit into descent, necessary return counts into an upper bound, or the endpoint theorem into uniform residual crossing. |

One small-count proof-chain issue in the signed-return subsection was
corrected during integration: nonnegativity must be combined with the
raw lower bound before comparing it with the nonnegative integer
`g_*(m)`. The corrected `max(0, ...)` preserves the stated theorem.
The opening contract now also retains the inherited band-feasibility
conditions `m>=7k+1`, `u-m>=4k`, `W>0`, and the original initial
guard explicitly, with elementary checks throughout the source class.
No old fixed-suffix saturation budget is imported as an assumption of
the new all-completions maximum.

No substantive mathematical overstatement or missing actual-coverage
premise was found in the integrated chapter. This review examined the
proof text and its arithmetic normalization; it did not rerun the frozen
research suites, compile the report, or claim a new Lean verification.

## Sources examined

This assessment read the current `main.tex`, `sections/introduction.tex`,
`sections/critical_reassessment.tex`, `sections/source_selection_next.tex`,
`sections/subsequent_plan.tex`, `sections/growing_switch_exclusion.tex`,
the report README, and the new component's README and proof notes, with
particular attention to:

- `research_directions/occupation-and-switch-extensions-2026-12-08/LONG_SWITCH_EXCLUSION.md`;
- `research_directions/source-contract-tests-2026-12-08/AGGREGATE_LOSS_CALIBRATION.md`;
- `research_directions/source-contract-tests-2026-12-08/FINITE_DECODER_OBSTRUCTION.md`;
- the new growing-switch-complexity, return, and generic-occupation notes.

The analysis concerns mathematical significance, quantifiers, and
expository emphasis. It does not alter those frozen research components.
