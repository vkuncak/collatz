# Independent review of the root source-conditioned extrema argument

Date: 2026-12-07. Reviewer: carry_precision.

**Result: PASS. No correction requested.**

Read-only scope:

- collatz-residual-carry-reconciliation/research_directions/residual-carry-reconciliation/SOURCE_CONDITIONED_EXTREMA.md
- The companion verify_source_conditioned_extrema.py

No root files were edited or executed in a mode that writes a receipt.

## Censored source-cylinder feasibility

The prefix convention \(S_p<h\le S_{p+1}\), with \(1\le h\le s\), is the
correct censored source cylinder. The three displayed conditions

\[
 s\le U_n,\qquad h+n-p-1\le s,\qquad h\le U_{p+1}
\]

are necessary and sufficient, assuming the fixed prefix satisfies its
barriers. The censor condition \(h\le U_{p+1}\) is essential; it cannot be
deduced from the terminal conditions alone.

For the lower completion, \(S_i=h+i-p-1\) follows from positivity after
the censored next position. The increments of \(U_i\) are at least one,
so the censor condition places this entire lower sequence under its
barriers. The total condition leaves a positive last part.

For the upper completion, both \(U_i\) and \(s-n+i\) increase by at least
one. Their minimum does as well. Both first unknown upper bounds are at
least \(h\), by the two corresponding feasibility conditions. The terminal
minimum is \(s\), because \(s\le U_n\). Thus the two extrema really are
attained by positive compositions in the specified partial source class.

The boundary case \(p=n-1\) is handled correctly: there are no unknown
interior coordinates or variable summands, although the final total still
has to satisfy the censor and terminal barrier.

## Lower rotation estimate

The twelve summands have distinct breakpoints modulo one. At each
breakpoint precisely one term jumps from the left limit \(1/2\) to one,
so the infimum is the minimum of the breakpoint values minus \(1/2\).
There is no endpoint-continuity assumption hidden here.

The previously checked floor-pair identity makes the breakpoint values
strictly increasing in the stated indexing. Consequently their smallest
value is

\[
 W_0=\frac{1568693}{177147},\qquad
 \inf\sum_{j=0}^{11}f(x+j\log_2 3)
 =W_0-\frac12=\frac{2960239}{354294}>8.
\]

The note correctly uses a weak lower bound even though this infimum is
not attained.

## Width with thirteen remaining odd steps

At \(s=U_n\), positivity of the barrier increments gives
\(U_n-U_{p+j}\ge n-p-j\), so the terminal feasibility line does not
truncate the upper barrier. Substituting the relative minimum positions
\(j\), and maximum positions \(U_{p+j}-S_p\), gives precisely the two
tail-offset formulas in the note.

The fixed prefix contribution is common to both endpoints and cancels
from their width. Writing \(m=n-p\) and
\(\Lambda=\Gamma_n/\Gamma_p\), actual prefix survival gives
\(\Gamma_p>1\), hence \(0<\Lambda<\Gamma_n\). At \(m\ge13\), twelve
positive rotation terms are available. Dropping the final positive term
and using the strict inequality for \(\Lambda\) gives

\[
 W>\frac{\Gamma_n}{3}
       \left(\frac{2960239}{354294}-2\right)
  >\frac{2251651}{1062882}>2.
\]

All strict margins and factors of three are correct. The original target
is retained: the lower endpoint exceeds \(\lambda z>\Gamma_nN>N\).
Any odd integer found in the interval therefore corresponds to a
nonnegative carry relative to the prescribed \(Y_*\).

## Scope and controls

The conclusion concerns the interval hull, not the discrete set of
attainable offsets, and not an actual source-compatible completion.
The note preserves this distinction throughout. Thirteen is not stated
as an actual stopping-time bound. The twelve-step phase example is
explicitly formal and does not purport to be an actual residual survivor.

The control driver enumerates the complete small censored classes and
checks both directions of the source-position equivalence. It includes
empty classes, the censor feasibility condition, and the degenerate
fixed-offset cases. The rational phase and left-limit calculations match
the written proof. Its finite scope is stated correctly.

The result combines consistently with the parameter branch's
small-step interpolation: interval nonemptiness can coexist with very
near formal completions while the exact required middle numerator
remains outside the actual source-compatible offset set.

## Addendum: fourteen steps after an arbitrary censored cylinder

The added censored-cylinder corollary also passes. At \(s=U_n\), the
subclass with \(S_{p+1}=U_{p+1}\) is nonempty: censor feasibility gives
\(h\le U_{p+1}\), and the barrier increments give
\(U_n-U_{p+1}\ge n-p-1\). The enlarged fixed formal prefix obeys every
barrier and has \(\Gamma_{p+1}>1\).

When \(n-p\ge14\), at least thirteen odd steps remain. The preceding
width calculation depends on the fixed positions and coefficient
inequality, not integrality of the new checkpoint. It therefore applies
to this formal subclass, whose interval hull is contained in that of
the original partial-source class.

For clarity, no extra digits of the prescribed actual source are
assumed. The subclass selects a formal extension of the given cylinder;
the proof does not assert that the actual source follows that extension.
This distinction was sent to the parent as an optional wording
clarification, not a mathematical defect.
