# Independent review: uniform orbit sparsity and integer-code separation

Reviewed 2026-12-07 by the source-arithmetic assistant component.
Files reviewed in full:

- `UNIFORM_ORBIT_SPARSITY.md`
- `INTEGER_CODE_GAP_RECONSTRUCTION.md`

This is internal mathematical cross-review, not external peer review or
formal verification. No repository or reviewed source files were edited.

## Verdict

Both reconstructions pass. No substantive correction is required. The
proofs supply the uniform orbit-set bound needed by the integer-code
argument directly, without assuming the unreviewed external synchronization
or canonical-trace results. Their attribution and forward-orbit limitations
are accurate.

## Uniform orbit sparsity

### Synchronous multiplicity

On a nonrepeating orbit, `C^k` is injective on the distinct orbit values.
On an eventually periodic orbit, a preperiodic target has at most one
preperiodic antecedent at distance `k`. A cycle target can receive only
the last `k` preperiodic values, plus one value on the cycle. Thus the
uniform multiplicity `k+1` is valid, including arbitrary preperiod and
cycle lengths. Restriction to a subset cannot enlarge a fiber.

### Uniformity in the translated interval

For a fixed odd count `j`, all length-`k` words have slope `3^j/2^k`.
The offset bound `(3/2)^j-1` follows term by term from the number of
divisions remaining after each odd input. Consequently all endpoints
from `[b,b+M)` lie in a common interval of the claimed length,
independently of `b`. The count of possible integer endpoints is bounded
by that length plus one; the stated expression includes that extra one.

### Counting and constant

With `k=floor(log_2 M)` and `t=floor(3k/5)`, summing the two geometric
series gives the stated `6(k+1)3^t` upper bound. The high-odd-count
estimate uses only the exact parity-cylinder bijection and the binomial
theorem. The factor three for representatives of one residue class is
conservative and valid.

The values

    alpha=3^(3/5), beta^5=3125/108, tau=2^(39/40)

are correct. I independently checked the exact integer comparisons
`3^24<2^39` and `3125^8<2^39*108^8`. The absorption
`(k+1)r^k<=sum_(j=0)^k r^j<=1/(1-r)` for `r=alpha/tau`
proves the explicit constant

    C0=6/(1-alpha/tau)+3

for every `M>=1`, including `k=0`; no omitted asymptotic cutoff remains.

### Reciprocal correction and cycles

Dyadic shells of length `2^j N` give exactly

    K0=C0/[3(1-2^(-1/40))]

in the reciprocal logarithmic tail. The subsequent product inequality
retains distinct odd inputs and therefore does not incorrectly count
repeated cycle visits only once. The coefficient threshold has the
correct sign. For a censored rational restart, the first endpoint
condition yields `3*zeta>=2N-1`; its separate first correction is
therefore bounded by `1/(2N-1)`, as stated.

The observation that the old `m/(3N)` bound is sharper at the present
linear-in-`L` residual horizon is correct and prevents overstating the
new horizon-independent estimate.

## Integer-code gap

### Exact inverse states

The order of affine composition is correctly declared as outer order.
The ternary tail makes `(a-R_j)/A_j` 3-adically integral, while its
ordinary denominator divides `3^j`; hence it is an integer. The inverse
recurrence then gives positivity, oddness, and the exact forward
valuation. The shifted infinite ternary tail additionally proves that
every inverse state is a unit, including the root. Thus a positive odd
multiple of three cannot satisfy the code hypothesis.

The real inequality `0<R_j<a` and the product

    (a-R_j)/a=product_(i=1)^j (1+1/(3x_i))^(-1)

follow directly. No real convergence assumption has been inserted
before proving it.

### Nonperiodic roots

A repetition among inverse states would place the root itself on a
cycle, not merely in a basin of attraction. Thus for a nonperiodic root
the states are distinct. Each finite inverse prefix lies in the forward
orbit of its last state, so the common constant `B=K0` applies at every
depth. This proves the uniform gap `exp(-B)` without asserting that the
entire infinite inverse sequence is one forward orbit.

### Periodic roots

Following the inverse cycle forever drives the real residual to zero
by its strict circuit product, and drives the ternary residual to zero
by its valuation `j`. If the path leaves the cycle, it cannot return to
that cycle, enter another cycle, or repeat a later inverse state. The
finite initial logarithmic sum plus the uniform post-exit bound proves
a positive gap for each such code. The lack of a uniform gap over all
exit codes is therefore correctly distinguished from the nonperiodic
theorem, and the argument does not exclude additional cycles.

One optional exposition addition completes the existence assertion in
the final periodic-root paragraph: every positive odd unit `x` has
arbitrarily large odd-unit inverse predecessors. Choose a sufficiently
large exponent with `2^e*x` congruent to `4` or `7` modulo nine. After
any prescribed number of cycle traversals one can exit and continue
indefinitely using these predecessors. The remaining gap is at most
the residual after the prescribed traversals, which tends to zero.
The author was notified; the main theorem and conditional exit proof
already contain no error.

## Actual-forward boundary

The `5 -> 1` example has chronological valuations `(4,2,2,...)` and
outer-code value `1/4`, so it correctly separates the two interpretations.
Reversing a finite actual segment changes the inverse root to its
terminal value. Neither the uniform code gap nor sparsity alone forces
the actual division total to cross its original-target threshold.


## TeX transcription pass

The current integration fragments `orbit_code_separation.tex`
and `../../research_report/sections/orbit_sparsity_proof.tex` were read in full on
2026-12-07. Their statements, constants, reference types, and proofs
preserve the reviewed mathematical content. The periodic-exit existence
explanation is now included. No substantive transcription error was found.

The new García–Tal attribution is expressly background for the sparsity
phenomenon, while the appendix states that its proof does not import the
external Heppner input. The primary citation was verified separately by
the parent; this pass checks the scope of the resulting exposition, not
an independent re-audit of that paper.

One optional clarity edit was sent to the author: “m odd inputs, all
distinct” is more explicit than “m distinct odd inputs” in the hypothesis
of the forward correction product. The adjacent warning against counting
repeated visits only once already gives the correct intended assumption.
