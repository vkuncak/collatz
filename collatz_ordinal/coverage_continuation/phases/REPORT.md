# Bounded maximal-phase certificates with a retained original target

Date: 6 December 2026. This component implements the first concrete
coverage-continuation item. It changes none of the earlier arithmetic,
selectors, reports, or verification records.

## Outcome and exact scope

The new synthesizer admits **arbitrary full maximal odd/even phases**,
including `1100`, under a supplied finite phase budget. Every valid call
returns an independently checked first-descent certificate or an explicit
budget-exhaustion gap. The target is always the original starting value.
If a crossing occurs partway through an even run, the executed path ends
at its first crossing, but its guard retains the whole maximal phase,
including the final odd endpoint bit.

For the two reset controls `j=38` and `j=550`, budget five explicitly
admits the formerly obstructing `1100` phase and returns a gap above the
original target. For `j=38`, budget 122 gives a gap after 737 shortcut
steps; budget 123 proves first descent at shortcut step 745. Admitting
the phase removes that language restriction; it does not supply a
universal successful budget.

The mathematical results below establish soundness, exact completeness
relative to any fixed finite number of phases, and an explicit finite
word-length bound. These are paper proofs with exact executable checks,
not new Lean declarations. This is a new, deliberately small certificate
schema; no compatibility with the earlier production serialization or
complete implementation-refinement theorem is asserted.

## 1. Interface and implementation independence

From the repository root:

```python
from collatz_ordinal.coverage_continuation.phases.phase_certificates import synthesize

certificate = synthesize(27, 3)
assert certificate["status"] == "gap"
assert certificate["target"] == 27
assert certificate["endpoint"] == 91
```

The API requires genuine integers `start >= 2` and `phase_budget >= 0`.
It rejects invalid arguments. For valid arguments, `synthesize(N,P)`
builds a certificate and calls the separate elementary verifier before
returning it. A zero budget yields the empty path and an explicit gap.

The top-level schema is `retained-maximal-phases-v1`. Its important fields
are:

| Field | Exact meaning |
|---|---|
| `start`, `target` | Both equal the represented original input `N`. |
| `phase_budget` | Maximum number of full maximal phases inspected. |
| `status`, `gap_reason` | `descent` with no gap reason, or `gap` with `phase_budget_exhausted`. |
| `phases` | Full phase data, the consumed prefix, and both local and original-input guards. |
| `affine = {A,B,k}` | The consumed path maps `n` to `(A*n+B)/2^k`. |
| `guard = {residue,bits}` | Original inputs are congruent to `residue` modulo `2^bits`; the residue is normalized. |
| `rho`, `z` | Exact fractions `{num,den}`, equal to `2^k/A` and `B/A`. |
| `endpoint`, `consumed_steps` | Represented-input endpoint and exact consumed shortcut count. |

Every phase records its actual input, odd-run length, full even-run
length, consumed even-run length, peak, full endpoint, consumed endpoint,
full and used affine maps, full local guard, and its pullback to the
original input. There is no mutable per-phase target.

`phase_certificates.py` uses valuations, closed phase formulas, modular
inverses, and exact integer clipping. `verify_phases.py` imports no
synthesizer or production component. It recomputes each full phase by
literal shortcut steps, detects the first target crossing elementarily,
and updates affine coefficients one parity bit at a time. It checks
guards through actual residues and congruences without modular inversion.
Neither file imports earlier repository arithmetic; the mathematical
identities are the same elementary ones used in the earlier phase work.

## 2. Exact maximal phases and their full guards

Use the shortcut map

\[
C(x)=\begin{cases}x/2,&x\text{ even},\\(3x+1)/2,&x\text{ odd}.\end{cases}
\]

For an odd phase input `x`, set `h=v_2(x+1)` and write
`x+1=2^h a` with `a` odd. The maximal odd run has exactly `h` steps:

\[
u=C^h(x)=3^h a-1
 =\frac{3^h x+3^h-2^h}{2^h}.
\]

Its endpoint `u` is positive and even. Put `e=v_2(u)>=1`. The maximal
even run has exactly `e` steps, ending at the positive odd integer
`v=u/2^e`. If the original input is even, permit an initial even-only
phase: `h=0`, `u=x`, and `e=v_2(x)`. Every later full-phase endpoint is
odd. Thus each phase has word `1^h 0^e`, with `h>=1` except for that
possible initial even-only phase, and always `e>=1`.

Write

\[
a_h=3^h,\qquad b_h=3^h-2^h,\qquad d=2^{h+e}.
\]

The full phase map is `(a_h x+b_h)/d`. The **full maximality guard**
specifies not only the `h+e` executed parities but also the odd parity
of the endpoint. It is the unique residue

\[
r\equiv(d-b_h)a_h^{-1}\pmod{2d},\qquad 0\le r<2d.
\tag{1}
\]

Indeed `(a_h r+b_h)/d` is an odd integer exactly when its numerator is
`d` modulo `2d`. The standard finite parity-cylinder induction gives a
unique residue for each finite word: the odd multiplier is invertible
modulo every power of two. Here that word is `1^h 0^e 1`. Since `e>=1`,
its first zero makes the odd run maximal; its last one makes the even run
maximal. The last bit is a guard, not an additional executed step.

This explains why the guard must have `h+e+1` bits even if the consumed
prefix ends much earlier.

## 3. Pullback, composition, and least clipping

Suppose the already consumed prefix is

\[
F(n)=\frac{An+B}{2^k},\qquad A\text{ odd}.
\]

Pulling a local guard `x = r (mod 2^g)` back through this prefix gives
the original-input guard

\[
R\equiv (2^k r-B)A^{-1}\pmod{2^{k+g}}.
\tag{2}
\]

The verifier checks the equivalent congruence directly. Successive
pulled guards nest: their bit lengths increase, and each is the residue
of the actual original input at that length. Retaining the last pulled
guard therefore retains all preceding guards. For a clipped final phase,
`g` still means the **full** `h+e+1`, not the consumed `h+t`.

Within a phase beginning at `x>=N>=2`, every odd step strictly increases.
The even part decreases. Consequently a crossing below `N` occurs in
that phase exactly when `v<N`. When it occurs, its first even index is

\[
t=\operatorname{bitlength}\left(\left\lfloor u/N\right\rfloor\right),
\qquad 1\le t\le e.
\tag{3}
\]

To check the formula, put `q=floor(u/N)>=1`. If `t=bitlength(q)`, then
`2^(t-1)<=q<2^t`, so

\[
u/2^{t-1}\ge N,\qquad u/2^t<N.
\]

If `v>=N`, consume all `e` even steps. Otherwise consume only `t` and
stop immediately. The used affine map has the same numerator
`a_h x+b_h` and denominator `2^(h+t)`. Concatenating it with the prefix
updates

\[
A'=a_hA,\qquad B'=a_hB+b_h2^k,\qquad k'=k+h+t.
\tag{4}
\]

Equivalently, with `rho=2^k/A`, `z=B/A`, and local coordinates
`rho_p=2^(h+t)/a_h`, `z_p=b_h/a_h`, composition is

\[
\rho'=\rho\rho_p,\qquad z'=z+\rho z_p.
\tag{5}
\]

The represented endpoint is `(N+z)/rho`; first descent at this endpoint
is exactly `rho>1+z/N`. The code uses integer cross-multiplication, not
floating-point approximations.

**Clipping control.** At `N=5`, the full phase is `1000`, with full
endpoint one. The first target crossing consumes only `10`, reaching
four. Its retained guard is nevertheless `n=5 (mod 32)`, not the weaker
two-bit parity cylinder. At `N=2^257`, one halving already descends, but
the full even-run guard retains 258 bits.

**Target control.** Starting from 27, the first three full phase endpoints
are 31, 121, and 91. The third phase contracts its own input, but 91
is still above the original target 27. Budget three must return a gap.

## 4. Soundness and exact finite-phase completeness

**Theorem 1 (termination and soundness).** For all integers `N>=2` and
`P>=0`, the synthesizer terminates. A verified `descent` result represents
the exact first crossing below `N`. A verified `gap` result represents
exactly `P` full maximal phases, throughout which no iterate is below
`N`. All emitted affine maps and full maximality guards are valid.

**Proof.** Each phase is finite: the odd-run formula ends after
`v_2(x+1)` steps, and the positive even endpoint has finite valuation.
The outer loop inspects at most `P` phases. Inductively, its checkpoint
is the actual orbit value and is at least `N` until success. Equations
(1), (2), and (4) give the guard and affine invariants. Odd-run increase
and even-run decrease show that a phase with full endpoint at least `N`
has no hidden crossing. Otherwise (3) gives precisely the first crossing
in that phase, and all previous phases lacked one. The loop stops there.
If it exhausts the budget, every inspected phase was full and lacked a
crossing. The independent verifier enforces all these obligations and
rejects any certificate that continues after crossing or gaps before
exhausting its declared budget. No convergence premise is used. ∎

For the following statement, define the canonical full phase sequence
using the unrestricted shortcut arithmetic; an initial even-only phase
is allowed. This makes phase positions unambiguous even when the stopped
execution finishes inside a phase.

**Theorem 2 (exact relative completeness).** `synthesize(N,P)` returns
`descent` if and only if the first descent of `N` occurs within the first
`P` canonical maximal phases. If it does, the stored phase count is the
index of the phase containing the first descent, and the stored shortcut
count is its exact first-descent time.

**Proof.** The synthesizer follows precisely those canonical phases
until the first crossing. The soundness proof shows that it cannot skip
a crossing, stop before a crossing, or continue after one. Thus the only
possible failure to include the first crossing is exhaustion of the
phase budget before its containing phase. For `P=0` the empty prefix
contains no descent. ∎

The union over all finite budgets is consequently exactly the
first-descent domain. This is relative completeness, not an independently
terminating search for a successful budget on every input.

### Pointwise results and guarded classes

The exact first-crossing time and every gap are assertions at the
represented original input `N`. A gap does **not** assert failure or
absence of descent throughout its guarded residue class.

A successful certificate also supplies a safe class-wide descent
consequence. Let its aggregate map be `(A n+B)/D` and its final full
guard be `n=R (mod 2^g)`. Since `B>=0` and `(AN+B)/D<N`, necessarily
`A<D` and `(D-A)N>B`. Therefore every compatible integer `m>=N` satisfies

\[
\frac{Am+B}{D}<m.
\tag{6}
\]

The final guard makes the consumed parity word valid for those inputs.
Thus the guarded class with **safe lower cutoff `N`** has first descent,
relative to each member's own starting value. It is not a statement that
all those endpoints fall below the fixed numerical value `N`, nor that
all compatible lifts have the same first-crossing time. The schema does
not separately serialize a general lower-cutoff field: this class-wide
consequence is derived from `start=N`, the successful aggregate action,
and the final guard. It does not claim compatibility with the previous
production certificate format.

## 5. An explicit finite word-length bound

The phase cap also provides a purely finite bit-length budget, without
assuming that it succeeds.

**Theorem 3 (finite inspection bound).** Put `B=bitlength(N)` and

\[
W(B,P)=3(2^P-1)(B-1)+2P.
\tag{7}
\]

The sum of the full lengths of all inspected phases is at most `W(B,P)`.
The consumed path is no longer. Its final full guard uses at most
`W(B,P)+1` bits. For zero phases, both actual lengths are zero.

**Proof.** At a phase input of bit length `b`, one has `h<=b`.
For odd input, `x+1<=2^b` and the odd-run formula give
`u=3^h a-1<3^b<2^(2b)`. For an even-only phase this upper bound also
holds. Hence `e<=2b-1`, the full phase length satisfies
`h+e<=3b-1`, and its full endpoint is less than `2^(2b-1)` because
at least one even step occurs. The next full checkpoint therefore has
bit length at most `2b-1`.

Before phase `i`, numbered from zero, induction gives
`b_i<=2^i(B-1)+1`. Summing `3b_i-1` over at most `P` phases yields (7).
Before the last inspected phase all consumed phases were full; the last
guard looks ahead exactly to that phase's full endpoint bit. Its length
is therefore at most the sum of inspected full lengths plus one. ∎

This is a finite inspection bound, not a polynomial-time claim or a bound
on the successful phase count for arbitrary inputs. Physical memory and
runtime remain ordinary limits of an executable exact-integer program.

## 6. Admission of the infinite reset obstruction

The earlier reset obstruction concerns

\[
N_j=\frac{2^{6j+2}-13}{9},\qquad j\equiv38\pmod{512}.
\]

The previously established exact prefix gives the first five maximal
phase shapes

\[
(h,e)=(2,1),\ (6j-1,1),\ (1,2),\ (1,2),\ (2,2).
\]

After four phases the checkpoint is

\[
Z=\frac{3^{6j+1}+13}{128}\equiv19\pmod{32}.
\]

The fifth full phase is `1100`, with endpoint

\[
\frac{9Z+5}{16}=\frac{3^{6j+3}+757}{2048}>N_j.
\]

The obstruction was that the earlier language could not place the
second zero before the next alternating tail. The present language
accepts any `e>=1`, so this phase has the ordinary certificate
`h=2,e=2`, with full guard modulo 32. It remains a gap relative to
the original target after this phase. The earlier uniform arithmetic
proof is in
`collatz_ordinal/counterexample_search/reset_families/REPORT.md`;
the new component checks the actual phases independently at `j=38`
and `j=550`, without importing that search implementation.

| Reset | Budget | Status | Consumed shortcut steps | Final full-guard bits |
|---|---:|---|---:|---:|
| `j=38` | 4 | gap before `1100` | 237 | 238 |
| `j=38` | 5 | gap after admitting `1100` | 241 | 242 |
| `j=38` | 122 | gap | 737 | 738 |
| `j=38` | 123 | first descent | 745 | 746 |
| `j=550` | 4 | gap before `1100` | 3309 | 3310 |
| `j=550` | 5 | gap after admitting `1100` | 3313 | 3314 |

The budget-five admission is uniform at the language level; the complete
finite first-descent computation recorded here is only for `j=38`.

## 7. Exact checks, adversarial cases, and reproduction

`check_phases.py` uses fourteen purposeful starts: even inputs, early
clips inside long even runs, long odd runs, a contraction above the
original target, two historical parser residuals, two negative-center
lifts, and the reset input `j=38`. A third implementation counts phase
boundaries directly in elementary trajectories. Around each independently
determined first-descent phase it tests the budgets immediately before,
at, and after it, together with zero and one where distinct.

The receipt records **57 budget-boundary certificates**: 28 descents and
29 gaps. It also records the two exact `1100` admission checks, twelve
positive-lift checks of the successful guarded-class consequence, and
**22 adversarial rejections**. These include:

- replacing the original target by an intermediate checkpoint;
- calling `121 -> 91` a success for original start 27;
- clipping before crossing or at a later valid crossing instead of the first;
- shortening a maximal even run or substituting the consumed-prefix guard;
- replacing an original-input guard by a local guard;
- corrupting affine coefficients, rational coordinates, residues, or endpoints;
- reporting a gap before budget exhaustion or after an actual crossing;
- continuing execution after the first descent.

These are finite structural checks, not a blanket interval verification.
Nine exact example certificates are stored under `examples/`. The receipt
contains their SHA-256 hashes and hashes of the proof note and programs.

Run from the repository root:

```sh
python collatz_ordinal/coverage_continuation/phases/check_phases.py
python collatz_ordinal/coverage_continuation/phases/verify_phases.py collatz_ordinal/coverage_continuation/phases/examples/reset_38_budget_123_descent.json
python collatz_ordinal/coverage_continuation/phases/phase_certificates.py --reset-j 38 --phases 5
```

`check_receipt.json` is the exact check receipt. Regenerating it also
regenerates the nine examples deterministically. No credentials, network
access, external libraries, or frozen production imports are required.

## 8. What remains

The language gap is repaired for arbitrary finite maximal phases. The
new obligation is quantitative or structural: prove that some admissible
finite phase budget succeeds for every input in a specified wider class,
or supply an additional invariant that forces such success. Increasing
the budget and observing a finite gap is not evidence of nontermination.
The finite word-length bound, rational-coordinate identity, and class-wide
consequence of an existing success do not by themselves discharge that
coverage obligation.
