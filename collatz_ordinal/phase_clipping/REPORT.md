# Closed original-target clipping, with the complete phase guard retained

## 1. Recovered result and exact scope

The scheduled research run that lacked the authenticated checkout derived
an exact clipping formula. This component independently implements that
formula, checks it against finite direct execution, and integrates its
successful own-input cases with the existing affine certificate checker.
No unseen background code or test receipt is treated as a local artifact.

Let N>=1 be the retained original target. A phase starts at an odd n>1
with n>=N. The nonterminal condition follows the repository's convention
that execution stops at one. Put

\[
h=v_2(n+1),\quad a=(n+1)/2^h,\quad x=3^h a-1,\quad b=v_2(x).
\]

The full phase has h odd steps and b even steps. Define

\[
j_* = \operatorname{bitlength}(\lfloor x/N\rfloor).
\]

It crosses strictly below N if and only if j_*<=b. When it does, the
first crossing occurs at step h+j_* and ends at x/2^(j_*). Otherwise
the full phase ends at x/2^b>=N and the target remains open.

The same formula clips a maximal even connector starting at x>=N.
The implementation returns the full maximal length, used length, first
crossing threshold, endpoint, and required guard precision separately.

## 2. Why the formula is exact

Every odd shortcut step increases a positive input greater than one.
No odd-run value falls below N when the phase starts at n>=N. During
the even run the value after j steps is x/2^j. For positive N,

\[
x/2^j<N
\iff x<N2^j
\iff\lfloor x/N\rfloor<2^j.
\]

Since x>=N, the quotient is a positive integer. Its bit length is the
least positive j making the last inequality true. Equivalently,

\[
N2^{j_*-1}\le x<N2^{j_*}.
\]

The checker verifies these two integer inequalities directly. A separate
identity x=2^b*y with odd positive y proves the full even-run maximality.
This separates the first crossing from the end of the available run.
Taking min(j_*,b) gives the chosen used length without an orbit loop.

The strict inequality matters: when x/N is exactly 2^r, reaching N after
r steps is not a descent. The first possible strict crossing is r+1.
For N=1, no positive endpoint crosses below the target, and the formula
correctly places its threshold beyond the available maximal even run.

## 3. Retaining the original target

Local descent alone is insufficient. The phase starting at15 ends at5.
It descends below its own start but does not cross a retained target4.
`clip_odd_even_phase(15,4)` therefore reports an open target, while
`clip_odd_even_phase(15,15)` returns the earlier first crossing below15.

Both checkers accept an optional expected_target argument. An external
obligation can thereby reject an otherwise internally consistent record
that silently substitutes a different target. The generic two-input
record is a pointwise arithmetic statement, not an infinite class with
a fixed absolute target N.

## 4. Full maximality guards survive a shorter returned word

A maximal even run of length b requires its following odd endpoint,
so its guard depth is b+1. A full maximal odd/even phase of length h+b
likewise requires depth h+b+1. Clipping does not remove that endpoint
guard from the record.

For example, the phase at3 has full word11000, but its first descent
uses only1100 and reaches2. Its full guard depth is6, not4 or5.
Lifts preserving only the shorter word need not preserve the specified
full phase. The implementation retains the full guard even when fewer
steps are returned.

For a phase descending below its own input, `original_phase_certificate`
uses depth max(bitlength(n),h+b+1), residue n, and the clipped word.
The earlier affine checker then proves descent throughout that lifted
cylinder, with the full phase guard preserved. Minimal crossing is
asserted at the represented input. The certificate does not claim that
every lift has an identical first-crossing index.

Clipping never increases execution length or introduces a new reset.
For n>1, every chosen checkpoint lies in the even run and is at most
the first even checkpoint; thus it inherits the bound below n².

## 5. Verification and formal boundary

Seven test groups cover direct finite execution, exact equality
boundaries, retained-target failures, full guard depth, lifted cylinders,
comparison with the frozen hierarchy's bounded replay, malformed
records, and large closed-arithmetic cases. One large even run has
100,000 available halvings but a two-step first crossing; the closed
formula does not replay the unused suffix.

The experiment independently checks all retained targets at odd
nonterminal starts through2047 and even starts through2048. Its counts
exclude the terminal phase start1, unlike the broader unstopped-map
count in the background report. The saved results and combined receipt
contain the actual local counts and exact example records.

Reproduce from the repository root:

```sh
python3 -m unittest -v collatz_ordinal.phase_clipping.test_clipping
python3 -m collatz_ordinal.phase_clipping.experiments
```

The companion [internal formal development](../formal_cycle11/FORMAL_RESULTS_CYCLE11.md)
constructs the least crossing in the full actual phase and proves its
guards and rank consequences. It does not identify Python bit_length,
integer division, this record serialization, or the full concrete
selector with the internal definitions. Those refinement obligations
remain separate from the mathematical clipping theorem.
