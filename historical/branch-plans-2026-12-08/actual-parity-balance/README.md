# Actual parity balance: continuation brief

Shared exposition baseline: `49de5d35927f2e383255b6ebb1693a114618f021`.

**Intended branch:** `research/actual-parity-balance`, based on the shared
expository-foundations work. This brief proposes the next proof obligations;
it claims no additional mathematical or computational result.

The objective is to prove a first descent for every member of the designated
residual family by controlling its **actual** parity itinerary. First descent
for this family is a useful reduction; it does not alone prove the full
Collatz conjecture or convergence of every residual input to one.

## State, itinerary, and retained initial growth

Use the shortcut map

\[
C(x)=\begin{cases}x/2&x\text{ even},\\(3x+1)/2&x\text{ odd}.\end{cases}
\]

For an ordinary integer \(r\ge1\), define

\[
L_r=2\cdot3^r+1,\qquad N_r=2^{L_r}-1,\qquad
H_r=\frac{3^{L_r+2}+c_r}{64},\qquad
c_r=\begin{cases}29&r\text{ odd},\\13&r\text{ even}.\end{cases}
\]

The proved initial words from \(N_r\) to \(H_r\) are
\(1^{L_r}010001\) for odd \(r\), and \(1^{L_r}010010\) for even \(r\).
Both have length \(L_r+6\), contain \(L_r+2\) odd steps, and precede the
first coefficient crossing. The checkpoint \(H_r\) need not be odd. [S1]

Let \(w_r(j)=C^j(H_r)\bmod2\), and define

\[
A_r(q)=\sum_{0\le j<q}w_r(j),\qquad
E_r(q)=2A_r(q)-q,\qquad E_r^+(q)=\max(E_r(q),0).
\]

Counts continue around the cycle \(1,2\) if it is reached. A length-\(q\)
tail has total time \(L_r+6+q\) and total odd count
\(L_r+2+A_r(q)\) from the original input. Keeping those initial counts is
essential: contraction relative to \(H_r\) alone need not compensate for
the earlier growth.

## The main success condition

The established implication is

\[
\boxed{A_r(4L_r)\le\left\lfloor\frac{17L_r}{8}\right\rfloor}
\quad\Longrightarrow\quad
\exists t\le5L_r+6:\ C^t(N_r)<N_r.
\tag{B}
\]

It holds for every \(r\ge1\), including the explicitly checked smallest
cases. Equivalently, the premise is \(E_r(4L_r)\le L_r/4\). The proof uses
\(3^{25}<2^{40}\) to obtain a first coefficient crossing, and the existing
first-crossing size estimates to turn that crossing into actual descent.
The offset is therefore accounted for. [S2]

Exact stored trajectories verify (B) for \(1\le r\le12\). Independently,
the inequality \((E_r^+(q))^2\le2rq\) is certified for **all ordinary
indices** \(r\ge1\) when \(1\le q\le8192\), and for every stored prefix
\(q\le4L_r\) when \(r\le12\). Neither scope establishes the growing
endpoint for unbounded \(r\). [S3, S4]

The stronger half-odd condition at length \(3L_r\) already fails at
\(r=4,6,7,8,9,11\). It is not an available uniform premise. [S3]

## Dependencies

Repository paths are relative to the branch root. The shared report gives
the exposition and theorem labels; the listed notes retain exact statements
and finite verification receipts.

- **[S1]** `collatz_ordinal/actual_parity/structure/STRUCTURE.md`:
  checkpoint and parameter isometry; report `parity:checkpoint`,
  `parity:isometry`.
- **[S2]** `collatz_ordinal/actual_parity/forward_bounds/FORWARD_BOUNDS.md`:
  balance-to-descent implication; report `parity:balance`.
- **[S3]** `collatz_ordinal/actual_parity/computation/RESULTS.md`:
  complete stored prefixes through index twelve.
- **[S4]** `collatz_ordinal/parity_gap/search/RESULTS.md`:
  bounded-window excess certificate and its limits; report
  `gap:finite-excess`, `gap:endpoint`.
- **[S5]** `collatz_ordinal/rational_tail_progress/coverage/COVERAGE.md`:
  prefix replacements, mismatch counts, and signed corrections.
- **[S6]** `collatz_ordinal/parity_gap/arithmetic/RESULTS.md`:
  late repetition bounds and the cost of an arbitrary preceding prefix.

The shared `research_report/sections/background_density.tex` explains the
density theorem and its quantifiers. That proof is a dependency, not a new
task for this continuation. See [TARGETS.md](TARGETS.md) for the precise gates.
