# Cycle 2: the exact internal basin rank

## Completed result

The intrinsic-rank part of milestone 2 is now formalized and kernel checked.
The stopped ordinary Collatz relation on its terminating basin has **exact
ordinal height \(\omega\)**, and its Chapter 2 rank at each state is exactly
that state's least ordinary hitting time of one. This result is unconditional:
the proof constructs the needed well-foundedness of the basin and does not
assume that every positive input belongs to it.

A second module formalizes the checkpoint-transfer interface from the plan.
It proves termination conditionally from an internal ordinal rank graph,
universal finite coverage, and universal finite progress to lower checkpoints.
The required hypotheses appear explicitly in the theorem statement.

All new files are separate from the prior cycle's sources and logs. No prior
deliverable was modified. The same pinned Jech companion and Lean 4.36.0 are
used, without mathlib, added axioms, proof placeholders, or external-natural
substitutes for the mathematical objects.

## 1. Least hitting times are internal finite ordinals

The earlier cycle defined the internal basin

\[
B_H=\{n\in\omega_{>0}:\exists k\in\omega\;H^k(n)=1\}
\]

and `FirstHit H n k`, which requires both \(H^k(n)=1\) and no earlier hit.
The new theorem `firstHit_unique` proves that the first-hit index is unique.

`leastTime H n` selects that unique index when a finite hit exists. Its default
outside the reaching component is zero, but all rank statements restrict
the carrier to \(B_H\). The selection is noncomputable; it is a canonical
description of the known terminating component, **not an independently
computable global termination measure**.

For any map preserving the internal positive integers, the following are
proved:

\[
\tau_H(1)=0,
\qquad
\tau_H(n)=\tau_H(H(n))+1
\quad(n\in B_H,\ n\ne1).
\]

The proof first establishes that \(H(n)\in B_H\) for a nonterminal basin
state, then prepends one step to its first-hit history. Both the index and
the successor operation are internal set-coded finite ordinals. No external
length conversion occurs.

Principal theorems:

- `leastTime_spec`
- `leastTime_eq_of_firstHit`
- `leastTime_successor`
- `leastTime_edge_decreases`

## 2. The basin is well-founded without assuming Collatz

Let

\[
E_H(y,x)\iff x\in\omega_{>0}\ \land\ x\ne1\ \land\ y=H(x).
\]

`basin_wellFounded` proves that \(E_H\) is well-founded on \(B_H\), for every
positive-preserving \(H\). Given a nonempty internal subset \(X\subseteq B_H\),
form the internal set of hitting times \(\tau_H[X]\subseteq\omega\) and choose
its least member. Any state in \(X\) attaining that time is \(E_H\)-minimal:
an edge to another state in \(X\) would strictly decrease the hitting time.

The basin itself is the carrier. No inference from well-foundedness on that
carrier to well-foundedness on all positive integers is made.

## 3. Identification with the Chapter 2 rank graph

`hittingTimeGraph H` is an internal bounded graph from \(B_H\) into \(\omega\).
Its totality on that exact domain is proved. The theorem
`hittingTimeGraph_isRankFunction` proves the **full rank equation**:

\[
\tau_H(x)=\sup\{\tau_H(y)+1:y\in B_H\text{ and }E_H(y,x)\}.
\]

At one, the predecessor set is empty and the rank is zero. At any other
basin state, the predecessor set is exactly the singleton \(\{H(x)\}\),
so its successor-supremum is \(\tau_H(H(x))+1\). Thus the graph satisfies
the equation with equality, not merely a decreasing inequality.

The existing Chapter 2 uniqueness theorem then gives

\[
\operatorname{wellFoundedRank}(E_H,B_H)=\operatorname{hittingTimeGraph}(H).
\]

The formal identity holds for any proof of well-foundedness of this basin.
The supplied `basin_wellFounded` proof makes the result unconditional under
positive-carrier closure.

An additional general conclusion is checked:

\[
\operatorname{height}(E_H,B_H)\subseteq\omega.
\]

For a deterministic one-successor computation on its reaching component,
the intrinsic ranks are finite. Larger ordinals in an expanded computation
must therefore come from additional state structure or transition choices.
This conclusion concerns the specified stopped relation; it does not
restrict the kinds of auxiliary ordinal certificates one could design.

## 4. Exact ordinary Collatz height

The earlier cycle's universal internal theorem established that \(2^k\)
first reaches one after exactly \(k\) ordinary steps. The new proof uses it
to show:

\[
2^k\in B_T,
\qquad
\tau_T(2^k)=k
\quad\text{for every internal }k\in\omega.
\]

Consequently every internal finite ordinal occurs in the rank graph's
range, while the function's codomain proves that no other value occurs.
Its range is exactly \(\omega\). Since Chapter 2 defines the height to be
the range of the canonical rank graph,

\[
\boxed{\operatorname{height}(E_T,B_T)=\omega.}
\]

The named objects `ordinaryBasinRank` and `ordinaryBasinHeight` use the
unconditionally supplied well-foundedness proof. The principal theorem
`ordinaryBasinHeight_eq_omega` therefore has **no termination or
well-foundedness hypothesis** beyond the inherited ambient set-theory
instance.

The following exact equations are also checked for the canonical rank:

\[
r_T(1)=0,
\qquad
r_T(n)=r_T(T(n))+1\quad(n\in B_T,\ n\ne1),
\qquad
r_T(2^k)=k.
\]

Principal theorem names are `ordinaryBasinRank_one`,
`ordinaryBasinRank_successor`, and `ordinaryBasinRank_power_two`.

## 5. A formal interface for future ordinal certificates

`CollatzCheckpoints.lean` supplies a theorem that makes the plan's remaining
obligations explicit. Let \(K\) be an internal set of checkpoints, \(\alpha\)
an ordinal, and \(\rho:K\to\alpha\) a total internal function graph. Assume:

1. **Coverage:** every positive start reaches one or reaches some member of
   \(K\) after an internally finite number of arithmetic steps.
2. **Finite progress:** every checkpoint reaches one or reaches another
   checkpoint after a **positive internally finite** number of arithmetic
   steps, with strictly smaller \(\rho\)-value.

Then `checkpoint_transfer_from_ordinal` proves that every internal positive
input reaches one. The proof first shows that strict decrease in the ordinal
values induces a well-founded relation on \(K\), then applies well-founded
induction and composition of the internal finite trajectories.

The type `Advances H a b` records the positive-step requirement:

\[
\exists k\in\omega\setminus\{0\},\quad H^k(a)=b.
\]

The theorem does not choose a particular ordinal, construct a globally
covering checkpoint set, or prove that any proposed checkpoint search is
total. Those are visible hypotheses. It is a kernel-checked target interface
for subsequent certificate work, and applies to the ordinary or shortcut map
already constructed in the first cycle.

## Verification

- Upstream revision: `d1e620e5f5ba43c73579f1689542a2fde6886944`.
- Toolchain: Lean 4.36.0, matching the upstream `lean-toolchain`.
- The upstream normal `lake build` passed again.
- Three prior source modules were rebuilt into the new cycle's output
  directory. Prior sources, compiled files, and logs were not modified.
- Both new modules compiled with `warningAsError=true` and
  `autoImplicit=false`.
- All **42 new public declarations** were individually axiom-audited.
- All dependencies were confined to `propext`, `Classical.choice`, and
  `Quot.sound`.
- The upstream representation audit passed for **17 principal roots**,
  excluding `Nat`, `Int`, `Rat`, `List`, `Fin`, `Quotient`, and
  `ConLeche.SetTheory.vnat`, using its documented bootstrap boundaries.
- The reproducible `build.sh` completed with exit code zero.

As in the prior cycle, the explicit `[ConLeche.SetTheory V]` hypothesis and
the upstream universe/Infinity bootstrap remain in force. The dependency
audit is not a proof of conservativity over a weaker foundational theory.

The JSON receipt records exact source and log hashes, including hashes of
the three prior source dependencies. To replay:

```bash
bash build.sh /absolute/path/to/jech-formal /absolute/path/to/lake /absolute/path/to/prior/formal
```

## Files and remaining work

| File | Purpose |
|---|---|
| `CollatzBasinRank.lean` | Least hitting times, basin well-foundedness, exact rank identification, and exact height omega |
| `CollatzCheckpoints.lean` | Internal ranking and finite checkpoint-transfer interface |
| `CollatzCycle2Audit.lean` | Axiom and representation audit |
| `build.sh`, `receipt.py` | Reproducible compilation and evidence checks |
| `verification_receipt.json` | Scope, tool versions, audit counts, and source/log hashes |
| Build and audit logs | Executed verification evidence |

The **intrinsic-basin-rank** portion of milestone 2 is complete. The
**expanded finite-multiset computation** and its exact root rank
\(\omega^\omega\) remain unformalized. Also pending are concrete global
checkpoint coverage/progress, Lean correctness of the executable affine and
rewrite checkers, and universal Collatz termination. The checkpoint module
proves the conditional bridge, not those premises.
