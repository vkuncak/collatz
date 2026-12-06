# Cycle 10: actual internal maximal phases satisfy the quadratic reset bound

## 1. Result and scope

This cycle closes the conditional boundary left by Cycle 9. For every positive odd internal natural `n` greater than one, the new Lean development defines its maximal odd run, the maximal following even run, and their endpoint `y`. It proves every intermediate parity guard, an actual finite iterate identity, and

\[
0<y<n^2,\qquad y\text{ odd}.
\]

The two closed-phase identities used by Cycle 9 are now derived from actual internal execution. They are not additional hypotheses of `maximalPhaseEndpoint_lt_square` or the actual setup-call theorems.

The actual setup edge belongs to the Cycle 8 bounded dependency relation, so its previously verified natural-valued rank strictly decreases. A four-scheme dependency interface using this actual phase reset is also proved internally well founded.

This proves termination of that dependency interface. It does not prove that every selector invocation returns a descent certificate. Coverage gaps remain possible. It also does not prove that an individual maximal phase decreases its original input: the bound is `y<n*n`, and a phase can increase its input. For example, the shortcut phase `7,11,17,26,13` ends above seven.

## 2. Internal arithmetic and independently finite phase extraction

All values, run lengths, exponents, iteration indices, carriers, function graphs, and ranks belong to the supplied set universe `V`. A natural number means membership in the internal ordinal `omega`; positivity means internal membership in `omega` and inequality with `empty`.

`TwoAdicFactorization x e a` is the internal statement

\[
e\in\omega,\quad a\in\omega\setminus\{0\},\quad a\text{ odd},
\quad x=2^e a.
\]

`positive_twoAdicFactorization_exists` proves existence for every positive `x`. If `x` is even, its positive half is strictly smaller, so ordinal induction applies to that half and raises the extracted exponent by one. If `x` is odd, exponent zero is a witness. This argument uses decreasing arithmetic values and does not assume anything about Collatz orbit termination.

`twoAdicExponent` and `twoAdicOddPart` select the proven witnesses with classical choice. These are total internal-valued definitions, not extracted executable valuation code. The later theorem `twoAdicFactorization_unique` proves that both selected components are unique. Thus the selected values have a canonical mathematical meaning despite the noncomputable definitions.

The module also derives the elementary parity facts needed for the phase proof: successors switch parity, multiplication by three preserves oddness, and an even positive value has a strictly smaller positive half.

## 3. Deriving the complete actual odd and even runs

Write `C` for the already verified internal shortcut map and `C^i(n)` for `iterate shortcut n i`.

### Odd run

`odd_prefix_from_factorization` has the following interface:

\[
\begin{gathered}
h\in\omega,\quad n>0,\quad a>0,\quad n+1=2^h a
\\[2pt]
\Longrightarrow
\left(\forall i<h,\ C^i(n)\text{ is odd}\right)
\ \land\ C^h(n)+1=3^h a.
\end{gathered}
\]

The proof is induction on the internal `h`. From `n+1=2b`, it first proves that `n` is odd and that `C(n)+1=3b`. The remaining input factor becomes `2^(h-1)*(3a)`. Both the guard and the endpoint identity therefore come from the actual shortcut definition at each step.

If `a` is odd, `odd_run_endpoint_even` proves that `C^h(n)` is even. Consequently the displayed odd prefix is the maximal odd run. For an odd `n`, the selected `h=twoAdicExponent(n+1)` is positive.

### Even run

`even_prefix_from_factorization` proves

\[
\begin{gathered}
e\in\omega,\quad x>0,\quad b>0,\quad x=2^e b
\\[2pt]
\Longrightarrow
\left(\forall j<e,\ C^j(x)\text{ is even}\right)
\ \land\ C^e(x)=b.
\end{gathered}
\]

If `b` is odd, the endpoint is the first odd value. The theorem `maximal_even_run` packages this conclusion for the chosen factorization of any positive `x`. This is also used to prove uniqueness of the factorization: two distinct exponents would make an iterate both even and odd.

No parity word, endpoint identity, or semantic guard is supplied to either phase-run theorem beyond the stated arithmetic factorization.

## 4. The actual phase and its internal graph

The definitions are

\[
\begin{aligned}
h(n)&=\operatorname{twoAdicExponent}(n+1),\\
a(n)&=\operatorname{twoAdicOddPart}(n+1),\\
u(n)&=C^{h(n)}(n),\\
e(n)&=\operatorname{twoAdicExponent}(u(n)),\\
y(n)&=\operatorname{twoAdicOddPart}(u(n)),\\
L(n)&=h(n)+e(n).
\end{aligned}
\]

Their Lean names are `oddRunLength`, `oddRunCofactor`, `oddRunEndpoint`, `evenRunLength`, `maximalPhaseEndpoint`, and `maximalPhaseLength`.

For every positive odd `n`, `maximalPhase_spec` proves the complete internal `MaximalPhaseSpec`:

- `h(n)`, `e(n)`, and `y(n)` are positive internal naturals.
- `y(n)` is odd.
- Every `C^i(n)` with `i<h(n)` is odd.
- Every `C^(h(n)+j)(n)` with `j<e(n)` is even.
- `C^(h(n)+e(n))(n)=y(n)`.

`maximalPhaseLength_positive`, `maximalPhase_actual_iterate`, and `maximalPhase_reaches` expose the positive finite length and actual reachability directly.

The internal set `oddAboveOneCarrier` contains precisely the positive odd values different from one. `maximalPhaseGraph` is a set graph, with `maximalPhaseGraph_isFunctionFrom` proving that it is a function from that carrier to the positive internal naturals. Its value theorem identifies the graph value with the selected endpoint.

## 5. Deriving the quadratic endpoint bound

The odd-run theorem gives

\[
n+1=2^h a,\qquad u+1=3^h a,
\]

where `h` and `a` are positive and `u` is even. Therefore the first halved checkpoint `v=half(u)` satisfies

\[
2v+1=3^h a.
\]

This exact identity is proved in `maximalPhase_first_even_identity`; it is not an axiom or a supplied orbit assumption. Cycle 9's internal arithmetic theorem then yields `v<n*n` for `n>1`.

Factoring the positive even `u` gives `u=2^e y` with positive `e`. Writing `e=r+1` shows `half(u)=2^r*y`, hence `y<=half(u)`. The relevant new theorem is `twoAdicOddPart_le_half_of_even`, specialized by `maximalPhaseEndpoint_le_first_even`.

Combining these verified inequalities proves the principal unconditional phase bound:

```lean
theorem maximalPhaseEndpoint_lt_square {n : V}
    (hn : Positive n) (ho : ¬ Even n) (hne : n ≠ one) :
    maximalPhaseEndpoint n ∈ˢ ordinalMul n n
```

“Unconditional” here means that no Collatz convergence or certificate coverage assumption occurs. The theorem remains relative to the explicit ambient `[SetTheory V]`, like the rest of the project.

## 6. Actual phase resets and the natural call rank

For every internal finite stage `r` and positive odd `n>1`, `actualPhase_setup_isBoundedCallDependency` proves the call edge

\[
R(r+1,n)\longrightarrow D(r+1,n,y(n))
\]

in the child-to-parent convention of `BoundedCallDependency`. The new bound is stronger than its required setup hypothesis `y<=n*n`.

`actualPhase_setup_rank_decreases` proves strict decrease of Cycle 8's internal natural rank on this actual setup edge. Recall its numerical formulas:

\[
\rho(R(0,n))=0,
\]

\[
\rho(R(r+1,n))=n^{2^{r+1}}+2r+1,
\qquad
\rho(D(r+1,N,y))=y^{2^r}+2r.
\]

The new relation `ActualPhaseCallDependency` keeps the four dependency schemes—inheritance, setup, source, and strict continuation—but fixes setup to the actual internal maximal phase at a positive odd anchor greater than one. It proves:

| Theorem | Verified conclusion |
|---|---|
| `actualPhaseCallDependency_subrelation` | Every edge belongs to Cycle 8's bounded relation. |
| `actualPhaseCallDependency_rank_decreases` | Every edge strictly decreases `boundedCallRank`. |
| `actualPhaseCallDependency_wellFounded` | The relation is internally well founded on `callCarrier`. |

Source and continuation schemes remain an overapproximation. The development does not implement the concrete selector's return values, choice of successful source certificates, clipping, or coverage decisions. It establishes the actual phase-reset arithmetic needed by that future refinement.

This also sharpens the interpretation of the earlier ordinal result: the full arbitrary-reset abstraction has intrinsic height `omega^2`, but actual maximal phase resets satisfy the internal polynomial bound that admits a natural-valued dependency rank. No large-ordinal requirement for Collatz trajectories follows from the abstract height.

## 7. Reproduction and audit

Run from the repository root containing the `collatz_ordinal` directory and the earlier deliverables:

```bash
bash collatz_ordinal/formal_cycle10/build.sh /path/to/jech-formal /path/to/lake /path/to/repository/collatz_ordinal
```

The script requires Jech revision `d1e620e5f5ba43c73579f1689542a2fde6886944`, runs the upstream build, rebuilds thirteen earlier dependency modules into this new directory, compiles all three new modules, and executes the axiom and representation audit. No earlier source, output, log, or receipt is overwritten.

The completed replay used Lean 4.36.0. It verified **55 public declarations: 42 theorems and 13 definitions**. All 55 are printed in the axiom audit and included among its representation roots. The only reported kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`. The sources contain no `sorry`, `admit`, new axioms, unsafe/partial declarations, or Mathlib import.

The representation audit uses the same documented bootstrap exclusions as the earlier cycles: `Nat`, `Int`, `Rat`, `List`, `Fin`, `Quotient`, and `ConLeche.SetTheory.vnat`. Mathematical objects in the new theorem interfaces are internal sets. This audit is not a consistency or conservativity proof of the ambient set theory or its bootstrap.

`verification_receipt.json` records 24 new file hashes and confirms preservation of **all 139 prior recorded hashes across cycles 1–9**. Build logs and the complete audit output are included. The deliverable manifest excludes binary build products, the downloaded toolchain, and the upstream repository.

## 8. Remaining boundary

The following work is still separate:

- Refining the concrete Python valuation, maximal-phase routine, and typed interpreter to the internal definitions.
- Formalizing finite source-certificate production, original-target clipping, and interpreter return behavior.
- Formalizing the arbitrary-burst parser, its input-derived length bound, exact named-subclass tiers, and its coverage statements.
- Proving that every positive nonterminal input has a successful descent certificate.

The last item remains the substantive Collatz coverage obstacle. The new phase theorem supplies a verified local arithmetic bridge and an independently well-founded dependency interface; it does not remove that obstacle.
