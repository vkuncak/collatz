# Independent internal review of the generic occupation obstruction

Date: 8 December 2026.

## Finding and scope

The theorem in `GENERIC_OCCUPATION_OBSTRUCTION.md` is correct under its
stated hypotheses. It constructs actual, pairwise distinct near-target
prefixes that escape every shift in any fixed center/prime dictionary,
while retaining the comparison target `N=2^L-1`. It deliberately changes
the source. The note clearly distinguishes this generic obstruction from
the still-open source-selected occupation bound in the research contract.

The construction does not provide the canonical `N`-to-`z` segment, the
certified sixteen-valuation prefix, survival through the full later cut,
the critical total, or the central endpoint. Consequently it is not a
counterexample to the residual workplan. It does show that distinctness,
actualness, near-target visits, and arbitrarily frequent escape from fixed
prime dictionaries cannot alone supply the missing occupation upper bound.

This is internal assistant mathematical and implementation review, not
external peer review or formal verification.

## 1. Actualness, guards, and the exact source count

The cumulative valuations `S_i=floor(i*log_2(3))` have increments one or
two. The full terminal-odd source filter determines exactly one odd class
modulo `2^(S_h+1)`. Since this modulus divides `2^L`, the interval
`[2^L,2^(L+1))` contains exactly `2^(L-S_h-1)` representatives. The
extra bit is necessary; dropping it admits integral even terminal states.

For every such source, the actual checkpoints satisfy

\[
y_i=\gamma_i x+F_i,\qquad
\gamma_i=3^i/2^{S_i},\qquad
F_i=(\gamma_i/3)\sum_{j<i}\gamma_j^{-1}.
\]

Here `gamma_0=1`, `1<gamma_i<2` for positive `i`, `F_0=0`, and
`0<F_i<2i/3` for positive `i`. This proves `N<y_i<5N` on the declared
horizon. Each shortcut state between odd endpoints is no lower than the
smaller odd endpoint, so the guard is preserved at every actual step.
The proof never substitutes a new comparison target after a transition.

## 2. Simultaneous escape and distinctness

For a center `u/d>=1` with positive odd numerator and denominator,
`d*y_i+u<6U*2^L`. A smooth integer below this bound has at most
`L+c_C` choices for the exponent of each prime in the fixed set. Thus
`(L+c_C)^s` is a valid, deliberately loose upper bound for the possible
smooth shifted values.

At a fixed checkpoint and center, the shifted value is an injective
affine function of the starting source. Therefore at most
`M(h+1)(L+c_C)^s` sources in the cylinder are covered at any checkpoint
by any center. A union bound is sufficient; independence and prime
distribution assumptions are unnecessary.

Distinctness follows independently from the same strict counting
hypothesis. Different mechanical coefficients differ by at least
`2^(-S_h)`. A repeated checkpoint would require
`x<(2h/3)*2^S_h`, whereas the counting premise gives
`2^(L-S_h)>2(h+1)>2h/3`. This comparison applies to every selected source,
and does not assume a general nonrepetition theorem for Collatz orbits.

## 3. The explicit cutoff and longer horizons

For `h=floor(L/4)`, the source cylinder has at least `2^(L/2)` members.
The claimed cutoff

\[
L\ge\max(c_C,64(s+1)^2,8B),\quad
B=\lceil\log_2 M\rceil+s+1,
\]

makes the forbidden count at most `2^(L/4)`. I checked both uses of the
cutoff: `B<=L/8` and `(s+1)*sqrt(L)<=L/8`. The auxiliary inequality
`log_2 L<=sqrt(L)` holds for `L>=16` by the stated derivative argument.

The longer-horizon choice also has the correct direction: if
`S_h<=L-b_L` and `b_L=B+(s+1)ceil(log_2 L)+2`, the source count is at
least `2^(b_L-1)`, more than twice the available polynomial forbidden
upper bound. This permits `h=L/log_2(3)-O(log L)` while preserving the
same source, actualness, and distinctness conclusions.

The comparison with the previous numerical occupation demand is valid
after omitting the first sixteen checkpoints. It compares near-target
visit counts only; it does not claim the constructed words have the
prescribed original coefficient history or the certified prefix.

## 4. Corrections resolved during review

Two minor issues were identified and corrected by the author:

- The strict offset bound now explicitly separates `F_0=0` from
  `0<F_i<2i/3` for positive indices.
- The finite examples at residual indices 4, 6, and 8 now compute their
  actual normalization exponents before comparing sources. These are
  respectively `b=1,0,4`; the formula with denominator 128 is used only
  in its certified scope. The example sources are directly checked to
  differ from the actual normalized residual sources.

Neither correction changes the counting theorem or its scope.

## 5. Verification actually performed

I replayed the author's exact driver into a separate review receipt.
I also used a separate checker that imported no implementation helpers:

| Independent control | Verified result |
|---|---|
| Direct actual valuations versus the claimed cylinder, for all positive odd sources in `[2^L,2^(L+1))`, `8<=L<=14` | 16,256 equivalences passed. |
| Actual sources in those cylinders | 1,136 sources checked; all tested checkpoints distinct and in the stated interval. |
| Simultaneous escape for centers `{1,5,7}` and primes `{2,3}` | 1,094 of those sources were entirely uncovered. |
| Explicit-cutoff integer inequalities | 108 combinations passed. |
| Longer-horizon counting inequalities, with the horizon selected using exact integer powers | 108 combinations passed. |

I separately computed the finite normalization values `b_4=1`, `b_6=0`,
and `b_8=4`. The final component receipt records 263,819 checks and its
proof and driver hashes match the reviewed files:

- Proof SHA-256:
  `6c0452f055573546f76ee623c24e3288b2838111c3beab5a314237d7ce4a5db3`.
- Driver SHA-256:
  `76ec09b3a01c9cef50a6a2fab79e78ec251294eff9186423ac8136fc9c504852`.

The finite computations corroborate the identities, boundaries, and
implementation. The uniform existence and simultaneous-escape claims
follow from the written source-counting proof. No historical research
suite or Lean proof was replayed.
