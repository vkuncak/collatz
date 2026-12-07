# Independent review of the comparative trace

Reviewed `trace/COMPARATIVE_TRACE.md` and the complete portable driver
`trace/verify_comparative_trace.py`. The reviewed driver SHA-256 was
`d44686fcd2fbdeeae7b5c6961349b5abc0355dde80dc8d936ac9b935c77707e0`.
An independent rerun against the pinned archived input passed all **23,340
checks**; the resulting receipt is `independent_trace_receipt.json` in this
directory. Its driver hash agrees with the reviewed file.

## Mathematical and indexing verdict

No substantive mathematical or off-by-one issue was found.

* The shared 16-odd-step prefix has total valuation 51. The formal
  seventeenth odd checkpoint is an **even integer** at residual shortcut
  time 52. It is still the correct actual intermediate shortcut state.
  The first wrong branch is applied *at input time 52*; its nonintegral
  output occurs at time 53. The note correctly distinguishes these events.
* Consequently the formal endpoint at time 639 has reduced denominator
  exponent 639-52=587. The denominator-debt lemma and chronological
  precision freeze are indexed consistently. The completion argument
  correctly requires S_j>52, so it does not incorrectly apply its frozen
  precision conclusion at the even seventeenth checkpoint S_17=52.
* The complete valuation-word cylinder uses S_j+1 source bits, retaining
  terminal oddness. Exactly 52 source bits match, while the parameter map
  adds b=1, giving 53 matched parameter bits and required precisions 640
  and 641 respectively.
* Actual odd descent is at odd index 216, residual shortcut time 435,
  original time 605. The first shortcut descent is the preceding even
  state, original time 604 and residual time 434. Both the independent
  odd trace and complete original-source replay support this distinction.
* Middle indices are consistent: 346-9-16=321 letters and 620-51=569
  divisions. The forced-numerator recursion peels only while more than
  one letter remains; its loop correctly avoids the terminal case in
  which B_1-1=0. The first 200 forced letters end at global index
  16+200=216, with cumulative valuation 435 exceeding barrier 433.

The script compares archived source-conditioned extrema. Independently,
I also verified the implicit change of coordinates that relates those
archived numerators to the newly calculated middle numerator D:

    required_prefix_numerator = 2^620 Z-3^337 z
                              = 3^321 B_16+2^51 D.

This quantity equals the pinned receipt's required-prefix value and lies
between its reported extrema. An explicit assertion of this equality in
the portable driver would strengthen provenance, but no false numerical
claim was found.

## Scope and no-smaller-merger review

The note keeps finite survival, formal branch evaluation, and a genuine
counterexample separate. In particular, it does not infer a global
no-smaller-source-merger condition from a finite non-descent prefix.
That stronger condition is available only under a global least-positive-
counterexample assumption, or as a separate proved statement.

The suffix Z -> Y is an actual positive integer path, but the note does
not combine it with the wrong formal source path to manufacture a merger
certificate. The middle decoder excludes barrier-respecting paths with
the specified endpoints and horizon; it does not show that Z is never
reachable at any other horizon. This scope is correct.

The separate full replay to 1 at original time 1,306 justifies the claim
that this particular actual source is not a counterexample. Descent alone
would only refute its chosen finite survival objective without an
additional minimality or known-convergence hypothesis, as the note says.

No finite trace is used to infer algebraicity of an infinite real limit,
the nonrepeating-orbit sparsity theorem, Paper 173's complexity consequence,
or the fixed-center prime-escape theorem. The actual/formal distinction
therefore survives every coordinate change.

## Two editorial corrections

1. In the displayed frozen-completion formula, replace
   `v_2(Q_j+c,t_j+z)` with `v_2(Q_j+c\,t_j+z)`.
2. The 4,032 exhaustive controls are **start/word pairs**: 126 distinct
   binary words of lengths 1 through 6 at 32 integer starts. Calling them
   simply 4,032 binary words is slightly imprecise; the arithmetic count
   and the driver are correct.

Neither correction changes a proof or the check count.
