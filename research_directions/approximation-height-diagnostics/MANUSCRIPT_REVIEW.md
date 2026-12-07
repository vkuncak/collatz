# Ordinary mathematical manuscript review

**Result: PASS for the mathematical and convention checks stated below.**

Reviewed source: `/workspace/scratch/bfca78c554f6/approximation-round-drafts/root/approximation_height_round.tex`.

SHA-256: `e6c2958b07fcbd5d57c5cb74569d4a186c34028075e168bbffc7199345f62eb6`.

This is a read-only source review, not a final rendered-PDF review. No manuscript, repository source, checker, or existing receipt was edited in performing it.

## Findings

- The reduced denominator formula and primitive determinant retain the correct center-denominator factors, including the benchmark center `5/3`.
- The ternary cancellation inequality, dyadic determinant valuation, and common-cofactor divisibility are valid for the stated actual positive odd prefixes. The retained `2 H(R_i) H(R_{i+1})` bound is a valid upper bound; it is not presented as an independent exclusion.
- The newly added intrinsic cofactor paragraph is correct, including the boundary `v_i >= i`: `C_i=3^(v_i-tau_i) h_i`, `2^E_i C_i=P_i+zD_i`, and `gcd(C_i,D_i)=1`. Its precision and cofactor are constant along a zero-defect plateau.
- The sign convention is consistent: chronological `R_i` approximates the negative source, while the source completion is `-R_i` and its error is `z+R_i`.
- The two-parameter reset has the correct source, actual word, checkpoint range, and original-target guard. Its first nonzero primitive determinant is eight, the completion heights are one and eleven, and every later displayed edge is a zero-defect edge.
- The incoming cofactor is prime to six under the complete condition `h > 0`, `h = 1 mod18`. The outgoing cofactor is exactly `h` at every displayed post-reset checkpoint.
- The finite-prefix limitation, distinction from the residual source family, and fixed-prime caveat for the incoming shift are stated. No exit valuation independent of `h`, infinite nontermination, or unproved real-limit assumption is introduced.
- The accompanying script is portable: it uses only the Python standard library, accepts the benchmark through `--benchmark`, and writes its receipt beside the script using `__file__`. No repository-specific absolute input path is embedded in the driver. A receipt appropriately records the supplied input path and input hash for the particular run.

## Supporting artifact hashes

- `APPROXIMATION_CHANGES.md`: `37102eaefed4bb4fce068acb9783f2e2abbbdb1eb65a37c7ca8a401783089155`.
- `verify_approximation_changes.py`: `46e7bd081cf9b2ba1945e055c694c2dd29eab9aa6ae8875c4721b6996421d5c2`.
- `approximation_changes_receipt.json`: `3738dce4f6efee686e924466a22c1954f935d95bbaad74dd3fcfb5f7c2d35528`.

The existing exact run passed **340,660 assertions**, including 90 declared reset examples and all 75 actual records from the supplied shared benchmark. The four formal benchmark records were excluded from actual-orbit tests. The infinite claims rest on the proofs, not on these finite checks.

The supporting note hash includes the clarification from the independent reviewer that the ternary transport inequality concerns `v_3(d_i)+v_{i+1}`, including centers whose denominator is divisible by three. The checker already used that correct sum. This wording clarification does not alter the reviewed manuscript or its hash.
