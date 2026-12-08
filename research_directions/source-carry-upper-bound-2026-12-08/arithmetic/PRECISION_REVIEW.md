# Independent review of the source-precision carry certificate

Date: 8 December 2026. Reviewer: source-arithmetic workstream.
Parent main: d0f5c28f4d1c4d38492347faa4603fc5eb983255.

## Outcome and scope

**Pass.** I independently read the complete precision proof, the complete
report fragment, and the entire verifier. No mathematical correction was
requested. The review includes an independent ordinary-integer decoder
oracle with **1,143 assertions on 381 records**, all passed. Those
additional review controls are separate from the author's **840 recorded
assertions** and are not added to the component aggregate suite count.

The full author suite was not rerun by this reviewer. I checked its
receipt status, the sum of all category counts, and all eight final
source bindings. An initially stale dynamics-note binding was detected;
the author refreshed it after that note's prose-only freeze. The final
binding check passes.

This is an internal mathematical/code review. It does not independently
prove Yu, supply an unproved full-cut carry estimate, compute a nonbase
full source trajectory, or assert external peer review.

## Mathematical checks

1. **Budget optimization.** For positive further valuations with final
   cumulative budget \(B\), positivity gives \(w_h\le B-\ell+h\).
   Summing the geometric series yields the factor
   \(2^{B-\ell+1}(1-(2/3)^\ell)/(3\Gamma_p)\).
   The word \((B-\ell+1,1,\ldots,1)\) attains every upper cumulative
   bound, so the stated sharpness is correct for that information.
   It does not claim sharpness at a fixed moving source budget.

2. **Stopping clocks and guards.** With
   \(\tau=\min\{i>p:S_i>U_p\}\) and \(\ell=\tau-p-1\),
   every completed prefix checkpoint satisfies
   \(\Gamma_{p+h}\ge2^{\theta_p}3^h>3^h\).
   The last included carry update uses \(S_{\tau-1}\), so \(e_\tau\)
   is determined without knowing \(S_\tau\) or assuming a guard there.
   The empty case, maximum \(f_p/9\), and strict \(\tau<q\) constants
   are correct.

3. **Source-window improvement.** The inherited actual bound
   \(S_{p+h}+3<A_r\) places every certified early checkpoint below
   \(U_p\), giving \(\ell\ge H_r^{\rm early}\).
   The stopping bound is therefore less than \(2^{-H_r^{\rm early}}\).
   I also read the sibling dynamics proof of \(J_r\le H_r^{\rm early}\):
   it uses the exact integer input \(3^{53}>2^{84}\) and the bit length
   of \(6\cdot10^{16}(r+1)\), with no giant source evaluation.

4. **Decoder and terminal bit.** The invariant is an odd state modulo
   \(2^{B+1-w}\). A nonzero numerator residue fixes the exact next
   valuation below this precision; a zero residue forces exhaustion
   of the cumulative budget. Division retains the terminal oddness
   bit. The negative control using odd states 1 and 5 correctly shows
   that one fewer source bit is insufficient.

5. **Nested source evaluation and parameter pruning.** The two modular
   exponent reductions match the order of three modulo the requested
   dyadic modulus. The known affine prefix loses exactly 51 bits.
   The source isometry gives the claimed bijection between parameter
   residues and odd checkpoint residues. The stopping-word inverse,
   complete-period binomial counts, and exact finite-range pruning
   formula are valid. Their fixed-period scope is not substituted at
   the moving budget.

6. **Full-cut certificate.** The known normalized contribution is exact.
   A single remaining interval is bounded by
   \((\beta(d-u)+3/5)/3\), with the original coefficient normalization
   retained. The necessary precision threshold
   \(d-\lfloor(2500m-30000)/36341\rfloor\), and its leading coefficient
   \(99023/145364\), are correct for this particular tail estimate.
   The actual stopped-prefix theorem is not stated as a proof that
   the full-cut certificate passes.

The report fragment preserves these hypotheses, clocks, constants,
and distinctions between a prefix and an actual future critical total.

## Verifier review

The source-residue and affine-prefix routines use exact integer modular
powers. The decoder's coefficient recurrence produces exactly
\(\sum_h2^{w_h}/3^{h+1}\), independently checked against direct sums.
The complete-period controls cover all small parameter residues;
the cross-precision checks retain both the completed word and the
next-valuation lower bound. The direct base replay confirms
\(U_p=116\), budget 65, completed length 37, \(\tau=54\), and
\(S_\tau=117\).

The final driver differs from the initially reviewed version only by
adding DYNAMICS_REVIEW.md to its dependency list. Removing precisely
that one line reproduces the previously reviewed driver hash. The
final note differs only by an appended CLI usage paragraph: removing
that paragraph reproduces its previous hash. Thus the final changes
did not alter the reviewed formulas or decoder implementation.

## Exact independent reproduction

Run from the repository root. This oracle uses ordinary positive odd
integer lifts, independently steps them with integer arithmetic, and
compares the completed word, exact rational coefficient, and next
valuation to the residue decoder. It is a generic decoder check, not
a nonbase prescribed-source trajectory.

~~~sh
python - <<'PY'
from pathlib import Path
from fractions import Fraction

p = Path(
    'research_directions/source-carry-upper-bound-2026-12-08/precision'
).resolve()
ns = {'__name__': 'independent_review',
      '__file__': str(p / 'verify_precision.py')}
exec(compile((p / 'verify_precision.py').read_text(),
             str(p / 'verify_precision.py'), 'exec'), ns)

checks = records = 0
for budget in range(7):
    modulus = 1 << (budget + 1)
    for residue in range(1, modulus, 2):
        decoded = ns['decode_residue'](residue, budget)
        for lift in (0, 1, 5):
            value = residue + lift * modulus
            total = 0
            word = []
            coefficient = Fraction(0)
            while True:
                numerator = 3 * value + 1
                a = (numerator & -numerator).bit_length() - 1
                if total + a > budget:
                    break
                total += a
                word.append(a)
                coefficient += Fraction(1 << total, 3 ** (len(word) + 1))
                value = numerator >> a
            assert tuple(word) == decoded['word']
            checks += 1
            assert coefficient == decoded['coefficient']
            checks += 1
            assert a >= decoded['next_valuation_min']
            checks += 1
            records += 1
assert (records, checks) == (381, 1143)
print({'records': records, 'assertions': checks, 'status': 'passed'})
PY
~~~

This snippet was executed during the review and passed. It does not
rewrite the author receipt and is not part of the primary aggregate.

## Final reviewed SHA-256 bindings

All paths below are relative to the new component's precision directory.

| File | SHA-256 |
| --- | --- |
| PRECISION_STOPPED_CARRY.md | 0d86f0cbc36890359ad7fe56486c55907c9ff7cb7a32ad43480c2d957073e7f3 |
| report_fragment.tex | fb745f04669289c4ef5ffd5424355895cd9192aa81777e3c89dfcd3e57d14414 |
| verify_precision.py | 8bbddd2c882b833edf3e6088b2c40bedae7804522e3e7ad26205550682360eed |
| validation.json | 953e382fca73d1665490e4847848d30c9a37a31380b3882f8112ebaaff70c43a |

The receipt records 840 assertions and eight verified dependency bindings.
The separate reviewer oracle records 1,143 assertions as described above.

