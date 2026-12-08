#!/usr/bin/env python3
"""Exact finite controls for shallow-return prime-support accounting.

The published Beukers--Schlickewei and Rhin theorems are not proved or
numerically verified here. No full-horizon residual survivor is assumed
to exist or constructed by these controls.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COUNTS = {}


def check(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] = COUNTS.get(category, 0) + 1


def compositions(total):
    if total == 0:
        yield ()
        return
    for first in range(1, total + 1):
        for tail in compositions(total - first):
            yield (first,) + tail


def numerator(word):
    d = len(word)
    partial = 0
    result = 0
    for i, a in enumerate(word):
        result += 3 ** (d - 1 - i) * 2 ** partial
        partial += a
    return result


def valuation2(value):
    return (value & -value).bit_length() - 1


def replay(source, word):
    y = source
    for a in word:
        top = 3 * y + 1
        check(valuation2(top) == a, 'full_odd_source_replay')
        y = top // 2 ** a
        check(y > 0 and y % 2 == 1, 'positive_odd_checkpoint')
    return y


word_count = 0
nonzero_words = 0
for total in range(1, 13):
    level_count = 0
    for word in compositions(total):
        word_count += 1
        level_count += 1
        d = len(word)
        b = numerator(word)
        defect = b + 2 ** total - 3 ** d
        recurrence_defect = 0
        partial = 0
        for a in word:
            recurrence_defect = 3 * recurrence_defect + 2 ** partial * (2 ** a - 2)
            partial += a
        check(defect == recurrence_defect, 'defect_recurrence')
        check(defect >= 0 and (defect == 0) == all(a == 1 for a in word), 'zero_defect_classification')
        modulus = 2 ** (total + 1)
        residue = ((2 ** total - b) * pow(3 ** d, -1, modulus)) % modulus
        check(residue % 2 == 1, 'terminal_odd_source_residue')
        source = residue + modulus * 2 ** 16
        endpoint = replay(source, word)
        check(2 ** total * endpoint == 3 ** d * source + b, 'actual_affine_identity')
        check(2 ** total * (endpoint + 1) - 3 ** d * (source + 1) == defect, 'shifted_return_identity')
        if defect:
            nonzero_words += 1
            a_coef, b_coef = F(2 ** total, defect), F(-3 ** d, defect)
            transformed = (a_coef * (endpoint + 1), b_coef * (source + 1))
            check(sum(transformed) == 1, 'coefficient_coset_embedding')
            check(transformed[0] != 0 and transformed[1] != 0, 'nonzero_unit_coordinates')
        else:
            check(F(endpoint + 1, source + 1) == F(3, 2) ** d, 'zero_run_multiplier')
    check(level_count == 2 ** (total - 1), 'positive_word_count')
check(word_count == 2 ** 12 - 1, 'positive_word_count')

# Abstract selected chains: 0=zero short edge, 1=nonzero short edge,
# 2=long edge. Every retained zero run must have at most six edges.
chain_cases = 0
for length in range(10):
    for edges in product(range(3), repeat=length):
        longest = run = 0
        for edge in edges:
            run = run + 1 if edge == 0 else 0
            longest = max(longest, run)
        if longest > 6:
            continue
        chain_cases += 1
        e = length + 1
        f = edges.count(1)
        long_count = edges.count(2)
        check(e <= 7 * (1 + f + long_count), 'selected_chain_accounting')
check(3 ** 7 > 17 * 2 ** 7, 'uniform_integer_certificates')
check(3 ** 255 < 2 ** 405, 'uniform_integer_certificates')

# Every possible shallow-return division total in the stated finite
# length range is tested by integer powers, without floating logarithms.
total_controls = 0
maximum_short_total = 0
for d in range(1, 256):
    for total in range(1, 2 * d + 5):
        if 3 ** d < 16 * 2 ** total and 2 ** total < 16 * 3 ** d:
            total_controls += 1
            maximum_short_total = max(maximum_short_total, total)
            check(total <= 408, 'shallow_return_total')
check(maximum_short_total == 408, 'short_total_boundary')
check(3 ** 256 < 16 * 2 ** 409 and 2 ** 409 < 16 * 3 ** 256, 'short_total_boundary')

occupation_a = F(233093, 9000000)
occupation_b = F(21603677, 1000000)
slope = occupation_a / 7 - F(3, 1024)
intercept = occupation_b / 7 + 1
check(slope == F(110909, 144000000), 'rational_constants')
check(intercept == F(28603677, 7000000), 'rational_constants')
check(slope > F(1, 2000), 'rational_constants')
margin = (slope - F(1, 2000)) * 20000 - intercept
check(margin == F(83020657, 63000000) and margin > 0, 'rational_constants')
for m in range(64, 50001):
    d = (3 * m) // 4
    e_min = max(0, (233093 * m - 194433093) // 9000000 + 1)
    # The preceding integer numerator is 9,000,000 times (a*m-b).
    check(e_min == max(0, (occupation_a * m - occupation_b).__floor__() + 1), 'occupation_rounding')
    f_min = max(0, (e_min + 6) // 7 - 1 - (d - 1) // 256)
    check(F(f_min) > slope * m - intercept, 'finite_count_bound')
    if m >= 20000:
        check(2000 * f_min > m, 'finite_cutoff')

check(8 * (2 * 7 + 1) + 8 == 16 * 7 + 16, 'rank_formula')
check(408 + 16 == 424, 'rank_formula')
check(3 ** 2 > 2 ** 3 and 500 < 2 ** 9, 'uniform_integer_certificates')
for r in range(4, 65):
    power = 3 ** r
    l_value = 2 * power + 1
    m = (17 * l_value) // 8 - 16
    check(m == 4 * power - 14 + (2 * power + 1) // 8, 'residual_size_identity')
    check(m >= 4 * power, 'residual_size_lower_bound')
    if r >= 8:
        check(m >= 27870 and m > 20000, 'residual_size_cutoff')
for r in range(4, 10001):
    s_min = max(0, (3 * r - 866) // 32 + 1)
    if r >= 834:
        check(s_min >= r // 16, 'prime_support_rounding')
    if r < 8:
        check(s_min == 0, 'prime_support_rounding')
for s in range(1001):
    first_r = (32 * s + 866 + 2) // 3
    check(first_r >= 8, 'conditional_exclusion_threshold')
    check((3 * first_r - 866) // 32 + 1 > s, 'conditional_exclusion_threshold')
    check(3 * (first_r - 1) < 32 * s + 866, 'conditional_exclusion_threshold')

# Base member only: this is guarded up to index215 and fails the barrier
# at216. It is not a full-horizon survivor and is not used to infer one.
r_value = 4
l_value = 2 * 3 ** r_value + 1
n_value = (17 * l_value) // 8
target = 2 ** l_value - 1
y = (3 ** (l_value + 2) + 13) // 128
states = [y]
sums = [0]
valuations = []
shallow = []
first_failure = None
for i in range(1, n_value + 1):
    top = 3 * y + 1
    a = valuation2(top)
    y = top // 2 ** a
    valuations.append(a)
    sums.append(sums[-1] + a)
    states.append(y)
    u = (3 ** (l_value + i + 2)).bit_length() - 1 - l_value - 7
    if sums[i] > u:
        first_failure = i
        break
    check(y >= target, 'base_guarded_state')
    if i > 16 and u - sums[i] <= 3:
        shallow.append(i)
        check(y < 17 * target, 'base_shallow_interval')
check(first_failure == 216, 'base_barrier_failure')
base_returns = []
for start, end in zip(shallow, shallow[1:]):
    word = tuple(valuations[start:end])
    d, total = len(word), sum(word)
    b = numerator(word)
    defect = b + 2 ** total - 3 ** d
    check(2 ** total * (states[end] + 1) - 3 ** d * (states[start] + 1) == defect, 'base_return_identity')
    check((defect == 0) == all(a == 1 for a in word), 'base_zero_classification')
    check(states[start] != states[end], 'base_distinct_returns')
    base_returns.append({'start': start, 'end': end, 'word': list(word), 'defect': defect})

dependencies = [
    HERE / 'SHALLOW_PRIME_SUPPORT.md',
    Path(__file__).resolve(),
    HERE.parent / 'dynamics/ORDER_RIGIDITY_AND_RETURNS.md',
    ROOT / 'research_directions/switch-defect-continuation-2026-12-08/occupation/OCCUPATION_SPAN_VARIATION.md',
    ROOT / 'research_directions/switch-defect-continuation-2026-12-08/INTERRUPTED_ENVELOPES.md',
]
receipt = {
    'status': 'passed',
    'assertions': sum(COUNTS.values()),
    'checks_by_category': COUNTS,
    'positive_words': word_count,
    'nonzero_defect_words': nonzero_words,
    'selected_chain_controls': chain_cases,
    'shallow_return_total_controls': total_controls,
    'rational_count_slope': str(slope),
    'rational_count_intercept': str(intercept),
    'cutoff_margin_at_m_20000': str(margin),
    'base_actual_control': {
        'r': 4, 'first_barrier_failure': first_failure,
        'shallow_indices': shallow, 'returns': base_returns,
        'full_horizon_survivor': False,
    },
    'published_unit_input': {
        'authors': 'F. Beukers and H. P. Schlickewei',
        'title': 'The equation x+y=1 in finitely generated groups',
        'publication': 'Acta Arithmetica 78 (1996), 189–199',
        'doi': '10.4064/aa-78-2-189-199',
        'theorem': '1.1',
        'bound': '2^(8*rho+8) for rank rho; coefficient pair raises rank by at most one.',
        'verified_by_finite_controls': False,
    },
    'source_sha256': {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in dependencies},
    'limitations': [
        'Uniform claims use written proofs and the published Beukers–Schlickewei theorem; finite checks do not prove that theorem.',
        'Distinctness uses the separate order-rigidity theorem and its retained Rhin input.',
        'No actual full-horizon central-band survivor or prime-support upper bound is constructed.',
        'Historical suites and Lean artifacts are not replayed here.',
    ],
}
output = HERE / 'source_support_receipt.json'
output.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'status': receipt['status'], 'assertions': receipt['assertions'], 'positive_words': word_count, 'selected_chain_controls': chain_cases, 'receipt': str(output.relative_to(ROOT))}))
