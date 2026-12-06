"""Reproduce the recovered clipping result against an independent finite oracle."""
import json
from pathlib import Path

from .clipping import (check_even_clip, check_phase_clip, clip_even_run,
                       clip_odd_even_phase, original_phase_certificate)


def main():
    phase_pairs = even_pairs = 0
    for start in range(3, 2048, 2):
        value, prefix = start, []
        while value % 2:
            value = (3 * value + 1) // 2
            prefix.append(value)
        while value % 2 == 0:
            value //= 2
            prefix.append(value)
        for target in range(1, start + 1):
            result = clip_odd_even_phase(start, target)
            crossing = next(((i + 1, x) for i, x in enumerate(prefix) if x < target), None)
            assert check_phase_clip(result, target)
            assert result.crossed == (crossing is not None)
            assert (result.used_steps, result.endpoint) == (crossing or (len(prefix), prefix[-1]))
            phase_pairs += 1
    for start in range(2, 2049, 2):
        value, prefix = start, []
        while value % 2 == 0:
            value //= 2
            prefix.append(value)
        for target in range(1, start + 1):
            result = clip_even_run(start, target)
            crossing = next(((i + 1, x) for i, x in enumerate(prefix) if x < target), None)
            assert check_even_clip(result, target)
            assert result.crossed == (crossing is not None)
            assert (result.used_steps, result.endpoint) == (crossing or (len(prefix), prefix[-1]))
            even_pairs += 1
    examples = []
    for start, target in ((3, 3), (7, 7), (15, 15), (15, 4), (23, 23), (95, 95), (159, 159)):
        value = clip_odd_even_phase(start, target)
        row = value.as_dict()
        if start == target:
            certificate = original_phase_certificate(start)
            row['certificate'] = certificate.as_dict() if certificate else None
        examples.append(row)
    result = {
        'scope': 'Exact phase/even-run clipping for the stated finite targets; no global coverage claim.',
        'phase_pair_domain': {'odd_start_minimum': 3, 'odd_start_maximum': 2047,
                              'targets': 'all integers from1 through the phase start'},
        'even_pair_domain': {'even_start_minimum': 2, 'even_start_maximum': 2048,
                             'targets': 'all integers from1 through the even start'},
        'phase_pairs_checked': phase_pairs, 'even_pairs_checked': even_pairs,
        'total_pairs_checked': phase_pairs + even_pairs, 'counterexamples': 0,
        'terminal_convention': 'Start1 is excluded from phase execution; the stopped map does not continue through1.',
        'examples': examples,
        'background_provenance': 'The closed formula was recovered from the scheduled-run report; these code and receipts were independently recreated in the authenticated workspace.',
        'formal_scope': 'The companion internal Lean theorem constructs least crossings; executable bit_length/division refinement is not claimed.',
        'reproduction': 'python -m collatz_ordinal.phase_clipping.experiments',
    }
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({key: result[key] for key in ('phase_pairs_checked','even_pairs_checked','total_pairs_checked','counterexamples')}, indent=2))


if __name__ == '__main__':
    main()
