"""Independent finite source-catalogue audit for the q>=1 direct-tail proof.

The marker is eleven bits long. The finite pumped-word window set below
contains every eleven-bit window of (110)^v SEED_TAIL 0^e for arbitrary
nonnegative v,e: a window is periodic, internal to the seed, across one
of its two boundaries, or all zeros. The fixed seed exceeds eleven bits,
so no window crosses both boundaries. This is an exhaustive symbolic
finite reduction, not a sampled upper bound on the pump parameters.
"""

import hashlib
import json
from pathlib import Path
import re

from collatz_ordinal.arithmetic.certificates import affine_word
from collatz_ordinal.switching_families.families import seed_suffix_transfers
from collatz_ordinal.transport.transport import SEED_TAIL


def audit() -> dict:
    marker = '11111010010'
    child = '10010'
    width = len(marker)
    words = tuple(item.transport.certificate.word for item in seed_suffix_transfers())
    odd_words = tuple(word for word in words if word.startswith('1'))
    assert all(word.endswith('00') for word in odd_words)
    assert all(3 ** affine_word(word).odd_steps < 1 << len(word)
               for word in odd_words)
    assert all(marker not in word for word in words)

    periodic = '110' * (width + 1)
    assert len(SEED_TAIL) >= width
    windows = {periodic[start:start + width] for start in range(3)}
    windows.update(SEED_TAIL[start:start + width]
                   for start in range(len(SEED_TAIL) - width + 1))
    windows.update(periodic[-left:] + SEED_TAIL[:width - left]
                   for left in range(1, width))
    windows.update(SEED_TAIL[-left:] + '0' * (width - left)
                   for left in range(1, width))
    windows.add('0' * width)
    assert all(len(window) == width for window in windows)
    assert marker not in windows
    zero_blocks = len(re.findall('0{2,}', SEED_TAIL))
    assert zero_blocks >= 2

    child_comparable = sorted(word for word in words
                              if word.startswith(child) or child.startswith(word))
    assert child_comparable == ['100']
    return {
        'scope': 'Exhaustive finite catalogue and symbolic pumped-window premises; no orbit coverage claim.',
        'bank_word_count': len(words),
        'odd_bank_word_count': len(odd_words),
        'largest_bank_word_length': max(map(len, words)),
        'bank_words_sha256': hashlib.sha256(('\n'.join(words) + '\n').encode()).hexdigest(),
        'marker': marker,
        'marker_width': width,
        'bank_contains_marker': False,
        'all_odd_bank_words_end_00': True,
        'all_odd_bank_words_have_contracting_slope': True,
        'pumped_window_count': len(windows),
        'pumped_windows_contain_marker': False,
        'seed_separate_multiple_zero_blocks': zero_blocks,
        'bridge_child_prefix': child,
        'child_prefix_comparable_bank_words': child_comparable,
        'reproduction': 'python3 -m collatz_ordinal.cycle12_review.catalogue_probe',
    }


if __name__ == '__main__':
    result = audit()
    Path(__file__).with_name('catalogue_probe_results.json').write_text(
        json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))
