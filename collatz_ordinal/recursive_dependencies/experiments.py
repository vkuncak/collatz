"""Small exact witnesses for the recursive proof and symbolic guard compiler."""
import json
from pathlib import Path

from .guards import DyadicGuard, compile_chain
from .ladder import (
    MonotoneLadderFamily, compile_actual_odd_ladder, compile_nested_ladder,
    ladder_certificate, replay_ladder, lift_prefix_into_ladder,
)
from .dependency import Call, check_dependency


def main():
    seeds = {
        '159': ('11111011111000', 159),
        '1819': ('110111111111110100111111011100101010110100101101100001', 1819),
    }
    lifted = []
    for name, (prefix, seed) in seeds.items():
        family = MonotoneLadderFamily.from_seed(prefix, seed)
        for t in (3, 4, 6, 12):
            result = family.certificate(t)
            certificate = result['certificate']
            lifted.append({'seed': name, 'parameter': t, 'guard': result['guard'].as_dict(),
                           'steps': certificate.steps, 'word': certificate.word,
                           'least_endpoint': (3 ** certificate.odd_steps * certificate.least
                                              + certificate.offset) // (1 << certificate.steps)})

    nested = []
    for t, h in ((0, 59), (1, 59), (2, 60), (4, 59), (60, 60)):
        result = compile_nested_ladder(t, h)
        certificate = result['certificate']
        n = certificate.least
        nested.append({'t': t, 'h': h, 'guard': result['guard'].as_dict(),
                       'steps': certificate.steps, 'predicted_minimum_tier': t + 1,
                       'least_endpoint': (3 ** certificate.odd_steps * n + certificate.offset)
                                         // (1 << certificate.steps)})

    needed = []
    for h in (6, 7, 10, 20, 59):
        certificate = compile_actual_odd_ladder(h)['certificate']
        n = certificate.least
        a = (n + 1) // (1 << h)
        entry = (3 ** h * a - 1) // 2
        checkpoint = entry
        for _ in range(h):
            checkpoint = (3 * checkpoint + 1) // 4
        numerator = (9 ** h - 2 * 8 ** h) * a + 4 ** (h + 1) - 3 ** (h + 1)
        assert numerator == (checkpoint - n) * (2 * 4 ** h)
        assert checkpoint > n
        needed.append({'h': h, 'least': n, 'entry': entry,
                       'checkpoint_after_h_tail_calls': checkpoint,
                       'still_above_original_target': True})

    broad = lift_prefix_into_ladder(seeds['159'][0], 3)['certificate']
    huge_input = 159 + (1 << 81)
    assert broad.residue == huge_input % (1 << broad.depth)
    fixed = compile_chain(seeds['159'][0], (ladder_certificate(3)['certificate'],),
                          required_input=huge_input)
    failed_small = compile_chain('11101001', ())
    parent, child = Call('resolve', 3, 159), Call('drain', 3, 1 << 1000, 159)
    assert check_dependency(parent, child)

    result = {
        'scope': 'exact finite witnesses plus separately proved uniform theorems; no orbit-search bound',
        'seed_lifts': lifted,
        'nested_hierarchy_classes': nested,
        'necessary_tail_calls': needed,
        'recursive_ladder_example': replay_ladder(1 + (1 << 24) * 19),
        'symbolic_guard_precision': {
            'input': huge_input, 'input_bit_length': huge_input.bit_length(),
            'compiler_depth': fixed['certificate'].depth,
            'compiler_least': fixed['certificate'].least,
            'point_lift_minimum_depth': huge_input.bit_length(),
        },
        'original_target_negative_control': {
            'word': '11101001', 'excluded_start': 7,
            'derived_guard': failed_small['guard'].as_dict(),
            'required_input_7_is_rejected': not failed_small['guard'].contains(7),
        },
        'dependency_rank_growth_control': {
            'resolve_stage': 7, 'resolve_argument': 159,
            'drain_stage': 6, 'drain_argument_bit_length': (1 << 1000).bit_length(),
            'rank_decreases': True,
        },
    }
    target = Path(__file__).with_name('results.json')
    target.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'saved': str(target), 'seed_lifts': len(lifted),
                      'nested_classes': len(nested), 'necessary_work_examples': len(needed)}))


if __name__ == '__main__':
    main()
