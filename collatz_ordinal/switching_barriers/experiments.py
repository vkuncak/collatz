"""Replay explicit constructive examples; no broad search is performed."""
import json
from pathlib import Path
from collatz_ordinal.arithmetic.certificates import affine_word
from collatz_ordinal.obligations.pumps import collapse
from .dictionary import (
    blocks, coupling, signed_v2, common_center_rank, common_center_step,
    switch_guard, reset_witness, collision_witness, exact_valuation_vector,
)


def main():
    common = []
    cases = [
        (('1', '11', '111'), (1 << 30) - 1, ['111', '1', '11'] * 5),
        (('110', '110110', '110110110'), (1 << 36) - 5,
         ['110110110', '110', '110110'] * 2),
    ]
    for words, start, schedule in cases:
        n, events = start, []
        for word in schedule:
            event = common_center_step(words, word, n)
            events.append(event)
            n = event['endpoint']
        common.append({'dictionary': words, 'start': start,
                       'initial_rank': common_center_rank(words, start),
                       'endpoint': n, 'final_rank': common_center_rank(words, n),
                       'events': events})
    resets = [reset_witness('110', '101', count) for count in (1, 2, 3, 10, 40)]
    collision = collision_witness(('110', '101', '011', '111'), '110', '101', 4331)
    dictionary = blocks(('110', '101', '011', '111'))
    geometry = [{'first': p.word, 'second': q.word, 'coupling': coupling(p, q),
                 'valuation': signed_v2(coupling(p, q))}
                for i, p in enumerate(dictionary) for q in dictionary[i + 1:]]
    prefix = ('110' + '101') * 13
    affine = affine_word(prefix)
    start = affine.residue + (1 << affine.steps)
    n, phases = start, []
    for word in ['110', '101'] * 12:
        phase = collapse(word, n)
        assert phase.repeats == 1
        phases.append(phase.as_dict())
        n = phase.endpoint
    result = {
        'scope': 'Restricted expanding-block dictionaries; no global Collatz termination or infinite positive execution is asserted.',
        'common_center_exact_bound_examples': common,
        'unbounded_reset_family_samples': resets,
        'valuation_vector_collision': collision,
        'prefix_free_pair_geometry': geometry,
        'long_finite_alternation': {'start': start, 'endpoint': n, 'phases': phases,
                                  'phase_count': len(phases), 'shortcut_steps': sum(p['shortcut_steps'] for p in phases),
                                  'initial_vector': exact_valuation_vector(('110', '101'), start),
                                  'final_vector': exact_valuation_vector(('110', '101'), n)},
    }
    path = Path(__file__).with_name('results.json')
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'output': str(path), 'common_center_cases': len(common),
                      'reset_samples': len(resets), 'collision_states': collision['states'],
                      'long_finite_phases': len(phases)}, indent=2))


if __name__ == '__main__':
    main()
