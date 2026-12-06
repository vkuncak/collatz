"""Exact witnesses for structural parsing, adaptive tiers, and DAG checking."""
import json
from pathlib import Path

from collatz_ordinal.adaptive_families.families import phase_ladder_family, recommended_tail, reset_obstruction
from collatz_ordinal.repeated_transfer.closure import resolve
from .parser import recognize, select_certificate
from .program import check_program, family_program


def main():
    recognized = []
    for phases in ((), (3,), (2, 3, 4), (5, 2, 3, 6), (3,) * 20, (2, 3) * 30):
        h = recommended_tail(phases)
        direct = phase_ladder_family(phases, h).transport.certificate
        parsed = recognize(direct.least)
        assert parsed.accepted
        data = parsed.as_dict()
        data.update({'represented_steps': parsed.program.steps,
                     'program_nodes': len(parsed.program.nodes),
                     'input_bit_length': direct.least.bit_length(),
                     'guard_depth': direct.depth, 'guard_residue': direct.residue,
                     'least_endpoint': (3 ** direct.odd_steps * direct.least + direct.offset)
                                       // (1 << direct.steps)})
        recognized.append(data)

    hierarchy = []
    for t in (1, 2, 3):
        direct = phase_ladder_family((3,) * t, 59).transport.certificate
        n = direct.least
        lower, upper = resolve(n, t), resolve(n, t + 1)
        assert lower.selection.status == 'coverage_gap' and upper.selection.status == 'certified'
        hierarchy.append({'phase_length': 3, 'repetitions': t, 'h': 59,
                          'input': n, 'tier_before': t, 'status_before': lower.selection.status,
                          'tier_after': t + 1, 'status_after': upper.selection.status,
                          'public_selector': select_certificate(n).status})

    resets = []
    for j in (1, 2, 3, 10, 11, 30):
        obstruction = reset_obstruction(j)
        parsed = recognize(obstruction['start'])
        assert not parsed.accepted
        resets.append({**obstruction, 'parser_status': parsed.status, 'parser_reason': parsed.reason,
                       'parsed_phases': list(parsed.phase_lengths), 'phase_reads': parsed.phase_reads})

    compressed = family_program((3,) * 100, 1200)
    checked = check_program(compressed)
    preservation = []
    for n in (1, 159, 327, 1819, 116507):
        before, after = resolve(n, 3).selection, select_certificate(n)
        assert before == after
        preservation.append({'input': n, 'status': after.status, 'source': after.source,
                             'same_as_previous_level_three': True})

    data = {
        'scope': 'proved total recognizer for an explicit guarded grammar; coverage remains partial',
        'recognized_families': recognized,
        'new_shape_hierarchy_separation': hierarchy,
        'raw_grammar_reset_complement': resets,
        'preserved_previous_successes': preservation,
        'compressed_example': {
            'phase_lengths': {'value': 3, 'repetitions': 100}, 'h': 1200,
            'nodes': [node.__dict__ for node in compressed.nodes],
            'node_count': len(compressed.nodes), 'represented_steps': compressed.steps,
            'guard_depth': compressed.depth, 'input_bit_length': compressed.least.bit_length(),
            'accepted_without_expansion': checked.accepted,
            'ordinary_integer_guard_size_is_not_constant': True,
        },
    }
    path = Path(__file__).with_name('results.json')
    path.write_text(json.dumps(data, indent=2) + '\n')
    print(json.dumps({'saved': str(path), 'recognized_families': len(recognized),
                      'new_shape_tier_checks': len(hierarchy), 'reset_gaps': len(resets),
                      'compressed_nodes': len(compressed.nodes), 'represented_steps': compressed.steps}))


if __name__ == '__main__':
    main()
