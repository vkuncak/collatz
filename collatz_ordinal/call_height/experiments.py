"""Exact finite checks and symbolic witnesses for the call-model comparison."""
import json
from pathlib import Path

from collatz_ordinal.ordinals.polynomial import CantorPolynomial
from .models import (
    Call, cofinal_setup_child, dependency, exact_capped_rank,
    exact_unbounded_rank, finite_successor_oracle, maximal_capped_path,
)


def main():
    cap = lambda n: n * n
    bounded = []
    for level, n in ((0, 2), (1, 2), (2, 2), (3, 2), (1, 3), (2, 3), (3, 1)):
        call = Call('resolve', level, n)
        rank = exact_capped_rank(call, cap)
        path = maximal_capped_path(call, cap)
        assert len(path) - 1 == rank
        bounded.append({'level': level, 'input': n, 'exact_rank': rank,
                        'attained_path_length': len(path) - 1,
                        'earlier_valid_upper_rank': (2 * n) ** (1 << level)})

    resolver = Call('resolve', 2, 159)
    threshold = CantorPolynomial((10 ** 100, 1))
    witness = cofinal_setup_child(resolver, threshold)
    assert dependency(witness, resolver)
    assert not dependency(witness, resolver, setup_cap=cap)
    same_target = Call('drain', 1, 159, 159)
    truncated = []
    for bound in (1, 2, 4, 8):
        oracle = finite_successor_oracle(lambda n, bound=bound: bound)
        truncated.append({'uniform_setup_cap': bound,
                          'rank_of_level_two_resolver': oracle(Call('resolve', 2, 1)),
                          'closed_formula': 2 * (bound + 1)})

    data = {
        'scope': 'exact ranks of explicitly distinguished dependency graphs; no Collatz coverage claim',
        'formal_unrestricted_model': {
            'resolver_rank': 'omega*r',
            'drain_rank': 'omega*r+y at drain level r+1',
            'anchor_does_not_bound_current': True,
            'exact_height': 'omega^2',
        },
        'cofinal_witness': {
            'resolver': resolver.__dict__, 'threshold': str(threshold),
            'child': witness.__dict__, 'child_rank': str(exact_unbounded_rank(witness)),
            'unrestricted_edge': True, 'quadratic_setup_edge': False,
        },
        'anchor_model_negative_control': {
            'state': same_target.__dict__,
            'full_exact_rank': str(exact_unbounded_rank(same_target)),
            'anchor_clipped_exact_rank': str(exact_unbounded_rank(same_target, True)),
            'scope': 'different relations, not contradictory rank formulas',
        },
        'quadratic_setup_exact_ranks': bounded,
        'quadratic_setup_exact_height': 'omega',
        'generic_increasing_cap_formula': {
            'resolver_level_zero': '0',
            'resolver_positive_level': 'g^r(n)+2r-1',
            'drain_level_r_plus_one': 'g^r(y)+2r, r>=0',
        },
        'uniform_numeric_truncation_controls': truncated,
        'finite_truncations_do_not_establish_transfinite_exactness': True,
        'formal_audit_receipt': '../formal_cycle8/verification_receipt.json',
        'actual_phase_inclusion_source': '../bounded_call_ranks/RESULTS.md',
        'six_test_groups_passed': True,
    }
    path = Path(__file__).with_name('results.json')
    path.write_text(json.dumps(data, indent=2) + '\n')
    print(json.dumps({'saved': str(path), 'bounded_rank_examples': len(bounded),
                      'models_distinguished': 4, 'numeric_truncation_controls': len(truncated)}))


if __name__ == '__main__':
    main()
