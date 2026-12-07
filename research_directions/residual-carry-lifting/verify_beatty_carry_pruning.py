#!/usr/bin/env python3
"""Exact controls for BEATTY_CARRY_PRUNING.md; no floating-point decisions."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import time


COUNTS = Counter()


def require(test, name):
    if not test:
        raise AssertionError(name)
    COUNTS[name] += 1


def v2(value):
    return (value & -value).bit_length() - 1


def floor_fraction(value):
    return value.numerator // value.denominator


def ceil_fraction(value):
    return -((-value.numerator) // value.denominator)


def rotator_integer_multiple(k):
    """2^{-fractional_part(k log_2 3)}, using only integer powers."""
    if k >= 0:
        power = 3**k
        return Fraction(1 << (power.bit_length() - 1), power)
    power = 3**(-k)
    return Fraction(power, 1 << power.bit_length())


def rotation_checks():
    maxima = [Fraction(0)]
    locations = [None]
    breakpoint_values = {}
    for length in range(1, 13):
        values = [
            sum((rotator_integer_multiple(j - t) for j in range(length)), Fraction())
            for t in range(length)
        ]
        maxima.append(max(values))
        locations.append(values.index(max(values)))
        breakpoint_values[str(length)] = [str(value) for value in values]
        for t, value in enumerate(values):
            require(value <= maxima[-1], "rotation_breakpoint_maximum")
    require(maxima[12] == Fraction(2349463, 262144), "rotation_twelve_exact_maximum")
    require(maxima[12] < 9, "rotation_twelve_below_nine")
    require(locations[12] == 11, "rotation_twelve_maximum_location")
    floors = [(3**j).bit_length() - 1 for j in range(13)]
    require(floors == [0, 1, 3, 4, 6, 7, 9, 11, 12, 14, 15, 17, 19],
            "rotation_floor_list")
    for u in range(1, 12):
        require(floors[u] + floors[12-u] == 18, "rotation_complementary_floors")
    require(3**12 > 2**19, "rotation_monotone_breakpoint_ratio")
    values12 = [Fraction(value) for value in breakpoint_values["12"]]
    for left, right in zip(values12, values12[1:]):
        require(left < right, "rotation_twelve_breakpoints_increase")
    remainder_values = [1 + maxima[t] - Fraction(3*(t+1), 4) for t in range(12)]
    require(max(remainder_values) == Fraction(5, 9), "rotation_sharp_remainder_constant")
    require([i for i, value in enumerate(remainder_values) if value == Fraction(5, 9)]
            == [3, 4], "rotation_remainder_maximum_locations")
    for q in range(10):
        for t in range(12):
            n = 12*q+t+1
            require(1 + q*maxima[12]+maxima[t] <= Fraction(3*n, 4)+Fraction(5, 9),
                    "rotation_block_remainder_majorant")
    return maxima, {
        "maxima_t_0_through_12": [str(value) for value in maxima],
        "maximizer_locations_t_0_through_12": locations,
        "twelve_breakpoint_values": breakpoint_values["12"],
        "remainder_maximum": "5/9",
    }


def compositions(total, parts, prefix=()):
    if parts == 1:
        yield prefix+(total,)
        return
    for first in range(1, total-parts+2):
        yield from compositions(total-first, parts-1, prefix+(first,))


def formal_maximum_checks():
    cases = words = 0
    # Synthetic coefficient anchors test the general fixed-total maximization.
    # They are not asserted to be residual sources or actual paths.
    for A in range(1, 7):
        for T0 in range(1, (3**A).bit_length()):
            for n in range(1, 6):
                U = [(3**(A+i)).bit_length()-1-T0 for i in range(n+1)]
                require(U[0] >= 0, "formal_anchor_initial_barrier")
                for s in range(n, U[n]+1):
                    observed = None
                    count = 0
                    for a in compositions(s, n):
                        S = B = 0
                        feasible = True
                        for i, exponent in enumerate(a, 1):
                            B = 3*B+(1 << S)
                            S += exponent
                            if S > U[i]:
                                feasible = False
                                break
                        if feasible:
                            observed = B if observed is None else max(observed, B)
                            count += 1
                    V = [0]+[min(U[i], s-n+i) for i in range(1, n+1)]
                    predicted = sum(3**(n-1-i)*(1 << V[i]) for i in range(n))
                    require(V[n] == s and all(V[i] > V[i-1] for i in range(1, n+1)),
                            "formal_maximizer_positive_composition")
                    require(observed == predicted, "formal_fixed_total_exact_maximum")
                    require(count > 0, "formal_barrier_class_nonempty")
                    cases += 1
                    words += count
    return {"anchor_exponents": [1, 6], "odd_counts": [1, 5],
            "fixed_total_classes": cases, "feasible_words_enumerated": words}


def exact_max_numerator(A, T0, n, s):
    B = 0
    power = 3**A
    for i in range(n):
        if i == 0:
            S = 0
        else:
            U = power.bit_length()-1-T0
            S = min(U, s-n+i)
        B = 3*B+(1 << S)
        power *= 3
    return B


def actual_residual_checks(maxima):
    summaries = []
    witnesses = {}
    for r in range(1, 8):
        L = 2*3**r+1
        N = (1 << L)-1
        c = 29 if r % 2 else 13
        H = (3**(L+2)+c)//64
        b = v2(H)
        z = H >> b
        T0 = L+6+b
        A = L+2
        n_target = 17*L//8
        require((H << 6) == 3**A+c, "residual_source_formula")
        require(z % 2 == 1, "residual_normalized_odd_source")
        if z < N:
            summaries.append({"r": r, "L": L, "b": b,
                              "normalization_descends": True})
            continue
        y = z
        s = B = 0
        tail3 = 1
        total3 = 3**A
        barrier_B = 0
        eta = Fraction(1 << T0, 3**A)
        all_survive = True
        vals = []
        states = [y]
        selected_caps = 0
        for n in range(1, n_target+1):
            previous = y
            v = 3*y+1
            a = v2(v)
            y = v >> a
            B = 3*B+(1 << s)
            s += a
            tail3 *= 3
            total3 *= 3
            vals.append(a)
            states.append(y)
            require(tail3*z+B == (y << s), "actual_affine_identity")
            require((B-(1 << s)+tail3*z) % (1 << (s+1)) == 0,
                    "actual_full_source_filter")
            require((3*previous+1) == (y << a) and y % 2,
                    "actual_exact_valuation")
            # Check every intermediate shortcut state in the current block.
            intermediate = (3*previous+1) >> 1
            block_survives = previous >= N
            for step in range(a):
                block_survives &= intermediate >= N
                if step+1 < a:
                    intermediate >>= 1
            require(block_survives == (previous >= N and y >= N),
                    "odd_guards_equal_all_shortcut_guards")
            all_survive &= block_survives
            if r >= 4 and all_survive:
                U = total3.bit_length()-1-T0
                require(s <= U, "actual_survivor_integer_barrier")
                require((1 << (T0+s)) < total3, "actual_survivor_original_coefficient")
                if n == 1:
                    barrier_B = 1
                else:
                    U_previous = (total3//3).bit_length()-1-T0
                    barrier_B = 3*barrier_B+(1 << U_previous)
                require(B <= barrier_B, "actual_unrestricted_barrier_offset_cap")
                q, t = divmod(n-1, 12)
                rotation_sum_cap = q*maxima[12]+maxima[t]
                # F <= Gamma/3 (eta + rotation_sum_cap), denominator-free.
                capden = rotation_sum_cap.denominator
                capnum = rotation_sum_cap.numerator
                require((1 << T0)*capden*B <=
                        (1 << T0)*capden*(tail3//3)+(total3//3)*capnum,
                        "actual_rotation_offset_cap")
                # F < Gamma(n/4+5/27), denominator-free.
                require(108*(1 << T0)*B < total3*(27*n+20),
                        "actual_closed_offset_cap")
                near = total3 < (4 << (T0+s))
                if near or n & (n-1) == 0:
                    maxB = exact_max_numerator(A, T0, n, s)
                    require(B <= maxB, "actual_fixed_total_offset_cap")
                    selected_caps += 1
            if (r, n) in [(2, 13), (5, 660)]:
                M = Fraction(tail3*z, 1 << s)
                F = Fraction(B, 1 << s)
                flo = floor_fraction(M)
                Ystar = 2*((flo+1)//2)+1
                delta = Ystar-M
                J = (y-Ystar)//2
                require(all_survive and N < M < 2*N and J == 0,
                        "actual_near_crossing_zero_carry_witness")
                require(F == delta+2*J, "actual_terminal_carry_identity")
                witnesses[str(r)] = {"r": r, "L": L, "N": str(N),
                    "n": n, "s": s, "b": b, "source": str(z),
                    "endpoint": str(y), "Ystar": str(Ystar), "J": J,
                    "lambda_source": str(M), "offset": str(F),
                    "all_original_target_guards": True,
                    "lambda_source_over_N_display_only": float(M/N)}
                if r == 2:
                    witnesses[str(r)]["valuations"] = vals.copy()
                    witnesses[str(r)]["odd_checkpoints"] = states.copy()
            if not all_survive:
                summaries.append({"r": r, "L": L, "b": b,
                    "normalization_descends": False,
                    "first_odd_checkpoint_descent_n": n,
                    "first_odd_checkpoint_descent_total": s,
                    "objective_n": n_target,
                    "surviving_prefixes_checked": n-1,
                    "selected_fixed_total_caps_checked": selected_caps})
                break
        else:
            summaries.append({"r": r, "L": L, "b": b,
                              "survived_objective": all_survive})
    return {"residual_indices": [1, 7], "summaries": summaries, "witnesses": witnesses}


def candidate_carry_tables(maxima):
    rows = []
    for r in range(4, 8):
        L = 2*3**r+1
        N = (1 << L)-1
        c = 29 if r % 2 else 13
        H = (3**(L+2)+c)//64
        b = v2(H)
        z = H >> b
        n = 17*L//8
        A = L+2
        K = A+n
        T0 = L+6+b
        U = (3**K).bit_length()-1-T0
        require(n <= 3*L-2, "target_within_proved_odd_count_budget")
        require(Fraction(3**A, 1 << T0) > 1, "table_initial_coefficient_survives")
        require(4*L-b-U == 5*L+6-((3**K).bit_length()-1),
                "exact_minimum_deficiency_cancels_normalization")
        for depth in [0, 1, 2]:
            s = U-depth
            require(s >= n, "candidate_total_positive_composition_range")
            Gamma = Fraction(3**K, 1 << (T0+s))
            M = Fraction(3**n*z, 1 << s)
            flo = floor_fraction(M)
            Ystar = 2*((flo+1)//2)+1
            delta = Ystar-M
            require(0 < delta < 2, "candidate_exact_terminal_phase")
            require(M == Gamma*(N+1)*Fraction(3**A+c, 3**A),
                    "candidate_source_and_original_coefficient_relation")
            eta = Fraction(1 << T0, 3**A)
            q, t = divmod(n-1, 12)
            fixed = Fraction(exact_max_numerator(A, T0, n, s), 1 << s)
            rotation = Gamma*(eta+q*maxima[12]+maxima[t])/3
            closed = Gamma*(Fraction(n, 4)+Fraction(5, 27))
            Cnew = min(fixed, rotation)
            require(Cnew < closed, "candidate_exact_cap_below_closed_cap")
            Jnew = floor_fraction((Cnew-delta)/2)
            Jclosed = ceil_fraction((closed-delta)/2)-1
            require(Jnew <= Jclosed, "candidate_strict_carry_rounding")
            # Rigorous enclosure of old cap; avoids huge rational powers.
            # nx <= (1+x)^n-1 <= nx/(1-nx), x=1/(3N), nx<1.
            old_low = M*Fraction(n, 3*N)
            old_high = M*Fraction(n, 3*N-n)
            Jold_low = floor_fraction((old_low-delta)/2)
            Jold_high = floor_fraction((old_high-delta)/2)
            require(Jold_low == Jold_high, "old_carry_cap_integer_certified_by_enclosure")
            require(Jnew < Jold_low, "candidate_old_upper_carries_strictly_removed")
            require(Gamma > 2**depth and Gamma < 2**(depth+1),
                    "candidate_depth_coefficient_interval")
            rows.append({"r": r, "L": L, "n": n, "b": b,
                "depth_below_terminal_barrier": depth, "s": s,
                "minimum_deficiency": 4*L-b-U,
                "old_max_J": Jold_low,
                "new_exact_max_J": Jnew,
                "new_closed_max_J": Jclosed,
                "old_count": max(0, Jold_low+1),
                "new_exact_count": max(0, Jnew+1),
                "removed_upper_carries": Jold_low-Jnew,
                "coefficient_display_only": float(Gamma)})
    return rows


def main():
    start = time.monotonic()
    require(3*((1 << 163)-1) > (1 << 44)*163**15,
            "crossing_budget_base_L_163")
    require(164**15 < 2*163**15, "crossing_budget_monotonicity_base")
    maxima, rotation = rotation_checks()
    formal = formal_maximum_checks()
    actual = actual_residual_checks(maxima)
    tables = candidate_carry_tables(maxima)
    script = Path(__file__).resolve()
    receipt = {"status": "passed", "driver": script.name,
        "driver_sha256": sha256(script.read_bytes()).hexdigest(),
        "baseline_repository_head": "414e3d2091256d04c2d472742b7e3b8c0ae123d6",
        "scope": "Exact controls for a reduced upper carry window, not universal carry exclusion.",
        "checks": dict(sorted(COUNTS.items())), "total_assertions": sum(COUNTS.values()),
        "rotation": rotation, "formal_maximum": formal,
        "actual_residual_audit": actual, "near_boundary_candidate_windows": tables,
        "runtime_seconds": time.monotonic()-start}
    destination = script.with_name("beatty_carry_pruning_receipt.json")
    destination.write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({"status": receipt["status"], "total_assertions": receipt["total_assertions"],
                      "runtime_seconds": receipt["runtime_seconds"], "receipt": str(destination),
                      "candidate_windows": tables}, indent=2))


if __name__ == "__main__":
    main()
