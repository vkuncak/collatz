#!/usr/bin/env python3
"""Small deterministic exact audit of the orbit/code interfaces.

Only integer and Fraction arithmetic is used for mathematical checks.
The finite controls do not test the existence or absence of divergent
orbits; the written proofs remain primary.
"""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import platform
from time import perf_counter


COUNTS = Counter()


def require(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def valuation_int(value, prime):
    value = abs(value)
    if value == 0:
        raise ValueError("Valuation of zero is not a finite integer")
    order = 0
    while value % prime == 0:
        value //= prime
        order += 1
    return order


def valuation(value, prime):
    value = Fraction(value)
    return valuation_int(value.numerator, prime) - valuation_int(value.denominator, prime)


def pabs(value, prime):
    order = valuation(value, prime)
    return Fraction(1, prime**order) if order >= 0 else Fraction(prime**(-order), 1)


def shortcut(value):
    return value // 2 if value % 2 == 0 else (3 * value + 1) // 2


def audit_sparsity_interfaces():
    require(3**24 < 2**39, "exact_sparsity_base_inequalities")
    require(3125**8 < 2**39 * 108**8, "exact_sparsity_base_inequalities")

    words = 0
    for length in range(11):
        for code in range(1 << length):
            beta = 0
            odd_count = 0
            bits = [(code >> i) & 1 for i in range(length)]
            for i, bit in enumerate(bits):
                if bit:
                    beta = 3 * beta + (1 << i)
                    odd_count += 1
            require(
                beta * 2**odd_count <= 2**length * (3**odd_count - 2**odd_count),
                "affine_offset_bound",
            )
            modulus = 1 << length
            residue = (-beta * pow(3**odd_count, -1, modulus)) % modulus if length else 0
            source = residue + modulus
            state = source
            for bit in bits:
                require(state % 2 == bit, "finite_parity_cylinder_bit")
                state = shortcut(state)
            require(
                state * modulus == 3**odd_count * source + beta,
                "finite_affine_endpoint_identity",
            )
            words += 1

    orbit_sizes = []
    maximum_fiber = 0
    for source in range(1, 128):
        seen = set()
        orbit = []
        state = source
        while state not in seen:
            if len(orbit) >= 10000:
                raise AssertionError("Sample trajectory did not close within the declared cap")
            seen.add(state)
            orbit.append(state)
            state = shortcut(state)
        orbit_sizes.append(len(orbit))
        images = orbit[:]
        for depth in range(13):
            largest_fiber = max(Counter(images).values())
            maximum_fiber = max(maximum_fiber, largest_fiber)
            require(largest_fiber <= depth + 1, "single_orbit_synchronous_multiplicity")
            images = [shortcut(value) for value in images]

    return {
        "binary_word_lengths": [0, 10],
        "binary_word_count": words,
        "full_forward_trajectory_sources": [1, 127],
        "trajectory_count": len(orbit_sizes),
        "distinct_orbit_size_range": [min(orbit_sizes), max(orbit_sizes)],
        "synchronous_depths": [0, 12],
        "maximum_observed_fiber": maximum_fiber,
        "trajectory_cap": 10000,
        "all_sample_trajectories_closed": True,
    }


def predecessor_options(value):
    options = []
    for exponent in range(1, 21):
        numerator = (1 << exponent) * value - 1
        if numerator % 3 == 0:
            predecessor = numerator // 3
            if predecessor > 0 and predecessor % 2 == 1 and predecessor % 3:
                options.append((exponent, predecessor))
    if len(options) < 3:
        raise AssertionError("Declared exponent search did not supply three unit predecessors")
    return options


def audit_inverse_path(root, exponents):
    current = root
    depth_sum = 0
    real_prefix = Fraction(0)
    product = Fraction(1)
    prefixes = [real_prefix]
    states = [root]
    for j, exponent in enumerate(exponents, 1):
        numerator = (1 << exponent) * current - 1
        require(numerator % 3 == 0, "inverse_predecessor_integrality")
        predecessor = numerator // 3
        require(
            predecessor > 0 and predecessor % 2 == 1 and predecessor % 3 != 0,
            "inverse_positive_odd_unit",
        )
        require(valuation_int(3 * predecessor + 1, 2) == exponent, "inverse_exact_valuation")
        depth_sum += exponent
        real_prefix += Fraction(3 ** (j - 1), 2**depth_sum)
        multiplier = Fraction(3**j, 2**depth_sum)
        product *= Fraction(3 * predecessor, 3 * predecessor + 1)
        require(root == multiplier * predecessor + real_prefix, "inverse_affine_identity")
        require(
            Fraction(root - real_prefix, root) == product,
            "inverse_rational_correction_product",
        )
        require(valuation(root - real_prefix, 3) == j, "inverse_exact_root_tail_valuation")
        require(0 < real_prefix < root, "inverse_positive_real_gap")
        current = predecessor
        prefixes.append(real_prefix)
        states.append(predecessor)

    for j, prefix in enumerate(prefixes[:-1]):
        require(
            valuation(prefixes[-1] - prefix, 3) == j,
            "inverse_exact_finite_ternary_tail",
        )
    return states, prefixes


def audit_inverse_interfaces():
    roots = [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35]
    path_count = 0
    prefix_count = 0
    for root in roots:
        for strategy in range(4):
            state = root
            exponents = []
            for position in range(12):
                selector = strategy if strategy < 3 else position % 3
                exponent, state = predecessor_options(state)[selector]
                exponents.append(exponent)
            audit_inverse_path(root, exponents)
            path_count += 1
            prefix_count += len(exponents)

    states, prefixes = audit_inverse_path(1, [2] * 32)
    for j in range(33):
        require(states[j] == 1, "pure_cycle_one_states")
        require(prefixes[j] == 1 - Fraction(3, 4) ** j, "pure_cycle_one_prefix")
    path_count += 1
    prefix_count += 32

    delays = [0, 1, 2, 4, 8, 16, 32]
    for delay in delays:
        exponents = [2] * delay + [4]
        state = 5
        for position in range(12):
            exponent, state = predecessor_options(state)[position % 3]
            exponents.append(exponent)
        states, prefixes = audit_inverse_path(1, exponents)
        require(all(value == 1 for value in states[: delay + 1]), "delayed_exit_cycle_prefix")
        require(states[delay + 1] == 5, "delayed_exit_first_state")
        post_exit = states[delay + 1 :]
        require(1 not in post_exit and len(post_exit) == len(set(post_exit)), "delayed_exit_no_return_in_finite_sample")
        require(
            1 - prefixes[delay + 1] == Fraction(3, 4) ** delay * Fraction(15, 16),
            "delayed_exit_exact_gap",
        )
        path_count += 1
        prefix_count += len(exponents)

    return {
        "roots": roots,
        "deterministic_predecessor_strategies_per_root": 4,
        "ordinary_path_length": 12,
        "predecessor_exponent_search": [1, 20],
        "pure_cycle_length": 32,
        "delayed_exit_circuit_counts": delays,
        "steps_after_each_exit": 12,
        "path_count": path_count,
        "positive_length_prefix_count": prefix_count,
    }


def audit_source_five_ordering():
    state = 5
    exponent_sum = 0
    outer_prefix = Fraction(0)
    for j in range(1, 33):
        exponent = valuation_int(3 * state + 1, 2)
        require(exponent == (4 if j == 1 else 2), "source_five_chronological_valuations")
        state = (3 * state + 1) >> exponent
        exponent_sum += exponent
        outer_prefix += Fraction(3 ** (j - 1), 2**exponent_sum)
        require(
            outer_prefix == Fraction(1, 4) * (1 - Fraction(3, 4) ** j),
            "source_five_outer_order_closed_form",
        )
        require(valuation(Fraction(1, 4) - outer_prefix, 3) == j, "source_five_ternary_error")
        require(0 < outer_prefix < Fraction(1, 4) < 5, "source_five_outer_value_is_not_source")
    return {
        "source": 5,
        "prefix_lengths": [1, 32],
        "actual_valuations": "4 followed by twos",
        "verified_outer_prefix_formula": "(1/4)*(1-(3/4)^n)",
    }


def audit_forward_interfaces():
    sources = list(range(1, 256, 2))
    horizon = 33
    for source in sources:
        states = [source]
        totals = [0]
        prefixes = [Fraction(0)]
        products = [Fraction(1)]
        for n in range(1, horizon + 1):
            old_state = states[-1]
            numerator = 3 * old_state + 1
            exponent = valuation_int(numerator, 2)
            states.append(numerator >> exponent)
            prefixes.append(prefixes[-1] + Fraction(2 ** totals[-1], 3**n))
            products.append(products[-1] * Fraction(numerator, 3 * old_state))
            totals.append(totals[-1] + exponent)
            require(
                Fraction(2 ** totals[n] * states[n], 3**n)
                == source * products[n]
                == source + prefixes[n],
                "forward_normalized_series_and_product",
            )
            require(valuation(source + prefixes[n], 2) == totals[n], "forward_exact_dyadic_error")
            require(prefixes[n].denominator == 3**n, "forward_exact_reduced_denominator")

        for n in range(1, horizon):
            dyadic_error = Fraction(1, 2 ** totals[n])
            first_omitted = prefixes[n + 1] - prefixes[n]
            require(
                first_omitted * dyadic_error == Fraction(1, 3 ** (n + 1)),
                "forward_first_omitted_error_product",
            )
            finite_tail = prefixes[horizon] - prefixes[n]
            require(finite_tail * dyadic_error >= Fraction(1, 3 ** (n + 1)), "forward_finite_tail_product_lower_bound")

            denominator = 3**n
            numerator = prefixes[n].numerator
            alpha = prefixes[horizon]
            six_forms = (
                abs(numerator - alpha * denominator)
                * denominator
                * pabs(numerator + source * denominator, 2)
                * pabs(denominator, 2)
                * pabs(numerator, 3)
                * pabs(denominator, 3)
            )
            require(
                six_forms == denominator * finite_tail * dyadic_error >= Fraction(1, 3),
                "forward_finite_six_form_normalization",
            )

    return {
        "odd_source_range": [1, 255],
        "source_count": len(sources),
        "normalized_identity_depths": [1, horizon],
        "omitted_term_and_product_depths": [1, horizon - 1],
        "finite_tail_endpoint": horizon,
        "repeated_states_permitted_for_finite_identities": True,
    }


def main():
    started = perf_counter()
    ranges = {
        "sparsity_and_affine_interfaces": audit_sparsity_interfaces(),
        "inverse_interfaces": audit_inverse_interfaces(),
        "source_five_ordering": audit_source_five_ordering(),
        "forward_interfaces": audit_forward_interfaces(),
    }
    script = Path(__file__).resolve()
    receipt = {
        "status": "passed",
        "date": "2026-12-07",
        "arithmetic": "exact integers and fractions.Fraction; no floating-point mathematical checks",
        "driver": script.name,
        "driver_sha256": sha256(script.read_bytes()).hexdigest(),
        "python_version": platform.python_version(),
        "elapsed_seconds": round(perf_counter() - started, 6),
        "ranges": ranges,
        "check_counts": dict(sorted(COUNTS.items())),
        "total_checks": sum(COUNTS.values()),
        "scope": [
            "Written proofs remain primary.",
            "The trajectory samples are finite and are explicitly closed before full-orbit multiplicity is checked.",
            "Inverse tail checks are finite rational divisibility identities, not tests of an infinite code theorem.",
            "Forward tail comparisons use the finite endpoint 33, not an assumed real infinite limit.",
            "No test of divergent-orbit existence, a general convergence claim, or the Collatz conjecture is made.",
        ],
    }
    output = script.with_name("orbit_code_interface_receipt.json")
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "total_checks": receipt["total_checks"], "elapsed_seconds": receipt["elapsed_seconds"], "receipt": str(output)}, indent=2))


if __name__ == "__main__":
    main()
