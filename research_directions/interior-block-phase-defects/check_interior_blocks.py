#!/usr/bin/env python3
"""Exact controls for cell-local separated-switch saturation.

No repository file is imported or changed. The source, the original target,
the candidate endpoints, and their backward suffixes are reconstructed here.
The constructed middle words are formal and are never labelled actual.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

OUT = Path(__file__).resolve().parent
COUNTS = Counter()


def check(ok, kind):
    COUNTS[kind] += 1
    if not ok:
        raise AssertionError(kind)


def v2(value):
    value = abs(value)
    if not value:
        return None
    return (value & -value).bit_length() - 1


def cumulative(word):
    ans = [0]
    for a in word:
        ans.append(ans[-1] + a)
    return ans


def numerator(word):
    total, value = 0, 0
    for a in word:
        value = 3 * value + (1 << total)
        total += a
    return value


def expanded_numerator(word):
    ss = cumulative(word)
    return sum(3 ** (len(word) - 1 - i) * (1 << ss[i])
               for i in range(len(word)))


def word_from_positions(ss):
    return [right - left for left, right in zip(ss, ss[1:])]


def fraction_record(value):
    value = Fraction(value)
    return {"numerator": str(value.numerator),
            "denominator": str(value.denominator)}


def enclosure(value, places=12):
    value = Fraction(value)
    scale = 10 ** places
    lower = value.numerator * scale // value.denominator
    check(Fraction(lower, scale) <= value < Fraction(lower + 1, scale),
          "decimal_enclosure")
    return {"places": places, "lower_scaled": str(lower),
            "upper_scaled": str(lower + 1)}


def residual(r, p=16, k=9):
    ell = 2 * 3 ** r + 1
    target = (1 << ell) - 1
    c = 13 if r % 2 == 0 else 29
    h_num = 3 ** (ell + 2) + c
    check(h_num % 64 == 0, "residual_source")
    h = h_num // 64
    b = v2(h)
    z = h >> b
    t0 = ell + 6 + b
    n = 17 * ell // 8
    caps = [(3 ** (ell + i + 2)).bit_length() - 1 - t0
            for i in range(n + 1)]
    s = caps[n]
    state = target
    for _ in range(t0):
        state = (3 * state + 1) // 2 if state % 2 else state // 2
        check(state >= target, "canonical_target_guard")
    check(state == z, "canonical_source_identity")
    prefix, states = [], [z]
    for _ in range(p):
        a = v2(3 * states[-1] + 1)
        prefix.append(a)
        states.append((3 * states[-1] + 1) >> a)
        check(states[-1] >= target, "actual_prefix_target_guard")
    ss = cumulative(prefix)
    check(all(ss[i] <= caps[i] for i in range(p + 1)),
          "actual_prefix_coefficient_guard")
    t, x = ss[-1], states[-1]
    m, u = n - p, s - t
    lam = Fraction(3 ** m, 1 << u)
    gamma = Fraction(3 ** (ell + n + 2), 1 << (t0 + s))
    gamma_p = Fraction(3 ** (ell + p + 2), 1 << (t0 + t))
    check(lam == gamma / gamma_p, "coefficient_identity")
    check(1 < gamma < 2 and gamma_p > 1 and caps[p] - t >= 1,
          "theorem_source_hypotheses")
    tail_max_positions = [0] + [caps[p + i] - t for i in range(1, m)] + [u]
    check(all(a >= 1 for a in word_from_positions(tail_max_positions)),
          "critical_max_feasibility")
    max_offset = Fraction(numerator(word_from_positions(tail_max_positions)),
                          1 << u)
    a_low = 1 + lam
    suffix_loss = gamma * (7 * k - 1) / 3
    width = max_offset - suffix_loss - a_low
    lo = lam * x + a_low + width / 3
    hi = lam * x + a_low + 2 * width / 3
    lower_int = -((-lo.numerator) // lo.denominator)
    upper_int = hi.numerator // hi.denominator
    candidates = [y for y in range(lower_int, upper_int + 1)
                  if y % 2 and y % 3]
    check(width > 0 and len(candidates) >= 3, "nonempty_predeclared_central_band")
    selected = [candidates[0], candidates[(len(candidates) - 1) // 2], candidates[-1]]
    root_linear = Fraction(3 ** n * z, 1 << s)
    y0 = root_linear.numerator // root_linear.denominator + 1
    if y0 % 2 == 0:
        y0 += 1
    return dict(r=r, L=ell, N=target, z=z, b=b, T0=t0, n=n, s=s,
                p=p, k=k, prefix=prefix, prefix_sums=ss, t=t, x=x,
                m=m, u=u, U=caps, Lambda=lam, Gamma=gamma,
                Gamma_p=gamma_p, A=max_offset, a=a_low, W=width,
                central_lo=lo, central_hi=hi, candidates=candidates,
                selected=selected, Y0=y0)


def exact_suffix(y, k, target, caps, n, s):
    table = {1: 2, 2: 3, 4: 2, 5: 3, 7: 4, 8: 5}
    endpoint = y
    reverse_word, reverse_states = [], [y]
    total = 0
    for j in range(1, k + 1):
        a = table[y % 9]
        check(((1 << a) * y - 1) % 3 == 0, "suffix_integrality")
        z = ((1 << a) * y - 1) // 3
        check(z > 0 and z % 2 == 1 and z % 3 != 0 and z >= y >= target,
              "complete_suffix_height_guards")
        check(v2(3 * z + 1) == a and ((3 * z + 1) >> a) == y,
              "complete_suffix_actualness")
        reverse_word.append(a)
        reverse_states.append(z)
        total += a
        check(s - total <= caps[n - j], "complete_suffix_coefficient_guards")
        y = z
    word = list(reversed(reverse_word))
    check((1 << total) * endpoint - numerator(word) == 3 ** k * y,
          "suffix_affine_identity")
    return word, y, reverse_states


def guarded(word, data, p2, suffix):
    ss = cumulative(word)
    check(len(word) == data["n"] and ss[-1] == data["s"]
          and all(a >= 1 for a in word), "full_length_total_positivity")
    check(word[:data["p"]] == data["prefix"], "fixed_actual_prefix")
    check(word[-len(suffix):] == suffix, "fixed_candidate_suffix")
    check(all(ss[i] <= data["U"][i] for i in range(len(ss))),
          "all_formal_coefficient_guards")
    return ss


def base_near_completion(data, y, q, suffix):
    p, t, n, s = (data[x] for x in ("p", "t", "n", "s"))
    prefix = data["prefix"] + [1, 2] * q
    pp = p + 2 * q
    t2 = t + 3 * q
    end = n - len(suffix)
    sigma = s - sum(suffix)
    pos = cumulative(prefix)
    pos += [min(data["U"][i], sigma - end + i) for i in range(pp + 1, end)]
    pos.append(sigma)
    for a in suffix:
        pos.append(pos[-1] + a)
    max_word = word_from_positions(pos)
    guarded(max_word, data, pp, suffix)
    upper_num = numerator(max_word)
    target_num = (1 << s) * y - 3 ** n * data["z"]
    minpos = cumulative(prefix) + [t2 + i - pp for i in range(pp + 1, end)] + [sigma]
    for a in suffix:
        minpos.append(minpos[-1] + a)
    minword = word_from_positions(minpos)
    guarded(minword, data, pp, suffix)
    lower_num = numerator(minword)
    check(lower_num < target_num < upper_num, "reserved_pairs_interval_contains_Y")
    check(Fraction(upper_num + 3 ** n * data["z"], 1 << s)
          > data["Lambda"] * data["x"] + data["A"]
          - data["Gamma"] * (7 * data["k"] - 1 + 2 * q) / 3,
          "proved_reserved_upper_bound")
    check(Fraction(lower_num + 3 ** n * data["z"], 1 << s)
          < data["Lambda"] * data["x"] + 1 + 5 * data["Lambda"],
          "proved_reserved_lower_bound")
    current = upper_num
    changed_coordinates = []
    for i in range(pp + 1, end):
        weight = 3 ** (n - 1 - i)
        old = pos[i]
        low = t2 + i - pp
        rest = current - weight * (1 << old)
        if rest + weight * (1 << low) >= target_num:
            new = low
        else:
            need = (target_num - rest + weight - 1) // weight
            new = (need - 1).bit_length()
        check(low <= new <= old, "interpolation_position_bounds")
        pos[i] = new
        current = rest + weight * (1 << new)
        if new != old:
            changed_coordinates.append([i, old, new])
        if new > low or current == target_num:
            break
    baseword = word_from_positions(pos)
    guarded(baseword, data, pp, suffix)
    check(current == numerator(baseword) == expanded_numerator(baseword),
          "independent_numerator_reconstruction")
    gap = Fraction(current - target_num, 1 << s)
    check(0 <= gap < data["Gamma"] / 6, "small_step_interpolation_gap")
    return baseword, current, target_num, changed_coordinates


def matching_mask(increments, wanted, modulus):
    attainable = {0: 0}
    sizes = [1]
    for j, delta in enumerate(increments):
        check(gcd(delta, modulus) == 1, "switch_increment_is_unit")
        updated = dict(attainable)
        for residue, mask in attainable.items():
            updated.setdefault((residue + delta) % modulus, mask | (1 << j))
        check(len(updated) >= min(modulus, len(attainable) + 1),
              "subset_growth_step")
        attainable = updated
        sizes.append(len(attainable))
    check(len(attainable) == modulus, "all_modulus_residues_attained")
    return attainable[wanted % modulus], sizes


def control(data, y, modulus):
    q = modulus - 1
    check(gcd(modulus, 6) == 1, "modulus_hypothesis")
    check(data["W"] > max(12 * data["Lambda"], 2 * data["Gamma"] * q)
          and data["m"] >= 2 * q + 7 * data["k"] + 1,
          "uniform_cell_theorem_budget")
    check(data["Lambda"] <= Fraction(1, 12), "half_unit_cell_hypothesis")
    suffix, suffix_source, suffix_states = exact_suffix(
        y, data["k"], data["N"], data["U"], data["n"], data["s"])
    base, base_num, required, changes = base_near_completion(data, y, q, suffix)
    increments = [(1 << (data["t"] + 3 * j + 1))
                  * 3 ** (data["n"] - data["p"] - 2 * j - 2)
                  for j in range(q)]
    diameter = Fraction(sum(increments), 1 << data["s"])
    check(diameter == 2 * data["Lambda"] * (1 - Fraction(8, 9) ** q),
          "exact_switch_diameter")
    mask, sizes = matching_mask(increments, required - base_num, modulus)
    samples = []
    for name, bits in [("minimum", 0), ("required_residue", mask), ("maximum", (1 << q) - 1)]:
        word = list(base)
        for j in range(q):
            if (bits >> j) & 1:
                word[data["p"] + 2 * j:data["p"] + 2 * j + 2] = [2, 1]
        ss = guarded(word, data, data["p"] + 2 * q, suffix)
        number = numerator(word)
        check(number == expanded_numerator(word)
              == base_num + sum(delta for j, delta in enumerate(increments) if (bits >> j) & 1),
              "independent_switch_reconstruction")
        gap = Fraction(number - required, 1 << data["s"])
        check(0 <= gap < data["Gamma"] / 6 + diameter < Fraction(1, 2),
              "same_prescribed_half_unit_carry_cell")
        if name == "required_residue":
            check((number - required) % modulus == 0, "required_modulus_congruence")
        check((number - required) % (1 << (data["t"] + 1)) == 0,
              "complete_prefix_source_precision")
        check((number - required) % (3 ** data["k"]) == 0,
              "fixed_suffix_ternary_congruence")
        state = Fraction(data["z"])
        for a in word:
            state = (3 * state + 1) / (1 << a)
            check(state > data["N"], "direct_formal_original_target_guard")
        check(state - y == gap, "direct_affine_endpoint_check")
        full_source = (number - required) % (1 << (data["s"] + 1)) == 0
        check(not full_source and gap > 0, "formal_witness_is_not_actual")
        exact_bits = v2(number - required)
        samples.append({"name": name, "switch_mask": str(bits),
                        "word": word, "B": str(number),
                        "gap": fraction_record(gap), "gap_enclosure": enclosure(gap),
                        "source_bits_matched": exact_bits,
                        "complete_source_filter": full_source})
    return {"r": data["r"], "Y": str(y), "J": (y - data["Y0"]) // 2,
            "modulus": modulus, "switch_count": q, "suffix": suffix,
            "exact_backward_source": str(suffix_source),
            "exact_backward_states": list(map(str, suffix_states)),
            "required_B": str(required), "base_word": base,
            "interpolation_changes": changes,
            "diameter": fraction_record(diameter), "diameter_enclosure": enclosure(diameter),
            "subset_sizes": sizes, "samples": samples}


def main():
    records, sources = [], []
    for r in (4, 5):
        data = residual(r)
        feasible_moduli = [M for M in (5, 7, 11, 29, 35, 77, 109)
                           if data["W"] > max(12 * data["Lambda"], 2 * data["Gamma"] * (M - 1))
                           and data["m"] >= 2 * (M - 1) + 7 * data["k"] + 1]
        q_limit = 0
        while (data["W"] > 2 * data["Gamma"] * (q_limit + 1)
               and data["m"] >= 2 * (q_limit + 1) + 7 * data["k"] + 1):
            q_limit += 1
        sources.append({"r": r, "L": data["L"], "N": str(data["N"]),
                        "z": str(data["z"]), "b": data["b"], "T0": data["T0"],
                        "n": data["n"], "s": data["s"], "p": data["p"],
                        "t": data["t"], "k": data["k"], "prefix": data["prefix"],
                        "complete_prefix_bits": data["t"] + 1,
                        "Lambda": fraction_record(data["Lambda"]),
                        "Gamma": fraction_record(data["Gamma"]),
                        "A": fraction_record(data["A"]), "W": fraction_record(data["W"]),
                        "W_enclosure": enclosure(data["W"]),
                        "central_band": [fraction_record(data["central_lo"]), fraction_record(data["central_hi"])],
                        "central_count": len(data["candidates"]),
                        "selection": "first, lower median, last odd Y not divisible by three in the central third",
                        "selected_Y": list(map(str, data["selected"])),
                        "selected_J": [(y - data["Y0"]) // 2 for y in data["selected"]],
                        "q_limit_from_exact_budget": q_limit,
                        "tested_moduli": feasible_moduli})
        for y in data["selected"]:
            for modulus in feasible_moduli:
                records.append(control(data, y, modulus))
    result = {"status": "passed", "arithmetic": "exact integers and Fraction",
              "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
              "counts": dict(COUNTS), "sources": sources, "controls": records,
              "scope": "Formal middle words in the prescribed Y-cell; full source matching is not asserted and fails for every recorded sample."}
    receipt = OUT / "interior_blocks_receipt.json"
    receipt.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "sources": [
        {k: source[k] for k in ("r", "n", "s", "t", "central_count", "selected_J", "q_limit_from_exact_budget", "tested_moduli")}
        for source in sources], "controls": len(records), "assertions": sum(COUNTS.values()),
        "receipt": str(receipt)}, indent=2))


if __name__ == "__main__":
    main()
