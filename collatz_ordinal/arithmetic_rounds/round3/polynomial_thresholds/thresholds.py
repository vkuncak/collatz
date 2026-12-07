#!/usr/bin/env python3
"""Exact first-coefficient-contraction thresholds and certified envelopes.

No repository implementation is imported. Integer powers supply small exact
controls; rational logarithm/exponential enclosures handle large denominators.
The polynomial bound invokes the published Rhin inequality explicitly.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path


def tau_exact(s: int) -> Fraction:
    assert s >= 1
    p3 = 3**s
    t = p3.bit_length()
    return Fraction(s * (p3 // 3), (1 << t) - p3)


def integer_root(value: int, degree: int) -> int:
    assert value >= 0 and degree >= 1
    if value <= 1:
        return value
    guess = 1 << ((value.bit_length() + degree - 1) // degree)
    while True:
        nxt = ((degree - 1) * guess + value // guess ** (degree - 1)) // degree
        if nxt >= guess:
            assert guess**degree <= value < (guess + 1) ** degree
            return guess
        guess = nxt


def log_bounds(base: int, terms: int) -> tuple[Fraction, Fraction]:
    """atanh series, with a geometric upper bound for its positive tail."""
    assert base in (2, 3) and terms >= 1
    z = Fraction(base - 1, base + 1)
    z2 = z * z
    power = z
    partial = Fraction(0)
    for j in range(terms):
        partial += power / (2 * j + 1)
        power *= z2
    lower = 2 * partial
    tail = 2 * power / ((2 * terms + 1) * (1 - z2))
    return lower, lower + tail


def expm1_bounds(lower: Fraction, upper: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    assert 0 < lower <= upper < 1
    lo_term = hi_term = Fraction(1)
    lo_sum = hi_sum = Fraction(0)
    for j in range(1, terms + 1):
        lo_term = lo_term * lower / j
        hi_term = hi_term * upper / j
        lo_sum += lo_term
        hi_sum += hi_term
    first_omitted = hi_term * upper / (terms + 1)
    tail = first_omitted / (1 - upper / (terms + 2))
    return lo_sum, hi_sum + tail


class CertifiedLogs:
    def __init__(self, terms: int = 400):
        self.terms = terms
        self.refresh()

    def refresh(self) -> None:
        self.lo2, self.hi2 = log_bounds(2, self.terms)
        self.lo3, self.hi3 = log_bounds(3, self.terms)

    def refine(self) -> None:
        self.terms *= 2
        self.refresh()

    def side(self, p: int, q: int) -> int:
        """-1 if p/q<log_2(3), +1 if p/q>log_2(3)."""
        assert q > 0
        while True:
            if p * self.hi2 < q * self.lo3:
                return -1
            if p * self.lo2 > q * self.hi3:
                return 1
            self.refine()

    def tau_floor(self, t: int, s: int, force_intervals: bool = False) -> int:
        assert s >= 1
        if s == 1 or (s <= 100000 and not force_intervals):
            p3 = 3**s
            assert t == p3.bit_length()
            return s * (p3 // 3) // ((1 << t) - p3)
        while True:
            lower = t * self.lo2 - s * self.hi3
            upper = t * self.hi2 - s * self.lo3
            if lower <= 0 or upper >= 1:
                self.refine()
                continue
            for degree in (4, 8, 16, 32, 64):
                lo_exp, hi_exp = expm1_bounds(lower, upper, degree)
                lo_tau = Fraction(s, 3) / hi_exp
                hi_tau = Fraction(s, 3) / lo_exp
                floor_lo = lo_tau.numerator // lo_tau.denominator
                floor_hi = hi_tau.numerator // hi_tau.denominator
                if floor_lo == floor_hi:
                    return floor_lo
            self.refine()


def side_by_powers(p: int, q: int) -> int:
    difference = (1 << p) - 3**q
    assert difference != 0
    return 1 if difference > 0 else -1


def upper_records(limit: int, side) -> tuple[list[tuple[int, int]], tuple[int, int], tuple[int, int]]:
    """Upper Stern--Brocot neighbors, with terminal denominator sum > limit."""
    assert limit >= 1
    lower, upper = (1, 1), (2, 1)
    records = [upper]
    while lower[1] + upper[1] <= limit:
        median = (lower[0] + upper[0], lower[1] + upper[1])
        if side(*median) < 0:
            lower = median
        else:
            upper = median
            records.append(upper)
        assert upper[0] * lower[1] - lower[0] * upper[1] == 1
    assert lower[1] + upper[1] > limit
    return records, lower, upper


def direct_record_control(limit: int, logs: CertifiedLogs) -> dict:
    """Enumerate every tau(s), independently of the Stern--Brocot theorem."""
    p3 = 1
    best_num, best_den = 0, 1
    records = []
    for s in range(1, limit + 1):
        p3 *= 3
        t = p3.bit_length()
        numerator = s * (p3 // 3)
        denominator = (1 << t) - p3
        if numerator * best_den > best_num * denominator:
            records.append((t, s))
            best_num, best_den = numerator, denominator
    by_powers, _, _ = upper_records(limit, side_by_powers)
    by_intervals, _, _ = upper_records(limit, logs.side)
    assert records == by_powers == by_intervals
    rows = []
    for t, s in records:
        exact = tau_exact(s)
        expected = exact.numerator // exact.denominator
        assert logs.tau_floor(t, s, force_intervals=True) == expected
        rows.append({"s": s, "t": t, "floor_tau": expected})
    return {"all_odd_counts_checked": limit, "record_count": len(rows), "records": rows}


def first_word_controls(max_odds: int) -> dict:
    """Exhaust every formal first-passage word through the odd-count budget."""
    sharp = [0]
    p3 = 1
    beta = 0
    for s in range(1, max_odds + 1):
        beta = 3 * beta + (1 << (p3.bit_length() - 1))
        p3 *= 3
        sharp.append(beta)
    counts = [0] * (max_odds + 1)
    observed_max = [-1] * (max_odds + 1)
    stack = [(0, 0, 1, 0, 0)]  # length, odd count, power of 3, beta, word mask
    total = 0
    while stack:
        t, s, p3, beta, mask = stack.pop()
        for bit in (0, 1):
            ns = s + bit
            if ns > max_odds:
                continue
            nt = t + 1
            np3 = 3 * p3 if bit else p3
            nbeta = 3 * beta + (1 << t) if bit else beta
            nmask = mask | (bit << t)
            if np3 >= 1 << nt:
                stack.append((nt, ns, np3, nbeta, nmask))
                continue
            assert bit == 0
            assert nt == (np3.bit_length() if ns else 1)
            assert nbeta <= sharp[ns]
            if ns:
                assert sharp[ns] <= ns * (np3 // 3)
            else:
                assert nt == 1 and nbeta == 0
            modulus = 1 << nt
            residue = (-nbeta * pow(np3, -1, modulus)) % modulus
            cutoff = sharp[ns] // (modulus - np3)
            source = residue + max(0, (cutoff + 1 - residue + modulus - 1) // modulus) * modulus
            assert source > cutoff and source > 0
            state = source
            odd_count = 0
            for position in range(nt):
                actual_bit = state & 1
                expected_bit = (nmask >> position) & 1
                assert actual_bit == expected_bit
                state = (3 * state + 1) // 2 if actual_bit else state // 2
                odd_count += actual_bit
                if position + 1 < nt:
                    assert state >= source
                    assert 3**odd_count >= 1 << (position + 1)
            assert state < source
            counts[ns] += 1
            observed_max[ns] = max(observed_max[ns], nbeta)
            total += 1
    assert observed_max == sharp
    return {
        "max_odds": max_odds,
        "first_words_enumerated_and_replayed": total,
        "by_odd_count": [
            {"s": s, "words": counts[s], "sharp_beta": sharp[s]}
            for s in range(max_odds + 1)
        ],
    }


def envelope_table(logs: CertifiedLogs) -> list[dict]:
    rows = []
    for limit in (10, 100, 1000, 10000, 1000000, 10000000, 10781273, 10781274):
        records, lower, upper = upper_records(limit, logs.side)
        t, s = upper
        rows.append({
            "odd_count_budget": limit,
            "maximizing_s": s,
            "t": t,
            "floor_max_tau": logs.tau_floor(t, s),
            "upper_record_count": len(records),
            "terminal_lower": list(lower),
            "terminal_upper": list(upper),
        })
    return rows


def residual_rhin_budgets() -> list[dict]:
    rows = []
    for r in range(1, 9):
        L = 2 * 3**r + 1
        N = (1 << L) - 1
        bound = (3 * N) ** 10 // (1 << 133)
        S = integer_root(bound, 143)
        assert (1 << 133) * S**143 <= (3 * N) ** 10
        assert (1 << 133) * (S + 1) ** 143 > (3 * N) ** 10
        u = (10 * L - 133) // 143
        if u >= 0:
            assert S >= 1 << u
        rows.append({"r": r, "L": L, "rhin_budget": str(S), "power_two_budget_exponent": max(-1, u)})
    return rows


def residual_critical_budgets(logs: CertifiedLogs, max_r: int = 4) -> list[dict]:
    """First upper record with tau >= N_r; previous budget is q-1."""
    targets = [(r, 2 * 3**r + 1, (1 << (2 * 3**r + 1)) - 1) for r in range(1, max_r + 1)]
    rows = []
    lower, upper = (1, 1), (2, 1)
    previous = (2, 1, 1)
    index = 0
    while index < len(targets):
        median = (lower[0] + upper[0], lower[1] + upper[1])
        if logs.side(*median) < 0:
            lower = median
            continue
        upper = median
        t, s = upper
        floor_tau = logs.tau_floor(t, s)
        while index < len(targets) and floor_tau >= targets[index][2]:
            r, L, N = targets[index]
            assert previous[2] < N
            rows.append({
                "r": r, "L": L, "N": str(N),
                "safe_odd_count_budget": str(s - 1),
                "previous_record_s": str(previous[1]),
                "previous_record_floor_tau": str(previous[2]),
                "first_uncertified_record_s": str(s),
                "first_uncertified_record_t": str(t),
                "first_uncertified_record_floor_tau": str(floor_tau),
            })
            index += 1
        previous = (t, s, floor_tau)
    return rows


def actual_residual_controls() -> list[dict]:
    """Eight finite trajectory controls; no inference about later parameters."""
    rows = []
    for r in range(1, 9):
        L = 2 * 3**r + 1
        N = (1 << L) - 1
        state, p3, s, beta = N, 1, 0, 0
        bits = bytearray()
        for t in range(1, 100001):
            bit = state & 1
            bits.append(bit)
            if bit:
                state = (3 * state + 1) // 2
                p3 *= 3
                s += 1
                beta = 3 * beta + (1 << (t - 1))
            else:
                state //= 2
            if p3 < 1 << t:
                assert t == p3.bit_length()
                assert beta <= s * (p3 // 3)
                assert state * (1 << t) == p3 * N + beta
                assert tau_exact(s) < N
                assert state < N
                rows.append({
                    "r": r, "L": L, "first_coefficient_length": t,
                    "first_coefficient_odd_count": s,
                    "actual_descent": True,
                    "endpoint_bit_length": state.bit_length(),
                    "parity_bytes_sha256": hashlib.sha256(bits).hexdigest(),
                })
                break
            assert state >= N
        else:
            raise AssertionError(("control did not reach its first crossing", r))
    return rows


def main() -> None:
    logs = CertifiedLogs(400)
    receipt = {
        "status": "passed",
        "arithmetic": "integers and certified rational intervals only",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "external_polynomial_bound_input": "Rhin H>=2 exponent 13.3; see Round 2 source audit",
        "first_word_controls": first_word_controls(12),
        "direct_record_controls": direct_record_control(20000, logs),
        "threshold_envelopes": envelope_table(logs),
        "residual_rhin_budgets": residual_rhin_budgets(),
        "residual_critical_budgets": residual_critical_budgets(logs),
        "actual_residual_controls": actual_residual_controls(),
        "logarithm_series_terms": logs.terms,
    }
    destination = Path(__file__).with_name("receipt.json")
    destination.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "status": receipt["status"],
        "first_words": receipt["first_word_controls"]["first_words_enumerated_and_replayed"],
        "records_through_20000": receipt["direct_record_controls"]["record_count"],
        "threshold_envelopes": receipt["threshold_envelopes"],
        "residual_rhin_budgets": receipt["residual_rhin_budgets"],
        "residual_critical_budgets": receipt["residual_critical_budgets"],
        "logarithm_series_terms": receipt["logarithm_series_terms"],
    }, indent=2))


if __name__ == "__main__":
    main()
