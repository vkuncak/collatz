#!/usr/bin/env python3
"""Diagnostic numerical Fourier coefficients beyond the word length.

The dynamic program is an exact identity evaluated in binary64 arithmetic.
Numerical output is exploratory, not a certified asymptotic statement.
The recurrence is cross-checked against direct composition enumeration.
"""
import cmath
import json
import math
from pathlib import Path


def coefficient(m, u, k, eta=1):
    """E exp(2*pi*i*eta*B_m/3^k), uniform positive compositions."""
    assert 1 <= m <= u and k >= m and eta % 3
    d = k - m
    modulus = 3 ** (d + 1)
    phase = cmath.exp(2j * math.pi * ((eta % modulus) / modulus))
    previous = [0j] + [phase] * u
    for length in range(2, m + 1):
        modulus *= 3
        row = [0j] * (u + 1)
        residue = (eta * pow(2, length - 1, modulus)) % modulus
        for total in range(length, u + 1):
            phase = cmath.exp(2j * math.pi * (residue / modulus))
            row[total] = ((total - length) * row[total - 1]
                          + (length - 1) * phase * previous[total - 1]) / (total - 1)
            residue = (2 * residue) % modulus
        previous = row
    return previous[u]


def compositions(u, m):
    if m == 1:
        yield (u,)
        return
    for a in range(1, u - m + 2):
        for tail in compositions(u - a, m - 1):
            yield (a,) + tail


def numerator(a):
    b = total = 0
    for x in a:
        b = 3*b + 2**total
        total += x
    return b


def main():
    cross_checks = 0
    max_error = 0.0
    for m in range(1, 6):
        for u in range(m, 11):
            words = list(compositions(u, m))
            for k in (m, m+1, m+3):
                modulus = 3**k
                for eta in (1, 2, 5, 11):
                    direct = sum(cmath.exp(2j*math.pi*((eta*numerator(a))%modulus)/modulus)
                                 for a in words) / len(words)
                    value = coefficient(m, u, k, eta)
                    error = abs(direct-value)
                    max_error = max(max_error,error)
                    assert error < 1e-12
                    cross_checks += 1
    rows = []
    for mean in (1.75, 2.0, 3.0, 4.0):
        budget_ratio = mean / math.log2(3)
        for m in (20, 40, 80, 160, 320):
            u = round(mean*m)
            ratios = [1.0, 1+(budget_ratio-1)/2, budget_ratio-0.02,
                      budget_ratio, budget_ratio+0.05]
            for ratio in ratios:
                k = max(m,round(ratio*m))
                value = coefficient(m,u,k)
                rows.append({'m':m,'u':u,'k':k,'mean':mean,'eta':1,
                             'budget_bits':u-k*math.log2(3),
                             'real':value.real,'imag':value.imag,'abs':abs(value)})
    scans=[]
    for m,u,k in ((40,80,46),(40,80,48),(80,160,96),(80,240,120)):
        samples=[]
        for exponent in range(0,2*u+1):
            value=coefficient(m,u,k,2**exponent)
            samples.append((abs(value),exponent,value.real,value.imag))
        maximum=max(samples)
        scans.append({'m':m,'u':u,'k':k,'frequencies':'eta=2^v,0<=v<=2u',
                      'maximum_abs':maximum[0],'at_v':maximum[1],
                      'real':maximum[2],'imag':maximum[3]})
    result={'status':'diagnostic only; binary64, not certified bounds',
            'recurrence_cross_checks':cross_checks,
            'max_direct_enumeration_error':max_error,
            'eta_one_series':rows,'dyadic_frequency_scans':scans}
    path=Path(__file__).with_name('deep_character_probe.json')
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'cross_checks':cross_checks,'max_error':max_error,'scans':scans},indent=2))
    for row in rows:
        if row['mean']==2:
            print(row)


if __name__=='__main__':
    main()
