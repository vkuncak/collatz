"""Small exact checks accompanying NOTE.md; no unbounded orbit searches.

Only fractions.Fraction and Python integers are used. These checks support,
but do not replace, the self-contained proofs in NOTE.md.
"""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def parity(x):
    x = Fraction(x)
    assert x.denominator % 2
    return x.numerator & 1


def step(x):
    x = Fraction(x)
    return (3*x+1)/2 if parity(x) else x/2


def integer_step(x):
    return (3*x+1)//2 if x & 1 else x//2


def v2(x):
    x = Fraction(x)
    assert x and x.denominator & 1
    p = abs(x.numerator)
    return (p & -p).bit_length()-1


def affine(word):
    a, b, d = 1, 0, 1
    for bit in word:
        if bit == '1':
            a, b = 3*a, 3*b+d
        else:
            assert bit == '0'
        d *= 2
    return a, b, d


def first_contraction(x, cap):
    a, b, d = 1, 0, 1
    word = ''
    for k in range(1, cap+1):
        bit = parity(x)
        word += str(bit)
        if bit:
            a, b = 3*a, 3*b+d
        d *= 2
        x = step(x)
        if a < d:
            return word, a, b, d
    return None


def replay_integer(n, steps):
    x = n
    for _ in range(steps):
        x = integer_step(x)
    return x


def verify_shadowing():
    centers = [Fraction(p,q) for p,q in
               [(0,1),(1,1),(-1,1),(-5,1),(-17,1),(-13,9),(-5,3),
                (1,5),(5,23),(-19,11),(-23,11),(-29,11),(-38,11),
                (7,9),(-37,7),(41,13)]]
    checks = 0
    for center in centers:
        p,q = center.numerator, center.denominator
        for precision in range(17):
            modulus = 1 << (precision+1)
            residue = (p*pow(q,-1,modulus)) % modulus
            n = (residue ^ (1 << precision))+modulus
            assert n > 1 and v2(Fraction(n)-center) == precision
            x,y = Fraction(n),center
            odds = 0
            for k in range(precision+1):
                assert x-y == Fraction(3**odds,1<<k)*(n-center)
                assert v2(x-y) == precision-k
                if k == precision:
                    assert parity(x) != parity(y)
                else:
                    assert parity(x) == parity(y)
                    odds += parity(y)
                    x,y = step(x),step(y)
            checks += 1
    return checks


def verify_transfers():
    centers = [Fraction(p,q) for p,q in
               [(0,1),(1,1),(-5,3),(-1,3),(1,5),(5,23),(-29,11),
                (-38,11),(7,9),(-37,7),(41,13)]]
    checks = 0
    for center in centers:
        result = first_contraction(center,500)
        if result is None:
            continue
        word,a,b,d = result
        cutoff = max(2,b//(d-a)+1)
        r = (center.numerator*pow(center.denominator,-1,d)) % d
        minimum_lift = max(0,(cutoff-r+d-1)//d)
        for lift in range(minimum_lift,minimum_lift+5):
            n = r+lift*d
            assert n >= cutoff
            x = n
            for k,bit in enumerate(word,1):
                assert (x & 1) == int(bit)
                x = integer_step(x)
                assert (x < n) == (k == len(word))
            assert d*x == a*n+b
            checks += 1
    return checks


def verify_cycles():
    words_checked = positive = negative = zero = blocking = 0
    for length in range(1,9):
        for bits in product('01',repeat=length):
            word = ''.join(bits)
            a,b,d = affine(word)
            assert a != d
            center = Fraction(b,d-a)
            x = center
            for bit in word:
                assert parity(x) == int(bit)
                x = step(x)
            assert x == center
            if center > 0:
                positive += 1
                assert a < d and first_contraction(center,length) is not None
            elif center == 0:
                zero += 1
                assert a == 1 and b == 0 and a < d
            else:
                negative += 1
                assert a > d
                first = first_contraction(center,length)
                assert (first is None) == (first_contraction(center,3*length) is None)
                blocking += first is None
                # Exact prefix-minimum rotation gives a blocking phase.
                prefixes = [Fraction(1)]
                odd = 0
                for k,bit in enumerate(word[:-1],1):
                    odd += int(bit)
                    prefixes.append(Fraction(3**odd,1<<k))
                at = min(range(length),key=lambda j:prefixes[j])
                rotated = word[at:]+word[:at]
                aa,bb,dd = affine(rotated)
                assert first_contraction(Fraction(bb,dd-aa),length) is None
            words_checked += 1
    return {'period_words_checked':words_checked,'positive_centers':positive,
            'negative_centers':negative,'zero_words':zero,
            'blocking_negative_phases':blocking}


def verify_defect_exits():
    cycles = {1:[-1],5:[-5,-7,-10],
              17:[-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34]}
    checks = 0
    for c,states in cycles.items():
        word = ''.join(str(z & 1) for z in states)
        assert all(integer_step(states[i])==states[(i+1)%len(states)]
                   for i in range(len(states)))
        assert first_contraction(Fraction(-c),len(states)) is None
        m,s = len(states),word.count('1')
        for exponent in range(c.bit_length(),81):
            n = (1<<exponent)-c
            turns,r = divmod(exponent,m)
            expected = 3**(turns*s+word[:r].count('1'))+states[r]
            assert replay_integer(n,exponent) == expected
            assert (expected & 1) != (states[r] & 1)
            checks += 1
    # The two halving steps and subsequent center switch for c=5,L=3q.
    for q in range(1,65):
        exit_value = 9**q-5
        assert v2(exit_value) == 2
        z = exit_value//4
        if q == 1:
            assert z == 1
        elif q % 2 == 0:
            assert v2(z+1) == 1+v2(q)
        else:
            assert v2(z-1) == 1+v2(q-1)
            assert integer_step(integer_step(z)) < z
        assert (z < (1 << (3*q))-5) == (q <= 11)
        checks += 1
    # Mersenne exit and the positive-center switch for odd exponents.
    for exponent in range(2,81):
        exit_value = 3**exponent-1
        expected = 1 if exponent & 1 else 2+v2(exponent)
        assert v2(exit_value) == expected
        z = exit_value >> expected
        if exponent & 1:
            assert v2(z-1) == 1+v2(exponent-1)
        else:
            odd_part = exponent >> v2(exponent)
            assert z % 4 == odd_part % 4
        checks += 1
    # Near-critical -17 cycle: exact classes of the first halving run.
    for q in range(1,65):
        exit_value = 2187**q-17
        e = v2(exit_value)
        if q & 1:
            assert e == 1
            assert (exit_value//2) % 4 == 1
        elif q % 4 == 2:
            assert e == 3
        elif q % 8 == 0:
            assert e == 4
        else:
            assert q % 8 == 4 and e >= 5
        checks += 1
    return checks


def verify_eventual_cycle_decisions():
    cases = [(Fraction(-1,9),2,2,8),(Fraction(-13,9),3,1,None),
             (Fraction(-5,3),2,1,2),(Fraction(0),0,1,1)]
    for center,preperiod,period,expected in cases:
        states = [center]
        word = ''
        for _ in range(preperiod+period):
            word += str(parity(states[-1]))
            states.append(step(states[-1]))
        assert states[-1] == states[preperiod]
        pa,_,pd = affine(word[:preperiod])
        ca,_,cd = affine(word[preperiod:])
        gain = Fraction(ca,cd)
        bound = preperiod+period
        if gain < 1:
            turns = 0
            product_gain = Fraction(pa,pd)
            while product_gain >= 1:
                product_gain *= gain
                turns += 1
            bound = max(bound,preperiod+turns*period)
        found = first_contraction(center,bound)
        assert (len(found[0]) if found else None) == expected
    return len(cases)


def verify_reset_center():
    center = Fraction(-13,9)
    states = [center,Fraction(-5,3),Fraction(-2),Fraction(-1)]
    assert all(step(states[i])==states[i+1] for i in range(3))
    assert first_contraction(center,200) is None
    for j in range(1,31):
        for core in (1,37,73):
            n = (core*(1 << (6*j+2))-13)//9
            assert 9*n == core*(1 << (6*j+2))-13
            assert v2(Fraction(n)-center) == 6*j+2
            assert replay_integer(n,3) == core*(1 << (6*j-1))-1
            assert replay_integer(n,6*j+2) == core*3**(6*j-1)-1
    return 90


def main():
    result = {'scope':'Small exact arithmetic checks; theorem proofs are in NOTE.md.',
              'shadowing_cases':verify_shadowing(),
              'uniform_transfer_lifts':verify_transfers(),
              'cycle_checks':verify_cycles(),
              'eventual_cycle_decisions':verify_eventual_cycle_decisions(),
              'defect_exit_checks':verify_defect_exits(),
              'reset_lifts':verify_reset_center()}
    path = Path(__file__).with_name('checks.json')
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,sort_keys=True))


if __name__ == '__main__':
    main()
