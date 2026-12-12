"""Finite checks for the two binary constructions in VASILYEV.md."""
from math import comb


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def active(x, k):
    """No strict multiplier drop through k original steps."""
    numerator = 1
    for j in range(1, k+1):
        numerator *= 3 if x % 2 else 1
        if numerator < 2**j:
            return False
        x = shortcut(x)
    return True


def removed(x):
    """No actual drop within the adaptive horizon, with 1 exempt."""
    y = x
    for _ in range(x.bit_length()-1):
        y = shortcut(y)
        if y < x:
            return False
    return x > 1


def periodic_test(k, expected):
    modulus = 2**k
    change = {r for r in range(modulus) if active(r, k)}
    assert len(change) == expected

    def contracts(r, numerator, j):
        # Both lifts at each vertex give all possible successor residues.
        numerator *= 3 if r % 2 and r not in change else 1
        if numerator < 2**j:
            return True
        if j == k:
            return False
        y = ((r+1)//2 if r in change else shortcut(r)) % modulus
        return (contracts(y, numerator, j+1)
                and contracts((y+modulus//2) % modulus, numerator, j+1))

    assert all(contracts(r, 1, 1) for r in range(modulus))


def check_words():
    # Differentiate the formal generating function to compute W_k.
    positive_end, positive_prefixes = [0], [1]
    for k in range(1, 15):
        m = 2**k
        positive_end.append(sum(comb(k, i) for i in range(k+1) if 3**i > m))
        total = sum(positive_end[i]*positive_prefixes[k-i] for i in range(1, k+1))
        assert total % k == 0
        positive_prefixes.append(total//k)
        periodic_test(k, positive_prefixes[k])
        assert positive_prefixes[k] <= sum(removed(x) for x in range(m, 2*m))
    print("Periodic counts", positive_prefixes[1:])


def check_descent(limit):
    for x in range(2, limit+1):
        y = x
        for _ in range(x.bit_length()-1):
            y = (y+1)//2 if removed(y) else shortcut(y)
            if y < x:
                break
        assert y < x, x
    print("Verified adaptive descent through", limit)


if __name__ == "__main__":
    check_words()
    check_descent(199999)
