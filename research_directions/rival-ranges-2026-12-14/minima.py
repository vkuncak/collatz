"""Look for a better multiplier from a higher start, allowing any deadline."""


def path(v, floor):
    # A lower intermediate start would reach the target sooner.
    # After a repeat all later visits have smaller multipliers.
    visits = {}
    t, p = 0, 1
    while v >= floor and v not in visits:
        visits[v] = (t, p)
        t += 1
        if v % 2:
            p *= 3
            v = (3*v+1)//2
        else:
            v //= 2
    return visits


def check(stop):
    count, rivals, meetings, ties = 0, 0, 0, 0
    largest = (0, 0)
    for x in range(1, stop+1):
        visits = path(x, x)
        count += len(visits)
        largest = max(largest, (len(visits)-1, x))
        limit = (len(visits)-1)//3
        for gap in range(1, limit+1):
            rivals += 1
            other = path(x+gap, x)
            for y in visits.keys() & other.keys():
                s, p = visits[y]
                if 3*gap > s:
                    continue
                meetings += 1
                t, q = other[y]
                ties += int((q << s) == (p << t))
                if (q << s) > (p << t):
                    raise AssertionError((x, x+gap, y, s, t, p, q))
    print("starts, visits, rivals, eligible meetings", stop, count, rivals, meetings)
    print("equal multipliers", ties)
    print("longest path and start", largest)


if __name__ == "__main__":
    check(2**22)
