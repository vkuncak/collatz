"""Find a return from -1/4 to -7 modulo 3^9 and replay it on integers."""
from collections import deque


def search():
    modulus = 3**9
    start = -pow(4, -1, modulus) % modulus
    goal = modulus - 7
    todo = deque([(start, "")])
    seen = {start}
    while todo:
        x, word = todo.popleft()
        for bit, num in (("0", x), ("1", 3*x+1)):
            y = (num + num%2 * modulus)//2 % modulus
            if y == goal:
                return word + bit
            if y not in seen and y%27 != 20:
                seen.add(y)
                todo.append((y, word + bit))
    raise ValueError("no compatible return")


def check():
    word = search()
    assert word == "00000010001001100"
    c = 0
    for i, b in enumerate(word):
        if b == "1":
            c = 3*c + 2**i
    scale = 3**word.count("1")
    shift, rem = divmod(c + 7*2**len(word), scale)
    assert not rem
    start = 2**len(word)*3**5 - shift
    x = start
    for i, b in enumerate(word):
        assert (x%27 == 20) == (i == 0) and x > 1 and int(b) == x%2
        x = (x if b == "0" else 3*x+1)//2
    assert x == 3**9 - 7 and x%27 == 20
    print(word, "offset", c, "input shift", shift, "return", start, x)


if __name__ == "__main__":
    check()
