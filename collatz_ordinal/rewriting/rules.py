"""Mixed binary--ternary Collatz rewriting, with exact integer semantics.

No run-until-termination algorithm is used to define a ranking function.
`normalize_admin` uses the independently proved finite budget d^2+2d+i+b.
"""
from dataclasses import dataclass
from typing import Iterable, NamedTuple

BINARY = "ft"
TERNARY = "012"
DIGITS = BINARY + TERNARY
ALPHABET = "L" + DIGITS + "R"

@dataclass(frozen=True)
class Rule:
    name: str
    lhs: str
    rhs: str
    kind: str

ADMIN_RULES = tuple(Rule(lhs + "->" + rhs, lhs, rhs, "administrative") for lhs, rhs in (
    ("f0", "0f"), ("f1", "0t"), ("f2", "1f"),
    ("t0", "1t"), ("t1", "2f"), ("t2", "2t"),
    ("L0", "Lt"), ("L1", "Lff"), ("L2", "Lft"),
))
EVEN_RULE = Rule("fR->R", "fR", "R", "even")
ODD_RULE = Rule("tR->2R", "tR", "2R", "odd")
TEN_RULES = ADMIN_RULES + (EVEN_RULE,)
FULL_RULES = TEN_RULES + (ODD_RULE,)

@dataclass(frozen=True)
class Rewrite:
    before: str
    after: str
    rule: Rule
    position: int

class Counts(NamedTuple):
    d: int
    i: int
    b: int


def counts(word: str) -> Counts:
    """Counts ignore delimiters, so they apply to arbitrary strings as well."""
    d = i = b = 0
    for symbol in word:
        if symbol in BINARY:
            b += 1
        elif symbol in TERNARY:
            d += 1
            i += b
        elif symbol not in "LR":
            raise ValueError("unknown symbol: " + repr(symbol))
    return Counts(d, i, b)


def ordinal_coefficients(word: str) -> Counts:
    """CNF coefficients of omega^2*d + omega*i + b; lexicographic order."""
    return counts(word)


def natural_potential(word: str) -> int:
    d, i, b = counts(word)
    return d * d + 2 * d + i + b


def is_canonical(word: str) -> bool:
    return len(word) >= 2 and word[0] == "L" and word[-1] == "R" and all(c in DIGITS for c in word[1:-1])


def decode(word: str) -> int:
    if not is_canonical(word):
        raise ValueError("expected one canonical L<digits>R word")
    n = 1
    for symbol in word[1:-1]:
        if symbol == "f":
            n *= 2
        elif symbol == "t":
            n = 2 * n + 1
        else:
            n = 3 * n + int(symbol)
    return n


def encode_binary(n: int) -> str:
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive integer")
    return "L" + "".join("t" if c == "1" else "f" for c in bin(n)[3:]) + "R"


def shortcut(n: int) -> int:
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive integer")
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def rewrites(word: str, rules: Iterable[Rule] = FULL_RULES) -> tuple[Rewrite, ...]:
    counts(word)  # Validate the alphabet even if the word has no redex.
    result = []
    for pos in range(len(word)):
        for rule in rules:
            if word.startswith(rule.lhs, pos):
                result.append(Rewrite(word, word[:pos] + rule.rhs + word[pos + len(rule.lhs):], rule, pos))
    return tuple(result)


def normalize_admin(word: str, strategy: str = "leftmost") -> tuple[str, tuple[Rewrite, ...]]:
    if strategy not in ("leftmost", "rightmost"):
        raise ValueError("unknown normalization strategy")
    budget = natural_potential(word)
    trace = []
    while True:
        choices = rewrites(word, ADMIN_RULES)
        if not choices:
            return word, tuple(trace)
        step = choices[0] if strategy == "leftmost" else choices[-1]
        if not natural_potential(step.after) < natural_potential(word):
            raise AssertionError("administrative certificate violated")
        trace.append(step)
        word = step.after
        if len(trace) > budget:
            raise AssertionError("independently verified finite budget exceeded")


def canonical_block(word: str, strategy: str = "leftmost") -> tuple[str, tuple[Rewrite, ...]]:
    """Normalize administratively and perform one shortcut step, unless n=1.

    The final word need not be binary; all steps are returned for inspection.
    """
    if not is_canonical(word):
        raise ValueError("expected a canonical word")
    normal, admin = normalize_admin(word, strategy)
    if normal == "LR":
        return normal, admin
    dynamic = [s for s in rewrites(normal) if s.rule.kind != "administrative"]
    if len(dynamic) != 1:
        raise AssertionError("a nonempty binary word has exactly one trailing dynamic rule")
    step = dynamic[0]
    return step.after, admin + (step,)


def v2(n: int) -> int:
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive integer")
    return (n & -n).bit_length() - 1


def admin_potential(word: str) -> int:
    """Exact administrative normalization length for a canonical word.

    Sum the bit lengths of the decoded prefixes immediately before each
    ternary digit. This is a finite scan of the input, not a trajectory search.
    """
    if not is_canonical(word):
        raise ValueError("expected a canonical word")
    prefix, result = 1, 0
    for symbol in word[1:-1]:
        if symbol in TERNARY:
            result += prefix.bit_length()
            prefix = 3 * prefix + int(symbol)
        else:
            prefix = 2 * prefix + BINARY.index(symbol)
    return result


def exact_ten_rank(word: str) -> int:
    """Exact rank for canonical words under TEN_RULES; always total."""
    return admin_potential(word) + v2(decode(word))


def odd_rank_increase(n: int) -> int:
    if type(n) is not int or n <= 1 or n % 2 == 0:
        raise ValueError("expected an odd integer greater than 1")
    return n.bit_length() - 1 + v2(shortcut(n))
