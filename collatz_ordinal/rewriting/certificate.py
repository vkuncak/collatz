"""Exact all-context coefficient checkers for the mixed-base rules.

For a rewrite p*l*s -> p*r*s, all free variables below range independently
through nonnegative integers: Dp=d(p), Ds=d(s), Bp=b(p). The formulae are
identities, not fitted inequalities or bounded enumeration evidence.
"""
from dataclasses import asdict, dataclass
from .rules import ADMIN_RULES, FULL_RULES, TEN_RULES, Rule, counts

@dataclass(frozen=True)
class AffineDifference:
    constant: int
    Dp: int = 0
    Ds: int = 0
    Bp: int = 0

    def evaluate(self, *, Dp: int, Ds: int, Bp: int) -> int:
        return self.constant + self.Dp * Dp + self.Ds * Ds + self.Bp * Bp

    def strictly_negative_everywhere(self) -> bool:
        return self.constant < 0 and self.Dp <= 0 and self.Ds <= 0 and self.Bp <= 0

    def nonpositive_everywhere(self) -> bool:
        return self.constant <= 0 and self.Dp <= 0 and self.Ds <= 0 and self.Bp <= 0


def feature_changes(rule: Rule) -> dict:
    dl, il, bl = counts(rule.lhs)
    dr, ir, br = counts(rule.rhs)
    dd, db = dr - dl, br - bl
    return {"d": dd, "i": AffineDifference(ir - il, Bp=dd, Ds=db), "b": db}


def natural_delta(rule: Rule, quadratic: int = 1, linear: int = 2) -> AffineDifference:
    """Delta of quadratic*d^2+linear*d+i+b as an affine context formula."""
    if type(quadratic) is not int or type(linear) is not int:
        raise ValueError("integer coefficients required")
    dl, il, bl = counts(rule.lhs)
    dr, ir, br = counts(rule.rhs)
    dd, db = dr - dl, br - bl
    return AffineDifference(
        quadratic * (2 * dl * dd + dd * dd) + linear * dd + (ir - il) + db,
        Dp=2 * quadratic * dd,
        Ds=2 * quadratic * dd + db,
        Bp=dd,
    )


def check_natural_rule(rule: Rule, quadratic: int = 1, linear: int = 2) -> dict:
    difference = natural_delta(rule, quadratic, linear)
    # These coefficient restrictions also ensure the potential is N-valued.
    accepted = quadratic >= 0 and linear >= 0 and difference.strictly_negative_everywhere()
    return {"rule": rule.name, "delta": asdict(difference), "accepted": accepted}


def check_ordinal_rule(rule: Rule) -> dict:
    change = feature_changes(rule)
    dd, di, db = change["d"], change["i"], change["b"]
    accepted = dd < 0 or (dd == 0 and (
        di.strictly_negative_everywhere() or (di.nonpositive_everywhere() and db < 0)
    ))
    return {"rule": rule.name, "delta_d": dd, "delta_i": asdict(di), "delta_b": db, "accepted": accepted}


def affine_digits(word: str) -> tuple[int, int]:
    """Compose the digit functions, obtaining a*x+b over all integers x."""
    a, b = 1, 0
    for symbol in word:
        base, digit = (2, "ft".index(symbol)) if symbol in "ft" else (3, int(symbol))
        a, b = base * a, base * b + digit
    return a, b


def check_semantics(rule: Rule) -> dict:
    if rule.kind == "administrative":
        if rule.lhs.startswith("L"):
            la, lb = affine_digits(rule.lhs[1:])
            ra, rb = affine_digits(rule.rhs[1:])
            ok = la + lb == ra + rb
            identity = {"starting_at_one": [la + lb, ra + rb]}
        else:
            left, right = affine_digits(rule.lhs), affine_digits(rule.rhs)
            ok = left == right
            identity = {"left_affine": left, "right_affine": right}
    elif rule.kind == "even":
        left, right = affine_digits(rule.lhs[:-1]), affine_digits(rule.rhs[:-1])
        ok = left == (2 * right[0], 2 * right[1])
        identity = {"left_affine": left, "right_affine": right, "equation": "left=2*right"}
    elif rule.kind == "odd":
        left, right = affine_digits(rule.lhs[:-1]), affine_digits(rule.rhs[:-1])
        ok = (2 * right[0], 2 * right[1]) == (3 * left[0], 3 * left[1] + 1)
        identity = {"left_affine": left, "right_affine": right, "equation": "2*right=3*left+1"}
    else:
        raise ValueError("unsupported rule kind")
    return {"rule": rule.name, "accepted": ok, "identity": identity}


def check_no_lhs_overlap(rules=FULL_RULES) -> dict:
    """Check all proper overlaps and uniqueness of same-position rewrites."""
    duplicates = len({rule.lhs for rule in rules}) != len(rules)
    overlaps = []
    for first in rules:
        for second in rules:
            for shift in range(1, len(first.lhs)):
                width = min(len(first.lhs) - shift, len(second.lhs))
                if first.lhs[shift:shift + width] == second.lhs[:width]:
                    overlaps.append([first.name, second.name, shift])
    all_length_two = all(len(rule.lhs) == 2 for rule in rules)
    return {"accepted": all_length_two and not duplicates and not overlaps,
            "all_lhs_length_two": all_length_two, "duplicate_lhs": duplicates,
            "overlaps": overlaps,
            "first_symbols": sorted({r.lhs[0] for r in rules}),
            "last_symbols": sorted({r.lhs[-1] for r in rules})}


def full_certificate() -> dict:
    return {"natural_template": "d^2+2*d+i+b",
            "natural_rules": [check_natural_rule(r) for r in FULL_RULES],
            "ordinal_template": "omega^2*d+omega*i+b",
            "ordinal_rules": [check_ordinal_rule(r) for r in FULL_RULES],
            "semantics": [check_semantics(r) for r in FULL_RULES],
            "disjoint_redexes": check_no_lhs_overlap()}
