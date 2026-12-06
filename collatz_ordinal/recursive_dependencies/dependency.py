"""Typed call-dependency ranking; interpreter returns are NOT decreasing edges."""
from dataclasses import dataclass
from collatz_ordinal.ordinals.polynomial import CantorPolynomial


@dataclass(frozen=True)
class Call:
    mode: str
    tier: int
    argument: int
    target: int | None = None

    def __post_init__(self):
        if self.mode not in ('resolve', 'drain'):
            raise ValueError('unknown call mode')
        if type(self.tier) is not int or self.tier < 0:
            raise ValueError('tier must be a nonnegative integer')
        if type(self.argument) is not int or self.argument < 2:
            raise ValueError('active argument must exceed one')
        if self.mode == 'resolve':
            if self.target is not None:
                raise ValueError('resolve has no separate original-target field')
        elif (self.tier < 1 or type(self.target) is not int or
              self.target < 2 or self.argument < self.target):
            raise ValueError('a drain call requires tier>=1 and argument>=target>1')

    @property
    def rank(self):
        stage = 2 * self.tier + (1 if self.mode == 'resolve' else 0)
        return CantorPolynomial((self.argument, stage))


def check_dependency(parent: Call, child: Call) -> bool:
    if parent.mode == 'resolve' and child.mode == 'resolve':
        allowed = parent.tier > 0 and child.tier == parent.tier - 1 and child.argument == parent.argument
    elif parent.mode == 'resolve' and child.mode == 'drain':
        allowed = child.tier == parent.tier and child.target == parent.argument
    elif parent.mode == 'drain' and child.mode == 'resolve':
        allowed = child.tier == parent.tier - 1 and child.argument == parent.argument
    else:
        allowed = (child.tier == parent.tier and child.target == parent.target
                   and parent.target <= child.argument < parent.argument)
    return allowed and child.rank < parent.rank
