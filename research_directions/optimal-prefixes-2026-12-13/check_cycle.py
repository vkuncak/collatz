"""Exact numerical inequalities in the cyclic average and length bound."""
from fractions import Fraction as Q
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 2**71
C = 9 * 2**70
assert gcd(31, 53) == 1
assert 2**31 < Q(3, 2)**53
assert Q(3*N + 1, 2*N)**53 < Q(301, 300)*2**31
assert 77**53 < 2 * 76**53
assert Q(301, 300)*Q(77, 106) < Q(73, 100)
log_three_lower = 2*sum(Q(1, (2*i+1)*2**(2*i+1)) for i in range(3))
assert log_three_lower == Q(13, 12) + Q(1, 80)
assert Q(300, 73)*N*log_three_lower + 1 > C > 10**22
print("Cycle correction < 73q/(300M), test horizon coefficient", C)

D = N//71
assert D > 33 * 10**18
assert 3**2 > 2**3
assert Q(300, 73)*Q(3, 2) > 6
assert 6*N*(Q(5, 18)-Q(1, 10)) - 2 > N
print("Horizon coefficient allowing longer rivals", D)
