from fractions import Fraction as Q
from math import gcd

def logarithm(z):
    v = Q(z-1,z+1)
    lo = sum(2*v**(2*i+1)/(2*i+1) for i in range(50))
    return lo, lo + 2*v**101/(101*(1-v*v))

N = 217976794617
O = 137528045312
assert gcd(N,O) == 1
lx,ux = logarithm(2)
ly,uy = logarithm(3)
lo,hi = Q(8,10**13),Q(1,10**12)
assert lo < N*lx-O*uy < N*ux-O*ly < hi
A = 77
assert N*(1+hi)/(2*lo) < 2**A
assert 3**200 < 2**317
kappa = Q(317,200)

r,u = 370362,400
L = [A+634*(j+1) for j in range(1+r//u)]
assert kappa*u == 634 and len(L) == 926
rhs = sum(L[min(i,2*r-i)//u] for i in range(1,2*r+1)) + sum(l+1 for l in L)
assert rhs == 217975936676 < N
assert 2*(r+1) == 740726

rho = Q(O,N)
c = 1+2*kappa*rho*(1-rho)
assert (N-2*A-4*kappa-2)//c + 1 == 125406781127
print('Finite constants checked.')
