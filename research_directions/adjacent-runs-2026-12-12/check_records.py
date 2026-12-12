from decimal import Decimal, getcontext
from pathlib import Path
from itertools import product
import random, re
getcontext().prec=60
x=Decimal
log2=lambda a:x(a).ln()/x(2).ln()
k=log2(3)
d=1-k/2
rho=1/k
la=1+rho*log2(rho)+(1-rho)*log2(1-rho)
e=x('.000001')
l2=la-e*rho*log2(rho/(1-rho))
assert x('9.9999')*l2>x('.5004') and x('.8')*2**la<1
print('entropy',la, 'calibrated exponent',x('9.9999')*l2)
def step(v):return (v if v%2==0 else 3*v+1)//2
def check_halvings(r,v,u0):
 w0=(u0+1)*pow(2,-r,3**v)%3**v
 w0+=3**v*(1-w0%2)
 for w in [w0,w0+2*3**v]:
  out=[]
  for z in (w,w+4*3**v):
   u=2**r*z-1
   assert u%3**v==u0
   m=16*u
   assert m%27==20 and m%32==16
   i=0
   while True:
    i+=1
    m=step(m)
    if m%27==20 or m==1:break
   assert i==r+6
   b=int((pow(3,r,4)*z)%4!=1)
   assert 4*m+1==3**(r+b)*z
   out.append(m)
  assert out[1]-out[0]==3**(r+b+v)
for r in range(8,130):
 for v in (3,7,39):
  check_halvings(r,v,8 if v==3 else 224)
print('four-halving classes checked')
random.seed(291)
for K in range(10,90):
 for m in [random.randrange(2**K,2**(K+1)) for _ in range(50)]:
  y=m
  f=a=1
  j=0
  B=k*4+K
  P=0
  lo=0
  C=0
  last=0
  lr=0
  for t in range(1,5*K+1):
   odd=y%2
   j+=odd
   a*=2
   f*=3**odd
   y=step(y)
   P=k*j-t
   C=(C*3**odd+x(odd))/2
   assert abs(y-(x(f)*m/a+C))<x(10)**(-24)
   if P<lo:
    assert C<=x(t)/2
    assert C<=lr+x(t-last)/2
    lo=P
    lr=C
    last=t
print('record bound checked')
p=Path(__file__).resolve().with_name('RECORDS.md')
s=p.read_text()
assert not [b for b in p.read_bytes() if b<32 and b!=10]
assert s.count('$$')%2==0 and all(row.count('$')%2==0 for row in s.splitlines())
for ln in re.findall(r'\]\((\.\..*?)\)',s):
 assert (p.parent/ln).resolve().exists(),ln
print('links and delimiters checked')
def T(x):return (3*x+1 if x%2 else x)//2
for row in ('A','B'):
 for r in range(6+(row=='B'),120):
  for v in [3,7,39]:
   u0=16 if v==3 else 43
   vp=v+(row=='B')
   y=(u0+1)*pow(2,-r,3**vp) if row=='A' else (3*u0+5)*pow(2,-r-2,3**vp)
   y%=3**vp
   w0=next(w for w in [y+i*3**vp for i in range(4)] if (w*3**r)%4==3)
   for w in [w0,w0+4*3**vp]:
    u=2**r*w-1 if row=='A' else (2**(r+2)*w-5)//3
    assert u%3**v==u0
    assert (u%64==63) if row=='A' else (u%512==169)
    x=8*u
    assert x%27==20
    a=0
    while True:
     x=T(x)
     a+=1
     if x%27==20:break
    assert a==r+5+2*(row=='B')
    assert x==(3**(r+1)*w-1)//4
    for k in range(-(row=='A'),(r+1)//2+1):
     z=lambda y:(3**(r+1-2*k)*y-1)//4
     assert 4*z(w)+1==3**(r+1-2*k)*w
     assert z(w+4*3**vp)-z(w)==3**(r+1-2*k+vp)
print('three-halving claims checked')
