#!/usr/bin/env python3
"""Exact checks for the real-rational bridge and its two additional theorems.

The report contains the all-parameter proofs. This script independently
checks the polynomial identity, affine identities, finite trajectories,
and constructive same-residue witnesses without floating-point decisions.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from pathlib import Path


def C(n):
    return (3*n+1)//2 if n%2 else n//2


def U(n):
    assert n>1 and n%2
    x=3*n+1
    while x%2==0:x//=2
    return x


def affine(word):
    A,B,D=1,0,1
    for bit in word:
        if bit=="1":A,B=3*A,3*B+D
        D*=2
    return A,B,D


def normalized(word):
    rho,z=Fraction(1),Fraction(0)
    for bit in word:
        if bit=="1":
            rho,z=2*rho/3,z+rho/3
        else:rho*=2
    return rho,z


def product_bound(N,s):
    result=Fraction(1)
    for j in range(s):result*=Fraction(3*(N+2*j)+1,3*(N+2*j))
    return result


def multiply_polynomials(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out


def polynomial_power(a,k):
    out=[1]
    for _ in range(k):out=multiply_polynomials(out,a)
    return out


def order_two(q):
    assert q>0 and q%2
    if q==1:return 1
    r=2%q;b=1
    while r!=1:r=2*r%q;b+=1
    return b


def same_residue_witnesses(M,lower_bound):
    # Work modulo Q=2M so every endpoint is odd, also covering odd U.
    Q=2*M
    e=(Q&-Q).bit_length()-1
    q=Q>>e
    a=e
    b=order_two(q)
    while 1<<(a+b)<=3**a:b+=order_two(q)
    modulus=1<<(b+e)
    residue=(pow(3**a,-1,modulus)*(1-(1<<b)))%modulus
    u0=q*((residue*pow(q,-1,modulus))%modulus)
    period=q*modulus
    gap=(1<<(a+b))-3**a
    need=max(1,((1<<b)-1)//gap+1,
             (lower_bound*(1<<b)+1+3**a-1)//(3**a),
             (lower_bound+1+(1<<a)-1)//(1<<a))
    u=u0+max(0,(need-u0+period-1)//period)*period
    n=(1<<a)*u-1
    m=(3**a*u-1)//(1<<b)
    assert 0<m<n and m>=lower_bound
    assert (3**a*u-1)%(1<<b)==0
    assert n%Q==m%Q==Q-1 and n%2==m%2==1
    word="1"*a+"0"*b
    x=n
    for bit in word:
        assert x>1 and x%2==int(bit)
        x=C(x)
    assert x==m
    x=n
    for _ in range(a):x=U(x)
    assert x==m
    t=max(1,(lower_bound+1+2*Q-1)//(2*Q))
    n_up,m_up=2*Q*t-1,3*Q*t-1
    assert lower_bound<=n_up<m_up
    assert n_up%Q==m_up%Q==Q-1
    assert C(n_up)==U(n_up)==m_up
    return {"modulus":M,"endpoint_modulus":Q,"lower_bound":str(lower_bound),
            "contracting_word":word,"contracting_input_hex":hex(n),
            "contracting_endpoint_hex":hex(m),
            "expanding_input_hex":hex(n_up),"expanding_endpoint_hex":hex(m_up)}


def main():
    result={}
    # Symbolic polynomial identity: coefficients are stored from constant up.
    lhs=multiply_polynomials([1,1],polynomial_power([0,3],6))
    rhs=multiply_polynomials([-1,1],polynomial_power([1,3],6))
    diff=[a-b for a,b in zip(lhs,rhs)]
    assert diff==[1,17,117,405,675,243,0,0]
    result["telescoping_polynomial_coefficients"]=diff
    result["positive_polynomial_identity_verified"]=True

    words=[format(x,f"0{k}b") for k in range(1,9) for x in range(1<<k)]
    rational_fixed_points=0
    integral_fixed_points=set()
    for word in words:
        A,B,D=affine(word)
        rho,z=normalized(word)
        assert rho==Fraction(D,A) and z==Fraction(B,A)
        odd_positions=[i for i,bit in enumerate(word) if bit=="1"]
        series=sum((Fraction(1<<d,3**(j+1)) for j,d in enumerate(odd_positions)),Fraction(0))
        assert series==z
        split=len(word)//2
        rp,zp=normalized(word[:split]);rq,zq=normalized(word[split:])
        assert rho==rp*rq and z==zp+rp*zq
        if D>A and B>0:
            theta=Fraction(B,D-A)
            x=theta
            for bit in word:
                assert x.denominator%2==1 and x.numerator%2==int(bit)
                x=(3*x+1)/2 if bit=="1" else x/2
            assert x==theta
            rational_fixed_points+=1
            if theta.denominator==1:integral_fixed_points.add(theta.numerator)
        r,zz=Fraction(1),Fraction(0)
        for bit in word:
            V=1/(r+2*zz)
            if bit=="1":r,zz=2*r/3,zz+r/3
            else:r*=2
            assert 0<1/(r+2*zz)<V
    result["binary_words_checked"]=len(words)
    result["positive_rational_word_fixed_points_checked"]=rational_fixed_points
    result["integral_fixed_points_in_this_finite_word_check"]=sorted(integral_fixed_points)

    prefix_checks=0
    reciprocal_checks=0
    for N in range(3,502,2):
        x=N;s=k=0
        correction=Fraction(1)
        odd_seen=set()
        word=""
        while x>=N and x not in odd_seen and k<1000:
            if x%2:
                odd_seen.add(x)
                correction*=Fraction(3*x+1,3*x)
                s+=1
                word+="1"
                before=Fraction(1,x)
                next_x=C(x)
                assert Fraction(1,next_x)==2*before/(3+before)
            else:
                word+="0"
                before=Fraction(1,x)
                next_x=C(x)
                assert Fraction(1,next_x)==2*before
            reciprocal_checks+=1
            x=next_x;k+=1
            assert Fraction(x,N)==Fraction(3**s,1<<k)*correction
            rho,z=normalized(word)
            assert Fraction(1,x)==rho/(N+z)
            assert (x<N)==(rho>1+z/N)
            if x>=N:
                P=product_bound(N,s)
                assert Fraction(1<<k,3**s)<=correction<=P
                assert P**6<Fraction(N+2*s-1,N-1)
                assert (N-1)*(1<<(6*k))<(N+2*s-1)*3**(6*s)
                prefix_checks+=1
    result["actual_no_descent_prefixes_checked"]=prefix_checks
    result["reciprocal_step_identities_checked"]=reciprocal_checks

    product_checks=0
    for N in (3,5,17,101,(1<<75)+1):
        P=Fraction(1)
        for s in range(1,65):
            x=N+2*(s-1)
            P*=Fraction(3*x+1,3*x)
            assert P**6<Fraction(N+2*s-1,N-1)
            product_checks+=1
    result["distinct_odd_product_bounds_checked"]=product_checks

    # A positive nonintegral rational cycle: integrality cannot be omitted.
    x=Fraction(19,5)
    rational_cycle=[str(x)]
    for bit in "11100":
        assert x.denominator%2==1 and x.numerator%2==int(bit)
        x=(3*x+1)/2 if bit=="1" else x/2
        rational_cycle.append(str(x))
    assert x==Fraction(19,5)
    result["positive_rational_cycle"]=rational_cycle

    witnesses=[same_residue_witnesses(M,10**6) for M in range(1,129)]
    witnesses += [same_residue_witnesses(M,10**30) for M in (1,2,3,6,17,64,97,128)]
    result["same_residue_witnesses_checked"]=len(witnesses)
    result["same_residue_witnesses"]=witnesses

    count_examples=[]
    for s in (1,5,17,41,306):
        A=3**s;k=A.bit_length();D=1<<k
        bound=Fraction(1)+Fraction(2*s*A**6,D**6-A**6)
        integer_max=(bound.numerator-1)//bound.denominator
        odd_max=integer_max if integer_max%2 else integer_max-1
        count_examples.append({"odd_steps":s,"shortcut_steps":k,
                               "maximum_odd_target_allowed_by_bound":odd_max})
    result["contracting_count_examples"]=count_examples
    target=Path(__file__).with_name("verification.json")
    target.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k!="same_residue_witnesses"},indent=2))


if __name__=="__main__":main()
