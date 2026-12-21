"""Symbolic and rational checks for the adaptive suppression argument."""
from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def check_inverse():
    # Dimensionless k=1. The proof uses all nonnegative H, K>=1.
    checked=0
    for H in [F(i,100) for i in range(201)]+[F(100)]:
        for K in map(F,[1,F(10001,10000),F(3,2),2,3,7,11]):
            x=1/max(F(1,4),H)
            assert x-1/K >= (K-H)/K**2+(x-1/K)**2/8
            if H>=F(1,4):
                assert x-1/K-(K-H)/K**2==H*(x-1/K)**2
            checked+=1
    # Raising the floor to k/2 loses the strict quadratic gap at H=0.
    H,K,x=F(0),F(1),F(2)
    assert x-1/K < (K-H)/K**2+(x-1/K)**2/8
    print('Inverse inequalities checked:',checked,'and failure at floor k/2')


def lower_relative(delta,d):
    # For |d delta|<=1/2, Taylor and exp(1/2)<2 give
    # (1-exp(-d delta))/d >= delta-d delta^2.
    assert abs(d*delta)<=F(1,2)
    return delta-d*delta**2


def check_time_integral():
    # Dimensionless k=1. Anchor b/K may be arbitrarily large since
    # the affine comparison is normalized by exp(-db/K).
    checked=0
    for K,d in product([F(1),F(101,100),F(3,2)],[F(1),F(10),F(11)]):
        for hs in product([F(0),F(1,5),F(1,4),F(1),F(4,3),F(2)],repeat=3):
            piece=F(1,300)
            delta=piece*sum(1/max(F(1,4),H)-1/K for H in hs)
            assert lower_relative(delta,d)>=piece*sum((K-H)/K**2 for H in hs)
            checked+=1
    print('Adaptive inverse integral comparisons:',checked)


def check_jumps():
    checked=0
    for n in range(1,5):
        for v in product([F(1,100), F(1,5), F(1), F(19)],repeat=n):
            assert prod(1/(1+x) for x in v)<=(1-sum(x/(1+x) for x in v)/4)**4
            checked+=1
    # If five neighbors die together, the linear estimate fails.
    v=[F(1,100)]*5
    assert prod(1/(1+x) for x in v)>(1-sum(x/(1+x) for x in v)/4)**4
    # Workload drift in Section 18, using 2A t0 <= L^-6 eventually.
    for L in (6,10,100,1000):
        c=1-F(1,L**5);lost=F(1,L**6);denom=1+4*lost
        assert c+(-1+lost)/denom<0
        # The subtraction in c is necessary for the uniform drift estimate.
        assert 1+(-1+lost)/denom>0
    print('Product jump checks:',checked,'and workload slack checks')


def check_constants():
    # Product exponents with beta >= .99.
    beta=F(99,100)
    assert beta*F(199,100)/(1+beta/10)>F(3,2)
    assert (beta*F(999,1000)/(1+beta/4)-F(1,4))/16>F(1,100)
    # Exceptional pair bound: sum (n+1)^3/2^n = 52.
    assert 2*13*16*3*52<10**9
    # For n>=1000, 1024 e^(12-n) (n+1)^5 10^16 <= 2^-n.
    # Check n=1000 using e>8/3, e<3, and ratio (1002/1001)^5 * 2/e < 1.
    assert 1024*3**12*1001**5*10**16*F(3,4)**1000<1
    assert F(1002,1001)**5*F(3,4)<1
    # Numerical budget constants normalized by Bm/U.
    assert F(99,100)-F(95,100)*F(1002,1000)>F(35,1000)
    assert F(35,10**8)-F(3,10**9)>F(2,10**7)
    print('Tail, pair, class, degree and net saving constants verified')


if __name__=='__main__':
    check_inverse();check_time_integral();check_jumps();check_constants()
