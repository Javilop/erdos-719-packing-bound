"""Checks for adaptive thresholds, inverse clocks and the charge for exceptional pairs.
Javi Lopez with OpenAI Codex (GPT-6), December 2026.
"""
from fractions import Fraction as R
from math import comb
from itertools import product

def test(ok, name):
    if not ok: raise ArithmeticError(name)

def inverse():
    # Unit k. Upper envelope K for the expected load, H a realized load.
    cases=miss1=miss2=0
    for i in range(51):
        K=1+R(i,50000)
        for j in range(1001):
            H=R(j,500)
            x=1/max(R(1,4),H)
            diff=x-1/K-(K-H)/K**2
            test(diff>=(x-1/K)**2/8,'inverse cost')
            miss1+=diff<K*(x-1/K)**2/4
            miss2+=1/max(R(3,4),H)-1/K < (K-H)/K**2
            cases+=1
    test(miss1>0 and miss2>0,'negative controls')
    print('inverse grid',cases, 'failures at 1/4 variance',miss1,'failures at 3/4 floor',miss2)
    # A legitimate zero or moderately low realized load puts a limit on the floor.
    for p in (R(0),R(1,100),R(2,7),R(1,2),R(5,6),R(1)):
        test(p*2+(1-p)**2>=1,'inverse truncation')
    test(R(1,4)+R(3,4)**2<1,'shortening to one unit should fail')

def charges():
    # Totals of 2^{-n}(n+1)^d by the triangular moment recurrence.
    moments=[2]
    for d in (1,2,3):
        moments.append(2+sum(comb(d,a)*moments[a] for a in range(d)))
    test(moments==[2,4,12,52],'moments')
    test(2*13*16*3*52<10**9,'ordered charges')
    h=R(1,10**80)
    test(10**9*2*h<R(1,10**6),'reserve')
    n=1000
    # e^12<3^12, e>8/3, and adjacent-term ratios after multiplication by 2.
    test(1024*3**12*(n+1)**5*10**16*R(3,4)**n<1,'tail')
    test(R(3,4)*R(n+2,n+1)**5<1,'tail decay')
    test(64*h*(10**30+1)**2<R(1,10**8),'onset')
    test(3*R(1,10**8)<R(1,10**3)*R(1,100),'short drift')
    print('ordered charge and top estimates passed')

def time_change():
    # r'<=-1, (deficit-discount)*r <= L^-6, theta*r*q<=4L^-6
    for L in range(10,200):
        e=R(1,L**6)
        c=1-L*e
        test(c*(1+4*e)+e<=1,'time-integrated product')
        test((1+4*e)+e>1,'failure without slack')
    n=0
    for length in (1,2,3,4):
        for hs in product((R(0),R(1,4),R(2,3),R(1),R(4,3),R(2)), repeat=length):
            K=R(1001,1000)
            x=[1/max(R(1,4),h) for h in hs]
            du=R(1,200*length)
            t=du*sum(a-1/K for a in x)
            var=du*sum((a-1/K)**2 for a in x)
            test(t*t<=var/200,'path Cauchy')
            test(t-12*t*t >= du*sum(K-h for h in hs)/K**2,'curvature')
            n+=1
    print('time-integrated drift and inverses',n)
    test(R(99,100)-R(95,100)*R(1002,1000)>R(35,1000),'excess')
    test(R(35,10**8)-R(3,10**9)>R(2,10**7),'gain')
    test(R(99,100)-R(95,100)*R(11,10)<0,'sensitivity to second test')
    print('both budgets passed, including failure when second test has 10% slack')

if __name__=='__main__':
    inverse()
    charges()
    time_change()

