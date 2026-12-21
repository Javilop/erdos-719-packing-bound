"""One-round mask and price checks for Sections 4-8."""
from math import comb, factorial
from fractions import Fraction as F

def require(test, name):
    if not test: raise ArithmeticError(name)

def profiles(k,q):
    if q==1:
        yield (k,)
        return
    for i in range(k+1):
        for v in profiles(k-i,q-1):
            yield (i,)+v

def orbit(v):
    n=factorial(sum(v))
    for a in v:n//=factorial(a)
    return n

def check(k,q):
    # All caps in Lemma 4. Every count vector represents its entire symmetric orbit.
    total=q**(k+1)
    first=[[0]*(k+1) for t in range(k)]
    raw=[0]*(k+1)
    reject=0
    for v in profiles(k,q):
        weight=orbit(v)
        S=sum(i*a for i,a in enumerate(v))%q
        for D in range(q):
            # All positions whose omission gives target D have the same colour.
            i=(S-D)%q
            if not v[i]:continue
            r=max(a-(u==i) for u,a in enumerate(v))
            for j in range(1,v[i]+1):
                mass=weight*comb(v[i],j)
                raw[j]+=mass
                for t in range(r+1,k):first[t][j]+=mass
            if v[i]>k//2:reject+=weight
    for j in range(1,k+1):
        require(raw[j]*q**j==total*comb(k,j),'uncapped law')
    require(reject>0,'without any cap')
    for t in range(1,k):
        good=sum(orbit(v) for v in profiles(k-1,q) if max(v)<t)
        bad=sum(comb(k-1,i)*(q-1)**(k-1-i) for i in range(t,k))
        require(good+q*bad>=q**(k-1),'union bound')
        require(first[t][1]==k*q*good,'exact marginal')
        for j in range(1,k+1):
            p=F(first[t][j],total*comb(k,j))
            require(p<=F(1,q**j),'joint law')
            require(p<=F(comb(t,j),comb(k,j)),'local cap')
    return total,k*(k-1)

def exp_bounds(x,r=40):
    a=b=F(1)
    for i in range(1,r+1):
        a*=x/i
        b+=a
    require(r+1>x>=0,'geometric remainder input')
    return b,b+a*x/(r+1-x)

def prices():
    # .99/2*(1/1.1-h)-21/200 exceeds .2 with room.
    require(F(99,200)*(F(10,11)-F(1,10**80))-F(21,200)>F(1,4),'price')
    require(F(2,3)+F(1,5)<F(7,8),'second use')
    require(F(1,2)*(F(1,10)+F(1,100))<F(2,30),'binomial')
    lo,hi=exp_bounds(F(5,2))
    require(F(1,hi)>F(8,100) and F(1,lo)<F(9,100),'cut')
    r=1/hi
    require(1/(1+r+r*r+r**3)<F(93,100),'ratio')
    # Beyond 2.5 the cap is needed. The ratio from the proof breaks down at 4.
    lo4,_=exp_bounds(F(4))
    r=1/lo4
    require(1/(1+r+r*r+r**3)>F(95,100),'ratio negative control')
    require(exp_bounds(F(24,10))[0]>10,'log(10)')
    require(F(1,2)>F(4,10)*F(1003,1000),'bonus change')
    require(F(400*24,10*10**5)+F(1,10**5)<F(1,100),'small owner count')
    require(F(9,10)*F(1,20)>F(1,100),'linear margin')
    require(200**2*F(16,1000)>3+F(200*5+1,10**5),'large owner count')
    require(F(99,100)-F(95,100)*F(1002,1000)>F(35,1000),'excess')
    print('prices and change of bonus checked, ratio control fails at 4 as required')

if __name__=='__main__':
    runs=[check(k,q) for q in range(2,7) for k in range(3,12)]
    print('rank and colour pairs',len(runs),'joint tests',sum(n for v,n in runs))
    print('label and target outcomes with orbit multiplicity',sum(v for v,n in runs))
    prices()
