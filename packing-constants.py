"""Companion arithmetic for the 93hp3h reading, Python 3 standard library.
This checks inequalities on the entire half-line L=log(k)>=1000.
It contains no probability model, external execution or network use.
"""
from fractions import Fraction as F
from math import factorial

def ten(q):
    return F(10)**q

class Mono:
    """c * k^a * (log k)^b, with c>0. All parameters rational."""
    def __init__(self,c,a=0,b=0):
        self.c,self.a,self.b=F(c),F(a),F(b)
        if self.c<=0:raise ValueError(c)
    @staticmethod
    def to(x):
        return x if isinstance(x,Mono) else Mono(x)
    def __mul__(self,x):
        x=Mono.to(x)
        return Mono(self.c*x.c,self.a+x.a,self.b+x.b)
    __rmul__=__mul__
    def __truediv__(self,x):
        x=Mono.to(x)
        return Mono(self.c/x.c,self.a-x.a,self.b-x.b)
    def __rtruediv__(self,x):
        return Mono.to(x)/self
    def __pow__(self,p):
        if not isinstance(p,int):raise TypeError(p)
        return Mono(self.c**p,self.a*p,self.b*p)

checks=0
def ge(x,y):
    # For L>=1000 the log derivative of x/y in L is a+b/L.
    # After clearing fractional exponents the endpoint is bounded by
    # e^1000>10^400, itself following from the Taylor lower bound on e^5.
    r=Mono.to(x)/y
    if r.a<0 or r.a+r.b/1000<0:raise ValueError(('nonmonotone',r.__dict__))
    den=r.a.denominator*r.b.denominator
    e=(400*r.a+3*r.b)*den
    if e.denominator!=1: raise ValueError(e)
    return r.c**den*ten(int(e))>=1

def test(x,y):
    global checks
    if not ge(x,y):raise ArithmeticError((Mono.to(x)/y).__dict__)
    checks+=1

test(sum(F(5)**i/factorial(i) for i in range(8)),100)
L=Mono(1,0,1)
k=Mono(1,1,0)
h=ten(-80)
B=k*h
U=Mono(ten(-40),F(1,2),F(1,2))
z=ten(-7)*U
delta=ten(-12)/U
Q=Mono(1,F(1,10))
Alo=10**6*L*Q
Ahi=2*Alo
Af=ten(-11)*k/L**2 # universal lower bound
rho=ten(-4)/L       # universal lower bound
W=ten(17)*U*L
t0=5*W/k
theta=k/(Q*L**6)
u=ten(-5)*L/U
# Sections 3-8
test(L,1000)
test(z,10**5)
test(B,1000*U)
test(B/10,21*U)
test(1,1000*L**2/U)
test(k/100,2*W)
test(U,10**10)
test(k,10**9)
test(k/100,10*L)
test(ten(-10)*z,1/k**99)
test(ten(-10)*z,4*h*z)
test(ten(-11)*U,3000*delta*B)
test(ten(-11)*U,7*B/W)
test(ten(-10),u)
test(F(99,100)*(F(10,11)-h)/2-F(21,200),F(1,5))
test(F(45,1000)-F(1,100),3/L)
test(F(1,100),ten(-5)*(400*F(231,100)+1))
test(F(1,10**6),10**9*2*h)
test(h,1/k)
# Sections 9-13
d=41*L             # upper bound on ceil(40L)
test(ten(-10),delta)
test(ten(-12)*delta*k,Q)
test(k,d**2*1000)
test(k*rho,100*d)
test(Af,300*d)
test(Alo,10000*L)
test(Alo/256,100*L)
test(Af/256,100*L)
test(k*rho**2/4096,100*L)
test(k/10000,100*L)
test(k**20*delta**2/11264,100*L)
test(k**3,1000*L)
test(k**2,10**5*k*L)
test(delta/16,3/k**19)
test(k/(32*10**8*(22*L)**2),2*h)
# Sections 14-21
test(Q,3**12)
test(k/100,10*W)
test(ten(-4),t0)
test(ten(-7),t0*L)
test(ten(-3)*delta/L,88*Ahi*L/k)
test(ten(-3)*delta/L,4*Q/k)
test(ten(-2)/L**6,2*Ahi*t0)
test(ten(-3),10*(t0/delta)/L**4)
test(ten(-3),t0/delta/L**2)
test(theta*delta/(80*L),100*L)
test(k**2,theta*t0*k)
test(k*rho/100,Q)
test(k*rho**2/(1000*Q),100*L)
test(Af/100,Q)
test(Af/(32*Q),100*L)
test(Alo/(32*Q),100*L)
test(k/(200*Q),100*L)
test(k**2*delta/8,100*L)
test(delta/1000,1/k**8)
test(1/(100*Q),1/k)
test(k,10*L**3)
# Sections 22-23
test(delta/100,Mono(1,F(-9,10)))
test(delta,10/k**5)
test(ten(-3),3*delta*1000)
test(ten(-3),2*L/k**10)
test(ten(-4),100*h)
test(F(1002,1000)*F(999,1000)/10,F(1,10)+ten(-6)+ten(-7))
test(ten(-5)*(1-F(95,10)*F(1002,1000)/10)-2*ten(-11),2*ten(-7))
print('PASS',checks,'uniform arithmetic comparisons for log k >= 1000')
# Negative controls. A fifth simultaneous deletion cannot be controlled
# by the four-neighbour drift. The mesh proof also fails for exponent 1/2.
if not F(5,4)*F(9,10)>1:raise ArithmeticError('jump control missed')
try:
    ge(k/Mono(1,F(1,2))/L**6 *delta/(80*L),100*L)
except ValueError:pass
else:raise ArithmeticError('mesh control missed')
if ge(ten(-5)*(1-F(10)*F(1002,1000)/10)+ten(-7),2*ten(-7)):
    raise ArithmeticError('budget control missed')
print('PASS 3 negative controls')
