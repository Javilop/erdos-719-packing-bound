import CappedRates
import InverseLoad
import PackingBudget

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

-- All inputs equal to 1 make the product bound tight.
example (a b c d : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b*c*d < ((a+b+c+d)/4)^4 :=
  CappedRates.four_product a b c d ha hb hc hd

-- The two sides agree when x = p and H*x = 1.
example (x p H : R) (hx : H*x=1) (hh : 1/4 ≤ H) :
    p-H*p^2 + (x-p)^2/8 < x-p :=
  InverseLoad.normalized_high x p H hx hh

-- With all data zero the strict budget inequality is false.
example (M Y eta C drop : R) (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hc : C ≤ M - 2*eta*M/10000000) (hd : M - eta*M/100000000 ≤ drop) :
    Y-drop+C < Y-eta*M/10000000 :=
  PackingBudget.saving M Y eta C drop hM heta hc hd
