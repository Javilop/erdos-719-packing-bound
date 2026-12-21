/-
Javi Lopez with OpenAI Codex (GPT-6), December 2026.
Ordered-field conclusion from the normalized comparison and the two packing estimates.
-/
module

public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PackingBudget
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- M is Bm. The folded error cap in each estimate is eta*M/10^8. -/
theorem combine (M Y eta C S T X : R) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (heta : 0 ≤ eta) (hu : eta ≤ 1)
    (hfirst : S ≤ M + eta*M/100000000 + 3*Y/1000000)
    (hsecond : T ≤ 1002*M/10000)
    (hpos : S-19*T/2 ≤ X)
    (hprice : C ≤ S - Y - eta*X/100000 + eta*M/100000000) :
    C ≤ M - 2*eta*M/10000000 := by
  have h := mul_nonneg heta hM
  have W : S - 9519*M/10000 ≤ X := by linarith
  have top := mul_le_mul_of_nonneg_left W heta
  have core := mul_le_mul_of_nonneg_left hfirst
    (show 0 ≤ 1-eta/100000 by linarith)
  have s := mul_nonneg heta h
  have u := mul_nonneg heta hY
  linarith only [h,hY,top,core,s,u,hprice]

theorem saving (M Y eta C drop : R) (hM : 0 ≤ M)
    (heta : 0 ≤ eta)
    (hc : C ≤ M - 2*eta*M/10000000)
    (hd : M - eta*M/100000000 ≤ drop) :
    Y-drop+C ≤ Y-eta*M/10000000 := by
  linarith only [mul_nonneg heta hM,hc,hd]

theorem second (M T Y eta : R) (hM : 0 ≤ M) (hY : 2*Y ≤ M)
    (hbound : 0 ≤ T) (heta : eta ≤ 1/100000000)
    (hp : (1-1000*eta-1/1000)*T ≤ M/10+2*Y/1000000+M/1000000) :
    T ≤ 1002*M/10000 := by
  linarith only [mul_le_mul_of_nonneg_right heta hbound,hp,hY,hM]

theorem first (M S Y d : R) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (hd : 0 ≤ d) (hu : d ≤ 1/100000000)
    (hp : (1-1000*d)*S ≤ M+2*Y/1000000+d*M) :
    S ≤ M + 3000*d*M + 3*Y/1000000 := by
  by_contra! h
  have fall := mul_lt_mul_of_pos_left h (show 0 < 1-1000*d by linarith)
  have dm := mul_nonneg hd hM
  have ev := mul_le_mul_of_nonneg_right hu dm
  have ey := mul_le_mul_of_nonneg_right hu hY
  linarith only [hp,fall,dm,ev,ey,hY]

#print axioms first
#print axioms second
#print axioms combine
#print axioms saving
end PackingBudget
