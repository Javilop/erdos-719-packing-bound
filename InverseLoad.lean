/-
Javi Lopez with OpenAI Codex (GPT-6), December 2026.
The clock and load in the first two lemmas are normalized by the rank.
-/
module

public import Mathlib.Tactic.Linarith

@[expose] public section

namespace InverseLoad
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem normalized_high (x p H : R) (hx : H*x=1) (hh : 1/4 ≤ H) :
    p-H*p^2 + (x-p)^2/8 ≤ x-p := by
  have E := congrArg (fun t => t*(x-2*p)) hx
  have M := mul_le_mul_of_nonneg_right hh (sq_nonneg (x-p))
  linarith only [M,E,sq_nonneg (x-p)]

theorem normalized_floor (p H : R) (hp : 0 ≤ p) (hu : p ≤ 1) (hh : 0 ≤ H) :
    p-H*p^2+(4-p)^2/8 ≤ 4-p := by
  have M := mul_nonneg hh (sq_nonneg p)
  have T := mul_nonneg hp (sub_nonneg.mpr hu)
  linarith only [M,T,hu]

theorem curvature (t v integral k : R)
    (ht : t^2 ≤ k*v/96)
    (hl : integral+k*v/8 ≤ t) :
    integral ≤ t-12*t^2 := by
  linarith only [ht,hl]

theorem loss (p G r : R) (hp : 0 ≤ p) (hr : r ≤ G) :
    (1-2*p)*G ≤ (1-p)*G-p*r := by
  linarith only [mul_le_mul_of_nonneg_left hr hp]

theorem product_drift (a b c d : R) (ha : 0 ≤ a)
    (hg : b*(1+c)+d ≤ 0) : a*(b*(1+c)+d) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos ha hg

#print axioms normalized_high
#print axioms normalized_floor
#print axioms curvature
#print axioms loss
#print axioms product_drift
end InverseLoad
