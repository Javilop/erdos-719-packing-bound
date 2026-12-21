/-
Javi Lopez with OpenAI Codex (GPT-6), December 2026.
Ordered-field inequalities used by the stopping argument and the two-test comparison.
-/
module

public import Mathlib.Tactic.Linarith

@[expose] public section

namespace CappedRates
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem four_product (a b c d : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b*c*d ≤ ((a+b+c+d)/4)^4 := by
  have p : 0 ≤ (a-b)^2*(c+d)^2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have q : 0 ≤ a*b*(c-d)^2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have h : 0 ≤ (a+b-c-d)^2*((a+b+c+d)^2 + 4*(a+b)*(c+d)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg
      (mul_nonneg (by norm_num) (add_nonneg ha hb)) (add_nonneg hc hd)))
  linarith only [p,q,h]

theorem jump (a b c d s : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : s^4 = a*b*c*d) :
    s-1 ≤ -((1-a)+(1-b)+(1-c)+(1-d))/4 := by
  have hp := four_product a b c d ha hb hc hd
  let v := (a+b+c+d)/4
  have hv : 0 ≤ v := by unfold v; linarith
  have hx : s ≤ v := by
    by_contra! h
    have B : v^2 < s^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < s+v by linarith)]
    have C : v^4 < s^4 := by
      nlinarith [mul_pos (sub_pos.mpr B) (show 0 < s^2+v^2 by nlinarith)]
    unfold v at C
    linarith
  unfold v at hx
  linarith

theorem contribution (x K d r h : R) (hx : 0 ≤ x)
    (hazard : K-d-r ≤ h) :
    (K-d-r)*x/4 - h*x/4 ≤ 0 := by
  linarith only [mul_le_mul_of_nonneg_right hazard hx]

theorem inverse_clock (p t u : R) (hp : 0 ≤ p) (hu : 0 ≤ u) (ht : 2*u ≤ t) :
    u ≤ p*t+(1-p)^2*u := by
  linarith only [mul_le_mul_of_nonneg_left ht hp, mul_nonneg (sq_nonneg p) hu]

theorem two_tests (S T B M : R) (h1 : 99*B ≤ 100*S) (h2 : 10000*T ≤ 1002*B)
    (hm : S-19*T/2 ≤ M) (hb : 0 ≤ B) :
    35*B ≤ 1000*M := by
  linarith

theorem final_bound (D J excess z : R)
    (hz : 0 ≤ z) (hj : J ≤ D+z/20+excess/100)
    (he : 0 ≤ excess) (hd : 7*z/2+excess ≤ J) :
    2*z ≤ D := by linarith

#print axioms four_product
#print axioms jump
#print axioms contribution
#print axioms inverse_clock
#print axioms two_tests
#print axioms final_bound
end CappedRates
