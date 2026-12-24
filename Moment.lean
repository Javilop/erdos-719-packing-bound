module
public import ReadFour
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The sampling moment bound (13) for finite independent choices, including conditioned coordinates. -/
@[expose] public section
open Real Finset
namespace Sample
set_option autoImplicit false
noncomputable section

variable {ι J O : Type*} [Fintype O] [DecidableEq J]
  (p : J → Law O) (js : List J) (s : Finset ι)

/-- Each load is a sum of the retained weights. -/
def load (f : ι → State J O → ℝ) (x : State J O) : ℝ := ∑ i ∈ s, f i x

theorem chord (v H t : ℝ) (hH : 0 < H) (ht : 0 ≤ t) (htH : t ≤ H) :
    exp (v*t) ≤ 1 + ((exp (v*H)-1)/H)*t := by
  have b : t/H ≤ 1 := (div_le_one hH).mpr htH
  have z := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (v*H))
    (sub_nonneg.mpr b) (div_nonneg ht hH.le) (sub_add_cancel 1 (t/H))
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_zero, zero_add, exp_zero, show t/H*(v*H) = v*t by field_simp] at z
  exact z.trans (le_of_eq (by ring))

theorem moment (f : ι → State J O → ℝ) (x : State J O) (H v : ℝ)
    (hH : 0 < H) (hb : ∀ i ∈ s, ∀ y, 0 ≤ f i y ∧ f i y ≤ H) (hr : FourReads s js f) :
    avg p js (fun y => exp (v * load s f y)) x ≤
    exp (avg p js (load s f) x * (exp (4*v*H) - 1) / (4*H)) := by
  let c := (exp (4*v*H) - 1) / H
  let g := fun i y => exp (v*f i y)
  have rg : FourReads s js g := by
    intro j hj
    obtain ⟨t, hts, ht, h⟩ := hr j hj
    refine ⟨t, hts, ht, fun i hi hi' y o => ?_⟩
    simp only [g, h i hi hi' y o]
  have h4 (i) (hi : i ∈ s) : avg p js (fun y => g i y ^ 4) x ≤ exp (c * avg p js (f i) x) := by
    calc
      _ ≤ avg p js (fun y => 1 + c * f i y) x := by
        apply avg_mono
        intro y
        unfold g
        rw [← exp_nat_mul]
        norm_num
        rw [← mul_assoc]
        exact chord _ H _ hH (hb i hi y).1 (hb i hi y).2
      _ = 1 + c * avg p js (f i) x := by rw [avg_add, avg_scale, avg_const]
      _ ≤ _ := by rw [add_comm]; exact add_one_le_exp _
  have bound := read_four p js s g x (fun _ _ _ => exp_pos _) rg
  have prod := prod_le_prod₀
    (fun i (_ : i ∈ s) =>
      (avg_pos p js (fun y => g i y ^ 4) (fun y => pow_pos (exp_pos _) _) x).le) h4
  have U := bound.trans prod
  rw [← exp_sum, ← mul_sum, ← avg_sum] at U
  have fg : (fun y => ∏ i ∈ s, g i y) = fun y => exp (v*load s f y) := by
    funext y
    simp only [load, g, mul_sum, exp_sum]
  rw [fg] at U
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (exp_pos _).le
  rw [← exp_nat_mul]
  norm_num
  exact U.trans (le_of_eq (congrArg exp (by unfold c load;ring)))

def upper (X : State J O → ℝ) (M : ℝ) (x : State J O) : ℝ :=
  if M ≤ X x then 1 else 0

theorem upper_nn (X : State J O → ℝ) (M : ℝ) (x : State J O) :
    0 ≤ avg p js (upper X M) x := by
  rw [← avg_const p js 0 x]
  apply avg_mono
  intro y
  unfold upper
  split <;> simp

omit [Fintype O] [DecidableEq J] in
theorem load_nn (f : ι → State J O → ℝ) (hf : ∀ i ∈ s, ∀ y, 0 ≤ f i y)
    (x : State J O) : 0 ≤ load s f x := sum_nonneg (fun i hi => hf i hi x)

theorem centred (X : State J O → ℝ) (x : State J O) (v M : ℝ)
    (hv : 0 ≤ v) (hx : ∀ y, 0 ≤ X y) :
    (exp (v*M) - 1) * avg p js (upper X M) x + 1 ≤ avg p js (fun y => exp (v*X y)) x := by
  rw [← avg_scale, ← avg_const p js 1 x, ← avg_add]
  apply avg_mono
  intro y
  unfold upper
  split
  next h => simpa only [avg_const, mul_one, sub_add_cancel] using
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hv) :
      exp (v * M) ≤ exp (v * X y))
  next _ =>
    rw [mul_zero, zero_add]
    exact one_le_exp_iff.mpr (mul_nonneg hv (hx y))

theorem keep_mean {a b μ t : ℝ} (ht : 0 ≤ t) (ha : 2*a ≤ μ)
    (hab : 2*a ≤ b) (hb : 1 ≤ b) (hμ : 0 ≤ μ)
    (h : (exp b - 1)*t + 1 ≤ exp a) : t ≤ μ * exp (-b/2) := by
  have e2 : 2 ≤ exp b := by linarith [add_one_le_exp b]
  have e1 : exp a - 1 ≤ a * exp a := by
    have := mul_le_mul_of_nonneg_right (add_one_le_exp (-a)) (exp_pos a).le
    rw [← exp_add, neg_add_cancel, exp_zero] at this
    linarith
  apply le_of_mul_le_mul_right _ (exp_pos b)
  calc
    t * exp b ≤ 2 * ((exp b - 1) * t) := by nlinarith
    _ ≤ 2 * (exp a - 1) := by linarith
    _ ≤ μ * exp a := by linarith [mul_le_mul_of_nonneg_right ha (exp_pos a).le]
    _ ≤ μ * exp (-b/2 + b) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hμ
    _ = _ := by rw [exp_add, mul_assoc]

/-- A tail estimate with the prefactor intact, including a zero mean.
It suffices that the mean be at most 2/7 of the threshold. -/
theorem rare_tail (f : ι → State J O → ℝ) (x : State J O) (H M : ℝ)
    (hH : 0 < H) (hb : ∀ i ∈ s, ∀ y, 0 ≤ f i y ∧ f i y ≤ H) (hr : FourReads s js f)
    (hm : 7 * avg p js (load s f) x ≤ 2*M) (hM : 4*H ≤ M) :
    avg p js (upper (load s f) M) x ≤ (avg p js (load s f) x / H) * exp (-M/(8*H)) := by
  let μ := avg p js (load s f) x
  have nn := load_nn s f (fun i hi y => (hb i hi y).1)
  have hμ : 0 ≤ μ := (avg_const p js 0 x).symm.le.trans (avg_mono p js nn x)
  have d := (centred p js (load s f) x (1/(4*H)) M (by positivity) nn).trans
    (moment p js s f x H _ hH hb hr)
  rw [show 4*(1/(4*H))*H = 1 by field_simp, show 1/(4*H)*M = M/(4*H) by ring] at d
  have e : exp 1 - 1 ≤ 7/4 := by linarith [exp_one_lt_d9]
  have he := mul_le_mul_of_nonneg_left e hμ
  rw [show -M/(8*H) = -(M/(4*H))/2 by ring]
  refine keep_mean (a := μ * (exp 1 - 1) / (4*H)) (upper_nn p js _ _ x) ?_ ?_
    ((one_le_div (by positivity : 0 < 4*H)).mpr hM) (div_nonneg hμ hH.le) d
  · field_simp
    linarith
  · change 7 * μ ≤ 2*M at hm
    field_simp
    linarith

end
end Sample
