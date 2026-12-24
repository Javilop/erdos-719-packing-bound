module
public import Moment

/-! Class and excess tests immediately after equation (13). -/
@[expose] public section
open Real Finset
namespace Sample
set_option autoImplicit false
noncomputable section

variable {ι J O K : Type*} [Fintype O] [DecidableEq J]
  (p : J → Law O) (js : List J) (s : Finset ι)

/-- The type I class estimate for a fixed class, after allowing self weight two. -/
theorem type_one (f : ι → State J O → ℝ) (x : State J O) (A d : ℝ)
    (hd : 0 ≤ d) (hA : 224*d + 64 ≤ A)
    (hb : ∀ i ∈ s, ∀ y, 0 ≤ f i y ∧ f i y ≤ 2) (hr : FourReads s js f)
    (hm : avg p js (load s f) x ≤ A/16 + 2*d) :
    avg p js (upper (load s f) (A/4-2)) x ≤
      avg p js (load s f) x / 2 * exp (-A/128) := by
  have hμ : 0 ≤ avg p js (load s f) x :=
    (avg_const p js 0 x).symm.le.trans (avg_mono p js (load_nn s f (fun i hi y => (hb i hi y).1)) x)
  exact (rare_tail p js s f x 2 (A/4-2) (by norm_num) hb hr (by linarith)
    (by linarith)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity))

/-- The probability of failure in any of a finite set of classes.
No multiplicative factor depending on the number of classes appears. -/
theorem type_one_union (c : Finset K) (parts : K → Finset ι)
    (f : ι → State J O → ℝ) (x : State J O) (A d : ℝ)
    (hd : 0 ≤ d) (hA : 224*d + 64 ≤ A)
    (hb : ∀ b ∈ c, ∀ i ∈ parts b, ∀ y, 0 ≤ f i y ∧ f i y ≤ 2)
    (hr : ∀ b ∈ c, FourReads (parts b) js f)
    (hm : ∀ b ∈ c, avg p js (load (parts b) f) x ≤ A/16 + 2*d)
    (self : State J O → ℝ) (hu : ∀ y, self y ≤ 2)
    (bad : State J O → ℝ) (hf : ∀ y, bad y ≤ 1)
    (he : ∀ y, 0 < bad y → ∃ b ∈ c, A/4 ≤ load (parts b) f y + self y) :
    avg p js bad x ≤ (∑ b ∈ c, avg p js (load (parts b) f) x) / 2 * exp (-A/128) := by
  let fail := fun b => upper (load (parts b) f) (A/4-2)
  have bd (y) : bad y ≤ ∑ b ∈ c, fail b y := by
    have H (b) (_ : b ∈ c) : 0 ≤ fail b y := by
      unfold fail upper
      split <;> simp
    by_cases h : 0 < bad y
    · obtain ⟨b, hb', hb''⟩ := he y h
      refine le_trans (b := fail b y) ?_ (single_le_sum H hb')
      unfold fail upper
      rw [ite_eq_left (show A/4-2 ≤ load (parts b) f y by linarith [hu y])]
      exact hf y
    · exact (not_lt.mp h).trans (sum_nonneg H)
  refine (avg_mono p js bd x).trans ?_
  rw [avg_sum]
  simp only [div_eq_mul_inv, sum_mul]
  refine sum_le_sum (fun b h => ?_)
  simpa only [fail, div_eq_mul_inv] using type_one p js (parts b) f x A d hd hA (hb b h) (hr b h) (hm b h)

/-- Optimize the elementary quadratic exponential estimate. -/
theorem exponent {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ μ * (exp a - 1) - a*(μ+r) ≤ -min r (r^2/μ) / 4 := by
  let a := min 1 (r/(2*μ))
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha' : a ≤ 1 := min_le_left _ _
  have ea : exp a - 1 - a ≤ a^2 :=
    (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (by rw [abs_of_pos ha];exact ha'))
  have u : 2*μ*a ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*μ)).mp (min_le_right _ _)
  have v : min r (r^2/μ) ≤ 2*r*a := by
    unfold a
    rcases min_choice (1 : ℝ) (r/(2*μ)) with h | h <;> rw [h]
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by field_simp; exact le_rfl)
  refine ⟨a, ha, ?_⟩
  linarith only [v, mul_le_mul_of_nonneg_left ea hμ.le, mul_le_mul_of_nonneg_right u ha.le]

/-- The first upper tail after (13) with its stated constant 16. -/
theorem excess_tail (f : ι → State J O → ℝ) (x : State J O) (H μ r : ℝ)
    (hH : 0 < H) (hμ : 0 < μ) (hr : 0 < r)
    (hb : ∀ i ∈ s, ∀ y, 0 ≤ f i y ∧ f i y ≤ H) (hf : FourReads s js f)
    (hm : avg p js (load s f) x ≤ μ) :
    avg p js (upper (load s f) (μ+r)) x ≤ exp (-min r (r^2/μ)/(16*H)) := by
  obtain ⟨a, ha, hed⟩ := exponent hμ hr
  let v := a/(4*H)
  have hv : 0 ≤ v := by unfold v; positivity
  have B := moment p js s f x H v hH hb hf
  rw [show 4*v*H = a by unfold v;field_simp] at B
  have A (y : State J O) : exp (v*(μ+r)) * upper (load s f) (μ+r) y ≤ exp (v*load s f y) := by
    unfold upper
    split
    next h =>
      rw [mul_one]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hv)
    next _ =>
      rw [mul_zero]
      exact (exp_pos _).le
  have T := (avg_mono p js A x).trans B
  rw [avg_scale] at T
  apply le_of_mul_le_mul_left _ (exp_pos (v*(μ+r)))
  refine T.trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  have D := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (one_le_exp_iff.mpr ha.le))
  unfold v
  field_simp
  linarith

end
end Sample
