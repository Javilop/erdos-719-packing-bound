module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! Finite product sampling. The fourth power avoids any convention for roots of moments. -/
@[expose] public section
open Real Finset
namespace Sample
set_option autoImplicit false
noncomputable section

variable {ι J O : Type*}

private theorem tangent {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    z * (log x - log z) ≤ x - z := by
  have t := log_le_sub_one_of_pos (div_pos hx hz)
  rw [log_div hx.ne' hz.ne'] at t
  have := mul_le_mul_of_nonneg_left t hz.le
  rwa [mul_sub z (x / z), mul_div_cancel₀ _ hz.ne', mul_one] at this

private theorem padded_agm (s : Finset ι) (r : ι → ℝ) (z : ℝ) (hz : 0 < z)
    (hs : s.card ≤ 4) (hr : ∀ i ∈ s, 0 < r i) (h : z^4 < ∏ i ∈ s, r i) :
    4*z < 4 - s.card + ∑ i ∈ s, r i := by
  have t := log_lt_log (by positivity) h
  rw [log_pow, log_prod (fun i hi => (hr i hi).ne')] at t
  norm_num at t
  have u := sum_le_sum (s := s) (fun i hi => tangent (hr i hi) hz)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at u
  have v := tangent zero_lt_one hz
  rw [log_one] at v
  have h4 : (s.card : ℝ) ≤ 4 := by exact_mod_cast hs
  linarith only [mul_lt_mul_of_pos_left t hz, u,
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr h4)]

/-- A finite law. Zero weights allow different supports for each choice. -/
structure Law (O : Type*) [Fintype O] where
  w : O → ℝ
  pos : ∀ o, 0 ≤ w o
  total : ∑ o, w o = 1

variable [Fintype O]

def Law.mean (p : Law O) (f : O → ℝ) : ℝ := ∑ o, p.w o * f o

theorem Law.some_pos (p : Law O) : ∃ o, 0 < p.w o := by
  obtain ⟨o, _, h⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ o, p.w o ≠ 0 by rw [p.total]; simp)
  exact ⟨o, (p.pos o).lt_of_ne h.symm⟩

theorem Law.mean_mono (p : Law O) {f g : O → ℝ} (h : ∀ o, f o ≤ g o) :
    p.mean f ≤ p.mean g :=
  sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (h o) (p.pos o))

theorem Law.mean_strict (p : Law O) {f g : O → ℝ} (h : ∀ o, f o < g o) :
    p.mean f < p.mean g := by
  obtain ⟨o, ho⟩ := p.some_pos
  exact sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (h u).le (p.pos u))
    ⟨o, mem_univ o, mul_lt_mul_of_pos_left (h o) ho⟩

@[simp] theorem Law.const (p : Law O) (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, p.total, one_mul]

theorem Law.mean_pos (p : Law O) {f : O → ℝ} (hf : ∀ o, 0 < f o) : 0 < p.mean f := by
  rw [← p.const 0]
  exact p.mean_strict hf

theorem Law.add (p : Law O) (f g : O → ℝ) :
    p.mean (fun o => f o + g o) = p.mean f + p.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem Law.scale (p : Law O) (c : ℝ) (f : O → ℝ) :
    p.mean (fun o => c * f o) = c * p.mean f := by
  simp only [mean, mul_sum, mul_left_comm c]

theorem Law.sum_mean (p : Law O) (s : Finset ι) (f : ι → O → ℝ) :
    p.mean (fun o => ∑ i ∈ s, f i o) = ∑ i ∈ s, p.mean (f i) := by
  simp only [mean, mul_sum]
  exact sum_comm

theorem Law.ratio (p : Law O) (f : O → ℝ) (hf : 0 < p.mean f) :
    p.mean (fun o => f o / p.mean f) = 1 := by
  simp only [div_eq_mul_inv, mul_comm _ (p.mean f)⁻¹]
  rw [p.scale, inv_mul_cancel₀ hf.ne']

/-- The Hölder step with up to four varying factors. The remaining factors
are in the fixed multiplier c. -/
theorem Law.four (p : Law O) (s : Finset ι) (f : O → ℝ) (g : ι → O → ℝ) (c : ℝ)
    (hs : s.card ≤ 4) (hf : ∀ o, 0 < f o) (hg : ∀ i ∈ s, ∀ o, 0 < g i o)
    (h : ∀ o, f o ^ 4 ≤ c * ∏ i ∈ s, g i o) :
    (p.mean f)^4 ≤ c * ∏ i ∈ s, p.mean (g i) := by
  by_contra! hbad
  have F := p.mean_pos hf
  have G := fun i hi => p.mean_pos (hg i hi)
  have strict (o : O) :
      4 * (f o / p.mean f) < 4 - s.card + ∑ i ∈ s, g i o / p.mean (g i) := by
    refine padded_agm s (fun i => g i o / p.mean (g i)) _ (div_pos (hf o) F)
      hs (fun i hi => div_pos (hg i hi o) (G i hi)) ?_
    rw [div_pow, prod_div_distrib, div_lt_div_iff₀ (by positivity)
      (prod_pos (fun i hi => G i hi))]
    have t := mul_lt_mul_of_pos_right hbad (prod_pos (s := s) (fun i hi => hg i hi o))
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (h o)
      (prod_pos (fun i hi => G i hi)).le) ?_
    rw [mul_right_comm c, mul_comm (∏ i ∈ s, g i o)]
    exact t
  have u := p.mean_strict (f := fun o => 4 * (f o / p.mean f))
    (g := fun o => 4 - s.card + ∑ i ∈ s, g i o / p.mean (g i)) strict
  rw [p.scale, p.ratio f F, p.add, p.const, p.sum_mean s
    (fun i o => g i o / p.mean (g i))] at u
  rw [sum_congr rfl (fun i hi => p.ratio (g i) (G i hi)), sum_const, nsmul_eq_mul] at u
  linarith

variable [DecidableEq J] (p : J → Law O)
abbrev State (J O : Type*) := J → O

/-- Average over the coordinates in a list. A coordinate not sampled keeps
its initial value. For independent fresh owners take their list without repeats. -/
def avg : List J → (State J O → ℝ) → State J O → ℝ
  | [], f, x => f x
  | j :: js, f, x => (p j).mean fun o => avg js f (Function.update x j o)

variable (js : List J)
theorem avg_pos (f : State J O → ℝ) (hf : ∀ x, 0 < f x) (x : State J O) :
    0 < avg p js f x := by
  induction js generalizing x with
  | nil => exact hf x
  | cons j js ih => exact (p j).mean_pos (fun _ => ih _)

theorem avg_mono {f g : State J O → ℝ} (h : ∀ x, f x ≤ g x) (x : State J O) :
    avg p js f x ≤ avg p js g x := by
  induction js generalizing x with
  | nil => exact h x
  | cons j js ih => exact (p j).mean_mono (fun _ => ih _)

@[simp] theorem avg_const (c : ℝ) (x : State J O) :
    avg p js (fun _ => c) x = c := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => simp only [avg, ih, Law.const]

theorem avg_add (f g : State J O → ℝ) (x : State J O) :
    avg p js (fun y => f y + g y) x = avg p js f x + avg p js g x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => simp only [avg, ih, Law.add]

theorem avg_scale (c : ℝ) (f : State J O → ℝ) (x : State J O) :
    avg p js (fun y => c * f y) x = c * avg p js f x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => simp only [avg, ih, Law.scale]

theorem avg_sum (s : Finset ι) (f : ι → State J O → ℝ) (x : State J O) :
    avg p js (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, avg p js (f i) x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [avg, ih]
    exact (p j).sum_mean s (fun i o => avg p js (f i) (Function.update x j o))

def Ignores (j : J) (f : State J O → ℝ) : Prop :=
  ∀ x o, f (Function.update x j o) = f x

theorem avg_ignores {j : J} {f : State J O → ℝ} (h : Ignores j f) :
    Ignores j (avg p js f) := by
  induction js with
  | nil => exact h
  | cons k ks ih =>
    intro x o
    by_cases h' : j = k
    · subst k
      simp only [avg, Function.update_idem]
    · simp only [avg, Function.update_comm h', ih _ _]

/-- At most four factors may change on updating any sampled coordinate. -/
def FourReads (s : Finset ι) (js : List J) (g : ι → State J O → ℝ) : Prop :=
  ∀ j ∈ js, ∃ t : Finset ι, t ⊆ s ∧ t.card ≤ 4 ∧ ∀ i ∈ s, i ∉ t → Ignores j (g i)

theorem read_four (s : Finset ι) (g : ι → State J O → ℝ) (x : State J O)
    (hg : ∀ i ∈ s, ∀ y, 0 < g i y) (h : FourReads s js g) :
    (avg p js (fun y => ∏ i ∈ s, g i y) x)^4 ≤ ∏ i ∈ s, avg p js (fun y => g i y ^ 4) x := by
  classical
  induction js generalizing x with
  | nil => simp only [avg, prod_pow, le_refl]
  | cons j js ih =>
    obtain ⟨t, hts, ht, hrest⟩ := h j (List.mem_cons_self ..)
    let f := fun y => ∏ i ∈ s, g i y
    let a := fun i y => (g i y)^4
    let c := ∏ i ∈ s \ t, avg p js (a i) x
    have hu (i : ι) (hi : i ∈ s \ t) : Ignores j (avg p js (a i)) := by
      obtain ⟨his, hit⟩ := mem_sdiff.mp hi
      apply avg_ignores
      intro y o
      exact congrArg (· ^ 4) (hrest i his hit y o)
    have hc (o : O) : ∏ i ∈ s \ t, avg p js (a i) (Function.update x j o) = c :=
      prod_congr rfl fun i hi => hu i hi x o
    have htail : FourReads s js g := fun k hk => h k (List.mem_cons_of_mem _ hk)
    have A (o : O) : (avg p js f (Function.update x j o))^4 ≤
        c * ∏ i ∈ t, avg p js (a i) (Function.update x j o) := by
      rw [← hc o, prod_sdiff hts]
      exact ih _ htail
    have rhs : ∏ i ∈ s \ t, avg p (j :: js) (a i) x = c := by
      refine prod_congr rfl (fun i hi => ?_)
      simp only [avg, hu i hi _ _, Law.const]
    change _ ≤ ∏ i ∈ s, avg p (j :: js) (a i) x
    rw [← prod_sdiff hts, rhs]
    exact (p j).four t (fun o => avg p js f (Function.update x j o))
      (fun i o => avg p js (a i) (Function.update x j o)) c ht
      (fun _ => avg_pos p js f (fun y => prod_pos (fun i hi => hg i hi y)) _)
      (fun i hi _ => avg_pos p js (a i) (fun y => pow_pos (hg i (hts hi) y) _) _) A

end
end Sample
