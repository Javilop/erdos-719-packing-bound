module
public import Owners

/-! Conditional expectations of a single retained row and of a class. -/
@[expose] public section
open Real Finset
namespace Sample
set_option autoImplicit false
noncomputable section

variable {V : Type*} [DecidableEq V]
  (p : Finset V → Law Bool) (own : Finset V → Finset (Finset V)) (z : Finset V → ℝ)
  (b : Finset V)

theorem forced_out (js : List (Finset V)) (x : Finset V → Bool) (d : Finset V)
    (hd : d ∈ own b) (hj : d ∉ js) (hx : x d = false) :
    avg p js (retained own z b) x = 0 := by
  induction js generalizing x with
  | nil =>
    have h : ¬ ∀ i ∈ own b, x i = true := fun r => by
      have := r d hd
      simp only [hx, Bool.false_eq_true] at this
    simp [avg, retained, h]
  | cons j js ih =>
    rw [List.mem_cons, not_or] at hj
    have H (o : Bool) : avg p js (retained own z b) (Function.update x j o) = 0 :=
      ih _ hj.2 (by rw [Function.update_of_ne hj.1];exact hx)
    simp only [avg,H,Law.const]

/-- Owners not resampled that belong to this row are already retained.
No restriction is imposed on the unused coordinates. -/
theorem conditional_mean (js : List (Finset V)) (x : Finset V → Bool) (r : ℝ)
    (hr : ∀ j ∈ js, (p j).w true = r) (hj : js.Nodup)
    (hx : ∀ d ∈ own b, d ∉ js → x d = true) :
    avg p js (retained own z b) x = z b * r ^ ((own b ∩ js.toFinset).card) := by
  induction js generalizing x with
  | nil =>
    have H : ∀ d ∈ own b, x d = true := fun d hd => hx d hd (List.not_mem_nil)
    rw [avg,retained,ite_eq_left H]
    simp
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hj
    have he : ∀ d ∈ own b, d ∉ js → d ≠ j → x d = true :=
      fun d hd hn hne => hx d hd (by simp [hne, hn])
    have hr' := fun d (h : d ∈ js) => hr d (List.mem_cons_of_mem _ h)
    let m := z b * r ^ ((own b ∩ js.toFinset).card)
    by_cases h : j ∈ own b
    · have hfalse := forced_out p own z b js (Function.update x j false) j h hj
        (Function.update_self ..)
      have htrue : avg p js (retained own z b) (Function.update x j true) = m := by
        refine ih _ hr' hjs ?_
        intro d hd hn
        by_cases H : d = j
        · subst d; exact Function.update_self ..
        · rw [Function.update_of_ne H];exact he d hd hn H
      have I : own b ∩ (j :: js).toFinset = insert j (own b ∩ js.toFinset) := by
        ext d
        by_cases H : d = j
        · simp [H,h]
        · simp [H]
      rw [I,card_insert_of_notMem (by simp [hj]),pow_succ,← mul_assoc,avg,Law.mean,
        Fintype.sum_bool, htrue,hfalse,hr j (by simp),mul_zero,add_zero]
      exact mul_comm _ _
    · have H (o : Bool) : avg p js (retained own z b) (Function.update x j o) = m := by
        refine ih _ hr' hjs ?_
        intro d hd hn
        have hne : d ≠ j := by rintro rfl; exact h hd
        rw [Function.update_of_ne hne]
        exact he d hd hn hne
      have I : own b ∩ (j :: js).toFinset = own b ∩ js.toFinset := by
        ext d
        by_cases J : d = j
        · simp [J,h]
        · simp [J]
      simp only [I,avg,H,Law.const,m]

theorem class_mean (s : Finset (Finset V)) (js : List (Finset V))
    (x : Finset V → Bool) (r : ℝ)
    (hr : ∀ j ∈ js, (p j).w true = r) (hj : js.Nodup)
    (hx : ∀ b ∈ s, ∀ d ∈ own b, d ∉ js → x d = true) :
    avg p js (load s (retained own z)) x = ∑ b ∈ s, z b * r ^ ((own b ∩ js.toFinset).card) := by
  unfold load
  rw [avg_sum]
  exact sum_congr rfl fun b hb => conditional_mean p own z b js x r hr hj (hx b hb)

/-- Conditional class deletion with the explicit means from the sample.
After retention of the focal row, put all its owners at true in x,
and put every other relevant owner once in js. -/
theorem conditional_classes {K : Type*} (a : Finset V) (js : List (Finset V)) (c : Finset K)
    (parts : K → Finset (Finset V)) (x : Finset V → Bool) (A d r : ℝ)
    (hp : ∀ j ∈ js, (p j).w true = r) (hj : js.Nodup)
    (hx : ∀ b ∈ c, ∀ i ∈ parts b, ∀ j ∈ own i, j ∉ js → x j = true)
    (hd : 0 ≤ d) (hA : 224*d + 64 ≤ A)
    (hg : ∀ b ∈ c, Geometry a js (parts b) own)
    (hz : ∀ b ∈ c, ∀ i ∈ parts b, 0 ≤ z i ∧ z i ≤ 2)
    (hm : ∀ b ∈ c, (∑ i ∈ parts b, z i * r ^ ((own i ∩ js.toFinset).card)) ≤ A/16 + 2*d)
    (self : State (Finset V) Bool → ℝ) (hu : ∀ y, self y ≤ 2)
    (bad : State (Finset V) Bool → ℝ) (hf : ∀ y, bad y ≤ 1)
    (he : ∀ y, 0 < bad y → ∃ b ∈ c, A/4 ≤ load (parts b) (retained own z) y + self y) :
    avg p js bad x ≤ (∑ b ∈ c, ∑ i ∈ parts b, z i * r ^ ((own i ∩ js.toFinset).card)) /
      2 * exp (-A/128) := by
  have E := fun b hb => class_mean p own z (parts b) js x r hp hj (hx b hb)
  rw [← sum_congr (s₁ := c) rfl E]
  exact owner_classes a js c parts p x own z A d hd hA hg hz
    (fun b hb => (E b hb).le.trans (hm b hb)) self hu bad hf he

end
end Sample
