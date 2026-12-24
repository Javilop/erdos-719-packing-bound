import Cond

/-! Independent statements for the sampling step of the packing bound.
The bounded weights and the geometry of the actual rows are visible here. -/

open Real Finset Sample
namespace SamplingCheck
set_option autoImplicit false

theorem neighbours : ∀ {V : Type*} [DecidableEq V] (f d : Finset V) (s : Finset (Finset V)),
    f.card = d.card → 2 ≤ (f \ d).card →
    (∀ g ∈ s, g.card = f.card ∧ (f \ g).card ≤ 1 ∧ (g \ d).card ≤ 1) →
    s.card ≤ 4 :=
  @Sample.four_neighbours

theorem expectation : ∀ {V : Type*} [DecidableEq V] (p : Finset V → Law Bool)
    (own : Finset V → Finset (Finset V)) (z : Finset V → ℝ) (g : Finset V)
    (js : List (Finset V)) (x : Finset V → Bool) (r : ℝ),
    (∀ j ∈ js, (p j).w true = r) → js.Nodup →
    (∀ j ∈ own g, j ∉ js → x j = true) →
    avg p js (fun y => if ∀ d ∈ own g, y d = true then z g else 0) x =
      z g * r ^ ((own g ∩ js.toFinset).card) :=
  @Sample.conditional_mean

theorem equation13 : ∀ {V : Type*} [DecidableEq V] (a : Finset V)
    (js : List (Finset V)) (s : Finset (Finset V)) (p : Finset V → Law Bool)
    (x : Finset V → Bool) (own : Finset V → Finset (Finset V)) (z : Finset V → ℝ) (v H : ℝ),
    ((∀ d ∈ js, a.card = d.card ∧ 2 ≤ (a \ d).card) ∧
      ∀ b ∈ s, b.card = a.card ∧ (a \ b).card ≤ 1 ∧ ∀ d ∈ own b, (b \ d).card ≤ 1) →
    0 < H → (∀ b ∈ s, 0 ≤ z b ∧ z b ≤ H) →
    avg p js (fun y => exp (v * ∑ i ∈ s, retained own z i y)) x ≤
      exp (avg p js (fun y => ∑ i ∈ s, retained own z i y) x * (exp (4*v*H)-1)/(4*H)) :=
  @Sample.owner_moment

theorem excess : ∀ {ι J O : Type*} [Fintype O] [DecidableEq J] (p : J → Law O)
    (js : List J) (s : Finset ι) (f : ι → (J → O) → ℝ) (x : J → O) (H μ r : ℝ),
    0 < H → 0 < μ → 0 < r →
    (∀ i ∈ s, ∀ y, 0 ≤ f i y ∧ f i y ≤ H) → FourReads s js f →
    avg p js (load s f) x ≤ μ →
    avg p js (fun y => if μ+r ≤ load s f y then 1 else 0) x ≤
      exp (-min r (r^2/μ)/(16*H)) :=
  @Sample.excess_tail

theorem rare : ∀ {ι J O : Type*} [Fintype O] [DecidableEq J] (p : J → Law O)
    (js : List J) (s : Finset ι) (f : ι → (J → O) → ℝ) (x : J → O) (H M : ℝ),
    0 < H → (∀ i ∈ s, ∀ y, 0 ≤ f i y ∧ f i y ≤ H) → FourReads s js f →
    7 * avg p js (load s f) x ≤ 2*M → 4*H ≤ M →
    avg p js (fun y => if M ≤ load s f y then 1 else 0) x ≤
      (avg p js (load s f) x / H) * exp (-M/(8*H)) :=
  @Sample.rare_tail

theorem classes : ∀ {V : Type*} [DecidableEq V] (p : Finset V → Law Bool)
    (own : Finset V → Finset (Finset V)) (z : Finset V → ℝ)
    {K : Type*} (a : Finset V) (js : List (Finset V)) (c : Finset K)
    (parts : K → Finset (Finset V)) (x : Finset V → Bool) (A d r : ℝ),
    (∀ j ∈ js, (p j).w true = r) → js.Nodup →
    (∀ b ∈ c, ∀ i ∈ parts b, ∀ j ∈ own i, j ∉ js → x j = true) →
    0 ≤ d → 224*d + 64 ≤ A →
    (∀ b ∈ c, Geometry a js (parts b) own) →
    (∀ b ∈ c, ∀ i ∈ parts b, 0 ≤ z i ∧ z i ≤ 2) →
    (∀ b ∈ c, (∑ i ∈ parts b, z i * r ^ ((own i ∩ js.toFinset).card)) ≤ A/16 + 2*d) →
    ∀ self : (Finset V → Bool) → ℝ, (∀ y, self y ≤ 2) →
    ∀ bad : (Finset V → Bool) → ℝ, (∀ y, bad y ≤ 1) →
    (∀ y, 0 < bad y → ∃ b ∈ c, A/4 ≤ (∑ i ∈ parts b, retained own z i y) + self y) →
    avg p js bad x ≤ (∑ b ∈ c, ∑ i ∈ parts b, z i * r ^ ((own i ∩ js.toFinset).card)) /
      2 * exp (-A/128) :=
  @Sample.conditional_classes

end SamplingCheck

#print axioms Sample.Law.some_pos
#print axioms Sample.Law.mean_mono
#print axioms Sample.Law.mean_strict
#print axioms Sample.Law.const
#print axioms Sample.Law.mean_pos
#print axioms Sample.Law.add
#print axioms Sample.Law.scale
#print axioms Sample.Law.sum_mean
#print axioms Sample.Law.ratio
#print axioms Sample.Law.four
#print axioms Sample.avg_pos
#print axioms Sample.avg_mono
#print axioms Sample.avg_const
#print axioms Sample.avg_add
#print axioms Sample.avg_scale
#print axioms Sample.avg_sum
#print axioms Sample.avg_ignores
#print axioms Sample.read_four
#print axioms Sample.chord
#print axioms Sample.moment
#print axioms Sample.upper_nn
#print axioms Sample.load_nn
#print axioms Sample.centred
#print axioms Sample.keep_mean
#print axioms Sample.rare_tail
#print axioms Sample.type_one
#print axioms Sample.type_one_union
#print axioms Sample.exponent
#print axioms Sample.excess_tail
#print axioms Sample.four_neighbours
#print axioms Sample.geometry_reads
#print axioms Sample.retained_bounds
#print axioms Sample.owner_moment
#print axioms Sample.owner_classes
#print axioms Sample.forced_out
#print axioms Sample.conditional_mean
#print axioms Sample.class_mean
#print axioms Sample.conditional_classes
#print axioms SamplingCheck.neighbours
#print axioms SamplingCheck.expectation
#print axioms SamplingCheck.equation13
#print axioms SamplingCheck.excess
#print axioms SamplingCheck.rare
#print axioms SamplingCheck.classes
