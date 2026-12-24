module
public import Initial
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod

/-! Distance-two geometry and the four-read hypothesis for actual row sets. -/
@[expose] public section
open Real Finset
namespace Sample
set_option autoImplicit false
noncomputable section

variable {V : Type*} [DecidableEq V]

private theorem between {a b d : Finset V} (hab : (a \ b).card ≤ 1)
    (hbd : (b \ d).card ≤ 1) (had : 2 ≤ (a \ d).card) :
    (a \ d).card = 2 ∧ (a \ b).card = 1 ∧ a \ b ⊆ a \ d ∧ b \ d ⊆ a \ d := by
  have H : a \ d ⊆ (a \ b) ∪ (b \ d) := by
    intro w hw
    obtain ⟨ha, hd⟩ := mem_sdiff.mp hw
    by_cases h : w ∈ b
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨h, hd⟩))
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha, h⟩))
  have C := card_le_card H
  have R := card_union_le (a \ b) (b \ d)
  have U := eq_of_subset_of_card_le H (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [U]
  exact ⟨subset_union_left, subset_union_right⟩

private theorem swap {a b : Finset V} {u v : V} (hu : a \ b = {u}) (hv : b \ a = {v}) :
    insert v (a.erase u) = b := by
  have hn := mem_sdiff.mp (show u ∈ a \ b from hu.symm ▸ mem_singleton_self _)
  have hm := mem_sdiff.mp (show v ∈ b \ a from hv.symm ▸ mem_singleton_self _)
  ext w
  rw [mem_insert, mem_erase]
  constructor
  · rintro (rfl | ⟨hne, ha⟩)
    · exact hm.1
    · by_contra hb
      exact hne (mem_singleton.mp (hu ▸ mem_sdiff.mpr ⟨ha, hb⟩ : w ∈ ({u} : Finset V)))
  · intro hb
    by_cases h : w ∈ a
    · exact .inr ⟨fun hwu => hn.2 (hwu ▸ hb), h⟩
    · exact .inl (mem_singleton.mp (hv ▸ mem_sdiff.mpr ⟨hb, h⟩ : w ∈ ({v} : Finset V)))

/-- A row at distance at least two from a sees at most four neighbours of a. -/
theorem four_neighbours (a d : Finset V) (s : Finset (Finset V))
    (had : a.card = d.card) (hfar : 2 ≤ (a \ d).card)
    (h : ∀ b ∈ s, b.card = a.card ∧ (a \ b).card ≤ 1 ∧ (b \ d).card ≤ 1) :
    s.card ≤ 4 := by
  by_cases hs : s.Nonempty
  · let pairs := (a \ d) ×ˢ (d \ a)
    let change := fun uv : V × V => insert uv.2 (a.erase uv.1)
    have sub : s ⊆ pairs.image change := by
      intro b hb
      obtain ⟨he, h1, h2⟩ := h b hb
      have u := between h1 h2 hfar
      obtain ⟨i, hi⟩ := card_eq_one.mp u.2.1
      obtain ⟨j', hj'⟩ := card_eq_one.mp (show (b \ a).card = 1 by
        rw [card_sdiff_comm he]; exact u.2.1)
      have V' : b \ a ⊆ d \ a := by
        intro w hw
        obtain ⟨hwb, hwa⟩ := mem_sdiff.mp hw
        refine mem_sdiff.mpr ⟨?_, hwa⟩
        by_contra nd
        have E : b \ d ⊆ a \ d := u.2.2.2
        exact hwa (mem_sdiff.mp (E (mem_sdiff.mpr ⟨hwb, nd⟩))).1
      refine mem_image.mpr ⟨(i, j'), mem_product.mpr ⟨u.2.2.1 ?_, V' ?_⟩, swap hi hj'⟩
      · rw [hi]; exact mem_singleton_self _
      · rw [hj']; exact mem_singleton_self _
    obtain ⟨b, hb⟩ := hs
    have H := (between (h b hb).2.1 (h b hb).2.2 hfar).1
    refine le_trans (card_le_card sub) (card_image_le.trans ?_)
    unfold pairs
    rw [card_product, card_sdiff_comm had.symm, H]
  · simp [not_nonempty_iff_eq_empty.mp hs]

/-- Conditional sample. Owners of the focal row are held fixed and
the remaining variables indicate which additional owners are kept. -/
def retained (own : Finset V → Finset (Finset V)) (z : Finset V → ℝ)
    (b : Finset V) (x : Finset V → Bool) : ℝ :=
  if ∀ d ∈ own b, x d = true then z b else 0

def Geometry (a : Finset V) (js : List (Finset V)) (s : Finset (Finset V))
    (own : Finset V → Finset (Finset V)) : Prop :=
  (∀ d ∈ js, a.card = d.card ∧ 2 ≤ (a \ d).card) ∧
  ∀ b ∈ s, b.card = a.card ∧ (a \ b).card ≤ 1 ∧ ∀ d ∈ own b, (b \ d).card ≤ 1

theorem geometry_reads (a : Finset V) (js : List (Finset V)) (s : Finset (Finset V))
    (own : Finset V → Finset (Finset V)) (z : Finset V → ℝ)
    (h : Geometry a js s own) : FourReads s js (retained own z) := by
  intro j hj
  let t := s.filter (fun b => j ∈ own b)
  have ht := four_neighbours a j t (h.1 j hj).1 (h.1 j hj).2 (by
    intro b hb
    obtain ⟨h1, h2⟩ := mem_filter.mp hb
    obtain ⟨he, ha, ho⟩ := h.2 b h1
    exact ⟨he, ha, ho j h2⟩)
  refine ⟨t, filter_subset _ _, ht, ?_⟩
  intro b hb hn x o
  have H (d) (hd : d ∈ own b) : d ≠ j := by
    rintro rfl
    exact hn (mem_filter.mpr ⟨hb, hd⟩)
  have E : (∀ d ∈ own b, Function.update x j o d = true) ↔ (∀ d ∈ own b, x d = true) := by
    constructor
    · intro he d hd
      simpa only [Function.update_of_ne (H d hd)] using he d hd
    · intro he d hd
      rw [Function.update_of_ne (H d hd)]
      exact he d hd
  simp only [retained, E]

omit [DecidableEq V] in
theorem retained_bounds (s : Finset (Finset V)) (H : ℝ) (hH : 0 < H)
    (own : Finset V → Finset (Finset V)) (z : Finset V → ℝ)
    (hz : ∀ b ∈ s, 0 ≤ z b ∧ z b ≤ H) :
    ∀ b ∈ s, ∀ x, 0 ≤ retained own z b x ∧ retained own z b x ≤ H := by
  intro b hb x
  unfold retained
  split
  · exact hz b hb
  · exact ⟨le_rfl, hH.le⟩

/-- Equation (13) with finite rows, independent retention variables
and a set-theoretic hypothesis in place of an assumed multiplicity. -/
theorem owner_moment (a : Finset V) (js : List (Finset V)) (s : Finset (Finset V))
    (p : Finset V → Law Bool) (x : Finset V → Bool)
    (own : Finset V → Finset (Finset V)) (z : Finset V → ℝ) (v H : ℝ)
    (hg : Geometry a js s own) (hH : 0 < H) (hz : ∀ b ∈ s, 0 ≤ z b ∧ z b ≤ H) :
    avg p js (fun y => exp (v * load s (retained own z) y)) x ≤
    exp (avg p js (load s (retained own z)) x * (exp (4*v*H)-1)/(4*H)) :=
  moment p js s (retained own z) x H v hH (retained_bounds s H hH own z hz)
    (geometry_reads a js s own z hg)

/-- Simultaneous type I tests with no dependence on the number of classes. -/
theorem owner_classes {K : Type*} (a : Finset V) (js : List (Finset V)) (c : Finset K)
    (parts : K → Finset (Finset V)) (p : Finset V → Law Bool) (x : Finset V → Bool)
    (own : Finset V → Finset (Finset V)) (z : Finset V → ℝ) (A d : ℝ)
    (hd : 0 ≤ d) (hA : 224*d + 64 ≤ A)
    (hg : ∀ b ∈ c, Geometry a js (parts b) own)
    (hz : ∀ b ∈ c, ∀ i ∈ parts b, 0 ≤ z i ∧ z i ≤ 2)
    (hm : ∀ b ∈ c, avg p js (load (parts b) (retained own z)) x ≤ A/16 + 2*d)
    (self : State (Finset V) Bool → ℝ) (hu : ∀ y, self y ≤ 2)
    (bad : State (Finset V) Bool → ℝ) (hf : ∀ y, bad y ≤ 1)
    (he : ∀ y, 0 < bad y → ∃ b ∈ c, A/4 ≤ load (parts b) (retained own z) y + self y) :
    avg p js bad x ≤ (∑ b ∈ c, avg p js (load (parts b) (retained own z)) x) /
      2 * exp (-A/128) :=
  type_one_union p js c parts (retained own z) x A d hd hA
    (fun b h => retained_bounds (parts b) 2 (by norm_num) own z (hz b h))
    (fun b h => geometry_reads a js (parts b) own z (hg b h)) hm self hu bad hf he

end
end Sample
