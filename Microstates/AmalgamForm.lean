import Microstates.AmalgamColor
import Mathlib.Algebra.Group.Subgroup.Pointwise

namespace Microstates.AmalgamForm
open AmalgamColor
variable {B G : Type} [Group B] [Group G] {F : Bool → Type} [∀ i, Group (F i)]
variable (f : ∀ i, B →* F i) (j : ∀ i, F i →* G) (b : B →* G)
  (agree : ∀ i d, j i (f i d) = b d)

def Normal (x : G) : Prop := x ∈ b.range ∨ ∃ i, Reduced f j i x

def letters : Set G := {x | ∃ i, x ∈ (j i).range}

include agree

theorem single (i : Bool) (a : F i) : Normal f j b (j i a) := by
  by_cases ha : a ∈ (f i).range
  · obtain ⟨d,rfl⟩ := ha
    exact Or.inl ⟨d,(agree i d).symm⟩
  · exact Or.inr ⟨i,.single i a ha⟩

theorem base_mul (d : B) {i : Bool} {x : G} (h : Reduced f j i x) :
    Reduced f j i (b d * x) := by
  have off (k) (a : F k) (ha : a ∉ (f k).range) :
      f k d * a ∉ (f k).range := by
    intro he
    exact ha (((f k).range.mul_mem_cancel_left (show f k d ∈ (f k).range from ⟨d,rfl⟩)).mp he)
  cases h with
  | single k a ha =>
    rw [← agree i,← map_mul]
    exact .single _ _ (off i a ha)
  | @cons k l y a ha ne tail =>
    rw [← mul_assoc,← agree i,← map_mul]
    exact .cons _ (off i a ha) ne tail

theorem extend (i : Bool) (a : F i) {x : G} (h : Normal f j b x) :
    Normal f j b (j i a * x) := by
  rcases h with ⟨d,rfl⟩ | ⟨k,hk⟩
  · rw [← agree i,← map_mul]
    exact single f j b agree _ _
  by_cases ha : a ∈ (f i).range
  · obtain ⟨d,rfl⟩ := ha
    rw [agree]
    exact Or.inr ⟨k,base_mul f j b agree d hk⟩
  by_cases e : i = k
  · subst k
    cases hk with
    | single _ u _ =>
      rw [← map_mul]
      exact single f j b agree _ _
    | @cons _ l y u _ ne tail =>
      rw [← mul_assoc,← map_mul]
      by_cases hu : a*u ∈ (f i).range
      · obtain ⟨d,hd⟩ := hu
        rw [← hd,agree]
        exact Or.inr ⟨l,base_mul f j b agree d tail⟩
      exact Or.inr ⟨i,.cons _ hu ne tail⟩
  exact Or.inr ⟨i,.cons _ ha e hk⟩

theorem normal (gen : Subgroup.closure (letters j) = ⊤) (x : G) : Normal f j b x := by
  have hx : x ∈ Subgroup.closure (letters j) := by rw [gen]; exact Subgroup.mem_top _
  refine Subgroup.closure_induction_left (p := fun g _ => Normal f j b g)
    (Or.inl (Subgroup.one_mem _)) ?_ ?_ hx
  · rintro _ ⟨i,u,rfl⟩ _ _ h
    exact extend f j b agree i u h
  · rintro _ ⟨i,u,rfl⟩ _ _ h
    rw [← map_inv]
    exact extend f j b agree i _ h

end Microstates.AmalgamForm
