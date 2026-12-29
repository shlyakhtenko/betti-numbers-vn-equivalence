import CStarAbsorption.ClosedStageState
import CStarAbsorption.IntrinsicStageGeneration

namespace Microstates.RankCore
open CStarAbsorption
noncomputable section
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
    (k : B →⋆ₐ[ℂ] A) (X : ℕ → A)

def core := (StarAlgebra.adjoin ℂ ((k.range : Set A) ∪ Set.range X)).topologicalClosure

instance closed : IsClosed (core k X : Set A) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem mem (b : B) : k b ∈ core k X :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨b,rfl⟩))

def coeff := k.codRestrict (core k X) (mem k X)

def family (j : ℕ) : core k X :=
  ⟨X j,StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨j,rfl⟩))⟩

theorem generate :
    (StarAlgebra.adjoin ℂ (((coeff k X).range : Set (core k X)) ∪
      Set.range (family k X))).topologicalClosure = ⊤ := by
  let N := core k X
  have a : N.subtype '' ((coeff k X).range : Set N) = (k.range : Set A) := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨coeff k X y,⟨y,rfl⟩,rfl⟩
  have b : N.subtype '' Set.range (family k X) = Set.range X := by
    rw [← Set.range_comp]
    rfl
  apply StarSubalgebra.map_injective (f := N.subtype) Subtype.val_injective
  rw [subtype_map_closed_adjoin N (closed k X),Set.image_union,a,b,
    ← StarAlgHom.range_eq_map_top,starSubalgebra_subtype_range]
  rfl

theorem tail (P : StarSubalgebra ℂ A) (hp : IsClosed (P : Set A))
    (i : ℕ) (hi : X i ∈ P) :
    StarAlgebra.elemental ℂ (family k X i) ≤ P.comap (core k X).subtype := by
  rw [subtype_elemental_eq_comap (core k X) (closed k X)]
  exact fun _ h => StarAlgebra.elemental.le_of_mem hp hi h

end
end Microstates.RankCore
