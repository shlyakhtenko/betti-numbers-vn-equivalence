import Microstates.GraphExtension
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! Include the commutant among the operators acting on a maximal graph. -/
namespace Microstates.MaxIntertwiner
variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group B]
open VonNeumannAlgebra
local notation "Op" => H →L[ℂ] H

theorem exists_max (N : VonNeumannAlgebra H)
    (u v : B →* unitary N.toStarSubalgebra) :
    ∃ V : N.toStarSubalgebra, V * star V * V = V ∧
      (∀ b, V * (u b).val = (v b).val * V) ∧
      ∀ D : N.toStarSubalgebra, (∀ b, D * (u b).val = (v b).val * D) →
        D * star V = 0 → star D * V = 0 → D = 0 := by
  let R := fun A C : Op => (A ∈ N.commutant ∧ A = C) ∨
    ∃ b, A = (u b).val.val ∧ C = (v b).val.val
  have hs : ∀ A C, R A C → R (star A) (star C) := by
    rintro A C (⟨ha,rfl⟩|⟨b,rfl,rfl⟩)
    · exact Or.inl ⟨star_mem ha,rfl⟩
    · exact Or.inr ⟨b⁻¹,by rw [map_inv]; rfl,by rw [map_inv]; rfl⟩
  obtain ⟨V,hv,he,hmax⟩ := GraphExtension.maximal R hs
  have hm : V ∈ N := by
    rw [← commutant_commutant N,mem_commutant_iff]
    exact fun A ha => (he A A (Or.inl ⟨ha,rfl⟩)).symm
  refine ⟨⟨V,hm⟩,Subtype.ext hv,fun b => Subtype.ext (he _ _ (Or.inr ⟨b,rfl,rfl⟩)),?_⟩
  intro D hd hl hr
  apply Subtype.ext
  refine hmax D.val ?_ (congrArg Subtype.val hl) (congrArg Subtype.val hr)
  rintro A C (⟨ha,rfl⟩|⟨b,rfl,rfl⟩)
  · exact mem_commutant_iff.mp ha _ D.property
  · exact congrArg Subtype.val (hd b)

end Microstates.MaxIntertwiner
