import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace Microstates.FiniteGelfand
open WeakDual
noncomputable section

def forget (I : Type) [TopologicalSpace I] : C(I, ℂ) →⋆ₐ[ℂ] (I → ℂ) where
  toFun f := f
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem diagonal (A : Type) [CommCStarAlgebra A] [FiniteDimensional ℂ A] :
    ∃ (I : Type) (_ : Fintype I), Nonempty (A ≃⋆ₐ[ℂ] (I → ℂ)) := by
  let I := characterSpace ℂ A
  haveI : Finite I := Finite.of_injective (CharacterSpace.equivAlgHom (𝕜 := ℂ) (A := A))
    (CharacterSpace.equivAlgHom.injective)
  letI := Fintype.ofFinite I
  have b : Function.Bijective (forget I) := by
    constructor
    · intro f g h
      exact ContinuousMap.ext fun i => congrFun h i
    · intro f
      exact ⟨⟨f,continuous_of_discreteTopology⟩,rfl⟩
  exact ⟨I,inferInstance,⟨(gelfandStarTransform A).trans (StarAlgEquiv.ofBijective _ b)⟩⟩

end
end Microstates.FiniteGelfand
