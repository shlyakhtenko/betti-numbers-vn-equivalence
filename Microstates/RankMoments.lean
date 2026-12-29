import Microstates.RankCore
import Microstates.WickMoments
import CStarAbsorption.StandardSemicircleCalculus

namespace Microstates.RankMoments
open CStarAbsorption RankCore
open scoped ComplexOrder
noncomputable section
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (k : B →⋆ₐ[ℂ] A) (X : ℕ → A)



theorem law (adj : ∀ i, IsSelfAdjoint (X i))
    (std : ∀ i, WickChain.Standard τ.positiveMap.toLinearMap (X i)) (j : ℕ) :
    HasStandardSemicircleMoments (closedStageState τ (core k X)).positiveMap.toLinearMap
      (family k X j) := by
  refine ⟨Subtype.ext (adj j),?_⟩
  intro n
  change τ.positiveMap ((core k X).subtype (family k X j ^ n)) = _
  rw [map_pow (core k X).subtype,← semicircularComplexCalculus_vacuum PUnit.{1},
    map_pow (semicircularComplexCalculus PUnit.{1}),
    semicircularComplexCalculus_coordinate]
  exact WickMoments.power τ.normalized (std j) n

theorem free (P : Option ℕ → StarSubalgebra ℂ A)
    (hp : ∀ i, IsClosed (P i : Set A)) (hk : k.range ≤ P none)
    (hx : ∀ i, X i ∈ P (some i))
    (hf : FreeFactorFamily (fun i => (P i).toSubalgebra) τ.positiveMap.toLinearMap) :
    FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra (coeff k X).range (family k X) a).toSubalgebra)
        (closedStageState τ (core k X)).positiveMap.toLinearMap := by
  refine freeFactorFamily_pullback (core k X).subtype.toAlgHom _ _ τ.positiveMap.toLinearMap ?_ hf
  rintro (_|i) a ha
  · change a ∈ (coeff k X).range at ha
    obtain ⟨b,rfl⟩ := ha
    exact hk ⟨b,rfl⟩
  · exact RankCore.tail k X _ (hp _) i (hx i) ha

end
end Microstates.RankMoments
