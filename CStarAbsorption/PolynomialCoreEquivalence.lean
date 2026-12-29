import CStarAbsorption.TensorCocycleDerivation
import Complementation.Operator.CoefficientMap

/-! # Faithful algebraic coordinates on the reduced polynomial core -/
namespace CStarAbsorption

open Complementation

noncomputable def polynomialCoreMap (G : Type*) [Group G] :
    MonoidAlgebra ℂ G →ₐ[ℂ] reducedPolynomialCore G :=
  (regularPolynomialInto G).codRestrict (reducedPolynomialCore G).toSubalgebra
    regularPolynomialInto_mem_core

theorem polynomialCoreMap_single {G : Type*} [Group G] (g : G) (c : ℂ) :
    polynomialCoreMap G (MonoidAlgebra.single g c) = c • polynomialRegular g := by
  apply Subtype.ext
  exact regularPolynomialInto_single g c

theorem regularPolynomial_coefficient {G : Type*} [Group G]
    (p : MonoidAlgebra ℂ G) (g : G) :
    operatorCoefficient g (regularPolynomial G p) = p g := by
  classical
  simp [regularPolynomial, MonoidAlgebra.lift_apply, Finsupp.sum,
    operatorCoefficient_regular]
  exact fun h => h.symm

theorem polynomialCoreMap_injective (G : Type*) [Group G] :
    Function.Injective (polynomialCoreMap G) := by
  intro p q h
  ext g
  exact (regularPolynomial_coefficient p g).symm.trans
    ((congrArg (fun z : reducedPolynomialCore G =>
      operatorCoefficient g z.val.val) h).trans (regularPolynomial_coefficient q g))

theorem polynomialCoreMap_surjective (G : Type*) [Group G] :
    Function.Surjective (polynomialCoreMap G) := by
  have hle : reducedPolynomialCore G ≤
      (groupStarAlgebra G).comap (reducedGroupAlgebra G).subtype := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨g, rfl⟩
    exact leftRegularOperator_mem_groupStarAlgebra g
  intro a
  have ha : a.val.val ∈ groupStarAlgebra G := hle a.property
  change a.val.val ∈ (groupStarAlgebra G : Set _) at ha
  rw [← regularPolynomial_range G] at ha
  obtain ⟨p, hp⟩ := ha
  exact ⟨p, Subtype.ext (Subtype.ext hp)⟩

noncomputable def polynomialCoreEquiv (G : Type*) [Group G] :
    MonoidAlgebra ℂ G ≃ₐ[ℂ] reducedPolynomialCore G :=
  AlgEquiv.ofBijective (polynomialCoreMap G)
    ⟨polynomialCoreMap_injective G, polynomialCoreMap_surjective G⟩

theorem polynomialCoreEquiv_single {G : Type*} [Group G] (g : G) :
    polynomialCoreEquiv G (MonoidAlgebra.single g 1) = polynomialRegular g :=
  (polynomialCoreMap_single g 1).trans (one_smul ℂ _)

noncomputable def polynomialCoreLinearExtension {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℂ M] (d : G → M) : reducedPolynomialCore G →ₗ[ℂ] M :=
  (Finsupp.linearCombination ℂ d).comp (polynomialCoreEquiv G).symm.toLinearMap

theorem polynomialCoreLinearExtension_regular {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℂ M] (d : G → M) (g : G) :
    polynomialCoreLinearExtension d (polynomialRegular g) = d g := by
  have h : (polynomialCoreEquiv G).symm (polynomialRegular g) =
      MonoidAlgebra.single g 1 :=
    ((polynomialCoreEquiv G).symm_apply_eq).mpr (polynomialCoreEquiv_single g).symm
  change Finsupp.linearCombination ℂ d ((polynomialCoreEquiv G).symm _) = _
  rw [h, Finsupp.linearCombination_single, one_smul]

end CStarAbsorption
