import CStarAbsorption.GroupInclusion
import Complementation.Operator.GroupAlgebraSpan
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Polynomial evaluation and continuous extension of the group action -/

namespace CStarAbsorption

open Complementation

noncomputable def regularPolynomial (G : Type*) [Group G] :
    MonoidAlgebra ℂ G →ₐ[ℂ] (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  MonoidAlgebra.lift ℂ _ G
    { toFun := leftRegularOperator
      map_one' := leftRegularOperator_one
      map_mul' := leftRegularOperator_mul }

noncomputable def listPolynomial (G : Type*) [Group G] :
    MonoidAlgebra ℂ G →ₐ[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) :=
  MonoidAlgebra.lift ℂ _ G
    { toFun := listLeft G
      map_one' := listLeft_one G
      map_mul' := listLeft_mul }

theorem polynomial_norm_eq {G : Type*} [Group G] (p : MonoidAlgebra ℂ G) :
    ‖listPolynomial G p‖ = ‖regularPolynomial G p‖ := by
  simpa only [listPolynomial, regularPolynomial, MonoidAlgebra.lift_apply, Finsupp.sum] using
    list_sum_norm_eq_regular_sum p.support p

theorem regularPolynomial_mem {G : Type*} [Group G] (p : MonoidAlgebra ℂ G) :
    regularPolynomial G p ∈ reducedGroupAlgebra G := by
  rw [regularPolynomial, MonoidAlgebra.lift_apply]
  exact (reducedGroupAlgebra G).sum_mem (fun g hg =>
    (reducedGroupAlgebra G).smul_mem (regular_mem_reducedGroupAlgebra g) (p g))

noncomputable def regularPolynomialInto (G : Type*) [Group G] :
    MonoidAlgebra ℂ G →ₐ[ℂ] reducedGroupAlgebra G :=
  (regularPolynomial G).codRestrict (reducedGroupAlgebra G).toSubalgebra regularPolynomial_mem

theorem regularPolynomial_range (G : Type*) [Group G] :
    Set.range (regularPolynomial G) = (groupStarAlgebra G : Set _) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    rw [regularPolynomial, MonoidAlgebra.lift_apply]
    exact (groupStarAlgebra G).sum_mem (fun g hg =>
      (groupStarAlgebra G).smul_mem (leftRegularOperator_mem_groupStarAlgebra g) (p g))
  · have h : (groupStarAlgebra G).toSubalgebra.toSubmodule ≤
        (regularPolynomial G).toLinearMap.range := by
      rw [groupStarAlgebra_eq_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.single g 1, by simp [regularPolynomial]⟩
    exact h

theorem regularPolynomialInto_dense (G : Type*) [Group G] :
    DenseRange (regularPolynomialInto G) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change (reducedGroupAlgebra G : Set _) ⊆ closure (Set.range (regularPolynomial G))
  rw [regularPolynomial_range]
  exact Set.Subset.rfl

noncomputable def reducedInclusionCLM (G : Type*) [Group G] :
    reducedGroupAlgebra G →L[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) :=
  (listPolynomial G).toLinearMap.extendOfNorm (regularPolynomialInto G).toLinearMap

theorem reducedInclusionCLM_polynomial {G : Type*} [Group G] (p : MonoidAlgebra ℂ G) :
    reducedInclusionCLM G (regularPolynomialInto G p) = listPolynomial G p := by
  apply LinearMap.extendOfNorm_eq (regularPolynomialInto_dense G)
  exact ⟨1, fun q => by simpa only [one_mul] using (polynomial_norm_eq q).le⟩

theorem reducedInclusionCLM_norm {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    ‖reducedInclusionCLM G x‖ = ‖x‖ := by
  refine (regularPolynomialInto_dense G).induction_on x ?_ ?_
  · exact isClosed_eq (reducedInclusionCLM G).continuous.norm continuous_norm
  · intro p
    rw [reducedInclusionCLM_polynomial]
    exact polynomial_norm_eq p

theorem reducedInclusionCLM_mul {G : Type*} [Group G] (x y : reducedGroupAlgebra G) :
    reducedInclusionCLM G (x * y) = reducedInclusionCLM G x * reducedInclusionCLM G y := by
  refine (regularPolynomialInto_dense G).induction_on₂ ?_ ?_ x y
  · exact isClosed_eq ((reducedInclusionCLM G).continuous.comp
      (continuous_fst.mul continuous_snd))
      (((reducedInclusionCLM G).continuous.comp continuous_fst).mul
        ((reducedInclusionCLM G).continuous.comp continuous_snd))
  · intro p q
    rw [← map_mul, reducedInclusionCLM_polynomial, map_mul,
      reducedInclusionCLM_polynomial, reducedInclusionCLM_polynomial]

theorem reducedInclusionCLM_one (G : Type*) [Group G] : reducedInclusionCLM G 1 = 1 := by
  simpa only [map_one] using reducedInclusionCLM_polynomial (1 : MonoidAlgebra ℂ G)

theorem listLeft_star {G : Type*} [Group G] (g : G) :
    star (listLeft G g) = listLeft G g⁻¹ := by
  have h : star (listLeft G g) * listLeft G g = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (listLeft G g)).mp
      (hilbertPermutation ((Equiv.mulLeft g).prodCongr (Equiv.refl (List G)))).norm_map
  calc
    star (listLeft G g) = star (listLeft G g) * (listLeft G g * listLeft G g⁻¹) := by
      rw [← listLeft_mul, mul_inv_cancel, listLeft_one, mul_one]
    _ = listLeft G g⁻¹ := by rw [← mul_assoc, h, one_mul]

theorem regularElement_star {G : Type*} [Group G] (g : G) :
    star (regularElement g) = regularElement g⁻¹ := by
  apply Subtype.ext
  exact leftRegularOperator_adjoint g

theorem regularPolynomialInto_single {G : Type*} [Group G] (g : G) (c : ℂ) :
    regularPolynomialInto G (MonoidAlgebra.single g c) = c • regularElement g := by
  apply Subtype.ext
  change regularPolynomial G (MonoidAlgebra.single g c) = c • leftRegularOperator g
  simp [regularPolynomial]

theorem reducedInclusionCLM_regular {G : Type*} [Group G] (g : G) :
    reducedInclusionCLM G (regularElement g) = listLeft G g := by
  simpa only [regularPolynomialInto_single, one_smul, listPolynomial,
    MonoidAlgebra.lift_single] using
      reducedInclusionCLM_polynomial (MonoidAlgebra.single g (1 : ℂ))

theorem regularPolynomialInto_sum {G : Type*} [Group G] (p : MonoidAlgebra ℂ G) :
    regularPolynomialInto G p = ∑ g ∈ p.support, p g • regularElement g := by
  apply Subtype.ext
  change regularPolynomial G p = _
  simp [regularPolynomial, MonoidAlgebra.lift_apply, Finsupp.sum, regularElement]

theorem reducedInclusionCLM_star {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    reducedInclusionCLM G (star x) = star (reducedInclusionCLM G x) := by
  refine (regularPolynomialInto_dense G).induction_on x ?_ ?_
  · exact isClosed_eq ((reducedInclusionCLM G).continuous.comp continuous_star)
      (continuous_star.comp (reducedInclusionCLM G).continuous)
  · intro p
    rw [regularPolynomialInto_sum]
    simp only [star_sum, star_smul, map_sum, map_smul, regularElement_star,
      reducedInclusionCLM_regular, listLeft_star]

noncomputable def reducedInclusionAmbient (G : Type*) [Group G] :
    reducedGroupAlgebra G →⋆ₐ[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) where
  toFun := reducedInclusionCLM G
  map_zero' := map_zero (reducedInclusionCLM G)
  map_one' := reducedInclusionCLM_one G
  map_add' := map_add (reducedInclusionCLM G)
  map_mul' := reducedInclusionCLM_mul
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, reducedInclusionCLM_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' := reducedInclusionCLM_star

theorem listLeft_mem_extensionAlgebra {G : Type*} [Group G] (g : G) :
    listLeft G g ∈ extensionAlgebra G :=
  (StarAlgebra.adjoin ℂ _).le_topologicalClosure
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_union_left _ (Set.mem_range_self g)))

theorem reducedInclusionCLM_mem {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    reducedInclusionCLM G x ∈ extensionAlgebra G := by
  refine (regularPolynomialInto_dense G).induction_on x ?_ ?_
  · exact (StarAlgebra.adjoin ℂ _).isClosed_topologicalClosure.preimage
      (reducedInclusionCLM G).continuous
  · intro p
    rw [reducedInclusionCLM_polynomial, listPolynomial, MonoidAlgebra.lift_apply]
    exact (extensionAlgebra G).sum_mem (fun g hg =>
      (extensionAlgebra G).smul_mem (listLeft_mem_extensionAlgebra g) (p g))

noncomputable def reducedInclusion (G : Type*) [Group G] :
    reducedGroupAlgebra G →⋆ₐ[ℂ] extensionAlgebra G :=
  (reducedInclusionAmbient G).codRestrict (extensionAlgebra G) reducedInclusionCLM_mem

theorem reducedInclusion_isometry (G : Type*) [Group G] : Isometry (reducedInclusion G) := by
  apply AddMonoidHomClass.isometry_of_norm (reducedInclusion G)
  exact reducedInclusionCLM_norm

theorem reducedInclusion_injective (G : Type*) [Group G] :
    Function.Injective (reducedInclusion G) := (reducedInclusion_isometry G).injective

end CStarAbsorption
