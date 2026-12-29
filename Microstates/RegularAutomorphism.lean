import Microstates.RegularExtension
import Microstates.CanonicalTrace

namespace Microstates.RegularAutomorphism
open RegularExtension CanonicalTrace CStarAbsorption Complementation
open scoped Classical ComplexOrder
noncomputable section
variable {G : Type*} [Group G] (f : G ≃* G)
local notation "H" => GroupHilbert G

theorem implement : ∃ e : H ≃ₗᵢ[ℂ] H, ∀ g, e (groupDelta g) = groupDelta (f g) := by
  have h := (groupDelta_orthonormal G).comp f f.injective
  have span : (Submodule.span ℂ (Set.range (groupDelta ∘ f))).topologicalClosure = ⊤ := by
    rw [Set.range_comp,f.surjective.range_eq,Set.image_univ,groupDelta_dense_span]
  let B := HilbertBasis.mk h (ge_of_eq span)
  refine ⟨B.repr.symm,fun g => ?_⟩
  apply B.repr.injective
  have he : B g = groupDelta (f g) := congrFun (HilbertBasis.coe_mk h (ge_of_eq span)) g
  rw [LinearIsometryEquiv.apply_symm_apply,groupDelta_eq_single,← he,B.repr_self]

theorem intertwine (e : H ≃ₗᵢ[ℂ] H) (he : ∀ g, e (groupDelta g) = groupDelta (f g))
    (g : G) : e.conjStarAlgEquiv (leftRegularOperator g) = leftRegularOperator (f g) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  have h : e.toContinuousLinearEquiv.toContinuousLinearMap.comp (leftRegularOperator g) =
      (leftRegularOperator (f g)).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G))
    rintro _ ⟨k,rfl⟩
    change e (leftRegular g (groupDelta k)) = leftRegular (f g) (e (groupDelta k))
    rw [leftRegular_delta,he,he,map_mul,leftRegular_delta]
  change e (leftRegularOperator g (e.symm (e y))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact DFunLike.congr_fun h y

set_option maxHeartbeats 800000 in
theorem lift : ∃ θ : (groupVonNeumannAlgebra G).toStarSubalgebra ≃⋆ₐ[ℂ] (groupVonNeumannAlgebra G).toStarSubalgebra,
    (∀ x, groupVectorFunctional (θ x).val = groupVectorFunctional x.val) ∧
    ∀ g, θ (regular G g).val = (regular G (f g)).val := by
  obtain ⟨e,he⟩ := implement f
  have hf (g : G) : e.conjStarAlgEquiv (leftRegularOperator g) ∈ groupVonNeumannAlgebra G := by
    rw [intertwine f e he]; exact leftRegularOperator_mem_groupVonNeumann _
  have hi (g : G) : e.symm.conjStarAlgEquiv (leftRegularOperator g) ∈ groupVonNeumannAlgebra G := by
    have h (k : G) : e.symm (groupDelta k) = groupDelta (f.symm k) := by
      apply e.injective
      rw [he,f.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
    rw [intertwine f.symm e.symm h]; exact leftRegularOperator_mem_groupVonNeumann _
  let ψ := ((asHom e.conjStarAlgEquiv).comp (groupVonNeumannAlgebra G).toStarSubalgebra.subtype).codRestrict (groupVonNeumannAlgebra G).toStarSubalgebra
    (fun x => forward e (groupVonNeumannAlgebra G) hf x.property)
  have inj : Function.Injective ψ :=
    fun _ _ h => Subtype.ext (e.conjStarAlgEquiv.injective (congrArg Subtype.val h))
  have surj : Function.Surjective ψ := by
    intro x
    exact ⟨⟨_,forward e.symm _ hi x.property⟩,Subtype.ext (e.conjStarAlgEquiv.apply_symm_apply x.val)⟩
  refine ⟨StarAlgEquiv.ofBijective ψ ⟨inj,surj⟩,?_,fun g => Subtype.ext (intertwine f e he g)⟩
  intro x
  have h : e (groupDelta 1) = groupDelta 1 := by rw [he,map_one]
  change inner ℂ (groupDelta (1 : G)) (e (x.val (e.symm (groupDelta 1)))) = _
  rw [← h,LinearIsometryEquiv.symm_apply_apply,e.inner_map_map]
  rfl

end
end Microstates.RegularAutomorphism
