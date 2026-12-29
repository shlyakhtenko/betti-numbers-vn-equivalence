import Microstates.TraceUnitary
import Microstates.RightCommutant

/-! The regular representation arising from a total orthonormal family of unitaries. -/
namespace Microstates.RegularBasis
open CStarAbsorption Complementation
open scoped Classical ComplexOrder
noncomputable section
variable {A G : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Group G]
    (τ : FaithfulTracialState A) (Φ : G →* unitary A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => TraceHilbert (faithfulTraceOfState τ)

theorem basis (trace : ∀ g, τ.positiveMap (Φ g).val = if g = 1 then 1 else 0)
    (span : (Submodule.span ℂ (Set.range (fun g => J (Φ g).val))).topologicalClosure = ⊤) :
    ∃ e : GroupHilbert G ≃ₗᵢ[ℂ] L, ∀ g, e (groupDelta g) = J (Φ g).val := by
  have h : Orthonormal ℂ (fun g => J (Φ g).val) := by
    rw [orthonormal_iff_ite]
    intro g k
    rw [traceHilbertInclusion_inner]
    have ht := trace (g⁻¹ * k)
    rw [map_mul,map_inv,inv_mul_eq_one] at ht
    exact ht
  let B := HilbertBasis.mk h (ge_of_eq span)
  refine ⟨B.repr.symm,fun g => ?_⟩
  apply B.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply,groupDelta_eq_single]
  have he : B g = J (Φ g).val := congrFun (HilbertBasis.coe_mk h (ge_of_eq span)) g
  rw [← he,B.repr_self]

theorem left (e : GroupHilbert G ≃ₗᵢ[ℂ] L) (he : ∀ g : G, e (groupDelta g) = J (Φ g).val)
    (g : G) :
    e.conjStarAlgEquiv (leftRegularOperator g) = traceHilbertRepresentation τ (Φ g).val := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  have h : e.toContinuousLinearEquiv.toContinuousLinearMap.comp (leftRegularOperator g) =
      (traceHilbertRepresentation τ (Φ g).val).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G))
    rintro _ ⟨k,rfl⟩
    change e (leftRegular g (groupDelta k)) = traceHilbertRepresentation τ (Φ g).val (e (groupDelta k))
    rw [leftRegular_delta,he,he,traceHilbertRepresentation_inclusion,map_mul]
    rfl
  change e (leftRegularOperator g (e.symm (e y))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact DFunLike.congr_fun h y

theorem right (e : GroupHilbert G ≃ₗᵢ[ℂ] L) (he : ∀ g : G, e (groupDelta g) = J (Φ g).val)
    (g : G) :
    e.conjStarAlgEquiv (rightRegularOperator g) = traceHilbertRight τ (Φ g⁻¹).val := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  have h : e.toContinuousLinearEquiv.toContinuousLinearMap.comp (rightRegularOperator g) =
      (traceHilbertRight τ (Φ g⁻¹).val).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G))
    rintro _ ⟨k,rfl⟩
    change e (rightRegular g (groupDelta k)) = traceHilbertRight τ (Φ g⁻¹).val (e (groupDelta k))
    rw [rightRegular_delta,he,he,traceHilbertRight_inclusion,map_mul]
    rfl
  change e (rightRegularOperator g (e.symm (e y))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact DFunLike.congr_fun h y

theorem inverse_mem (e : GroupHilbert G ≃ₗᵢ[ℂ] L) (he : ∀ g : G, e (groupDelta g) = J (Φ g).val)
    (a : A) :
    e.conjStarAlgEquiv.symm (traceHilbertRepresentation τ a) ∈ groupVonNeumannAlgebra G := by
  apply RightCommutant.mem
  intro g
  have inj : Function.Injective e.conjStarAlgEquiv := e.conjStarAlgEquiv.injective
  apply inj
  rw [map_mul,map_mul,StarAlgEquiv.apply_symm_apply,right τ Φ e he]
  exact traceHilbertLeft_right_commute τ _ _

end
end Microstates.RegularBasis
