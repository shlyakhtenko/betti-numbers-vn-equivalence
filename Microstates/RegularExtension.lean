import Microstates.RegularBasis
import CStarAbsorption.NormalGNSOnto

namespace Microstates.RegularExtension
open CStarAbsorption Complementation RegularBasis
open scoped Classical ComplexOrder
noncomputable section
variable {G : Type*} [Group G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem forward (e : GroupHilbert G ≃ₗᵢ[ℂ] H) (M : VonNeumannAlgebra H)
    (h : ∀ g, e.conjStarAlgEquiv (leftRegularOperator g) ∈ M)
    {T : GroupHilbert G →L[ℂ] GroupHilbert G} (hT : T ∈ groupVonNeumannAlgebra G) :
    e.conjStarAlgEquiv T ∈ M := by
  let f := e.conjStarAlgEquiv
  have hA : groupStarAlgebra G ≤ M.toStarSubalgebra.comap (f : _ →⋆ₐ[ℂ] _) := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    exact h g
  rw [← M.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
  intro B hB
  change T ∈ (groupVonNeumannAlgebra G : Set _) at hT
  rw [groupVonNeumannAlgebra_coe] at hT
  have hc : f.symm B ∈ Set.centralizer (groupStarAlgebra G : Set _) := by
    intro S hS
    have inj : Function.Injective f := f.injective
    apply inj
    rw [map_mul,map_mul,StarAlgEquiv.apply_symm_apply]
    exact VonNeumannAlgebra.mem_commutant_iff.mp hB (f S) (hA hS)
  have hh := congrArg (fun x => f x) (hT _ hc)
  simp only [map_mul,StarAlgEquiv.apply_symm_apply] at hh
  exact hh

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (Φ : G →* unitary A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def asHom {B C : Type*} [Ring B] [Ring C] [StarRing B] [StarRing C]
    [Algebra ℂ B] [Algebra ℂ C] (e : B ≃⋆ₐ[ℂ] C) : B →⋆ₐ[ℂ] C := e

set_option maxHeartbeats 600000 in
theorem extend (onto : Function.Surjective (traceGNSInclusion τ))
    (trace : ∀ g, τ.positiveMap (Φ g).val = if g = 1 then 1 else 0)
    (span : (Submodule.span ℂ (Set.range (fun g => J (Φ g).val))).topologicalClosure = ⊤) :
    ∃ θ : A ≃⋆ₐ[ℂ] (groupVonNeumannAlgebra G).toStarSubalgebra,
      (∀ a, groupVectorFunctional (θ a).val = τ.positiveMap a) ∧
      ∀ g, (θ (Φ g).val).val = leftRegularOperator g := by
  obtain ⟨e,he⟩ := basis τ Φ trace span
  let f := StarAlgHom.comp (asHom e.conjStarAlgEquiv.symm) (traceHilbertRepresentation τ)
  let ψ := f.codRestrict (groupVonNeumannAlgebra G).toStarSubalgebra (inverse_mem τ Φ e he)
  have hinj : Function.Injective ψ := by
    intro a b hab
    apply traceHilbertRepresentation_injective τ
    exact e.conjStarAlgEquiv.symm.injective (congrArg Subtype.val hab)
  have hsurj : Function.Surjective ψ := by
    intro T
    have ht := forward e (operatorBicommutant (traceHilbertRepresentation τ).range)
      (fun g => by rw [left τ Φ e he]; exact traceHilbertRepresentation_mem_closure τ _) T.property
    obtain ⟨a,ha⟩ := onto ⟨_,ht⟩
    have eq : traceHilbertRepresentation τ a = e.conjStarAlgEquiv T.val := congrArg Subtype.val ha
    refine ⟨a,Subtype.ext ?_⟩
    change e.conjStarAlgEquiv.symm (traceHilbertRepresentation τ a) = T.val
    rw [eq,StarAlgEquiv.symm_apply_apply]
  refine ⟨StarAlgEquiv.ofBijective ψ ⟨hinj,hsurj⟩,?_,fun g => ?_⟩
  · intro a
    have e1 : e (groupDelta 1) = J 1 := by rw [he,map_one]; rfl
    change inner ℂ (groupDelta 1) (e.symm (traceHilbertRepresentation τ a (e (groupDelta 1)))) = _
    rw [← e.inner_map_map (groupDelta 1) _,LinearIsometryEquiv.apply_symm_apply,e1]
    exact traceHilbertRepresentation_state τ a
  change e.conjStarAlgEquiv.symm (traceHilbertRepresentation τ (Φ g).val) = _
  rw [← left τ Φ e he,StarAlgEquiv.symm_apply_apply]

end
end Microstates.RegularExtension
