import Microstates.DenseExtension

namespace Microstates.TraceOnto
open CStarAbsorption DensePair ThreeSteps
open scoped ComplexOrder
variable {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)

omit [PartialOrder A] [StarOrderedRing A] in
theorem dense (f : A →⋆ₐ[ℂ] B) (hf : Function.Surjective f) : DenseImage σ f := by
  intro b ε he
  obtain ⟨a,rfl⟩ := hf b
  exact ⟨a,by simpa [gap] using he⟩

theorem transport (f : A →⋆ₐ[ℂ] B) (hf : Function.Surjective f)
    (ht : ∀ a, σ.positiveMap (f a) = τ.positiveMap a)
    (h : Function.Surjective (traceGNSInclusion τ)) :
    Function.Surjective (traceGNSInclusion σ) := by
  let j : A →⋆ₐ[ℂ] A := StarAlgHom.id ℂ A
  have da := dense τ j (fun a => ⟨a,rfl⟩)
  have db := dense σ f hf
  obtain ⟨e,_,he⟩ := spatial τ σ j f da db (fun a => (ht a).symm)
  intro y
  have hy := (Set.ext_iff.mp (DenseBicommutant.image τ σ j f da db e he) y.val).mpr y.property
  obtain ⟨x,hx,eq⟩ := hy
  obtain ⟨a,ha⟩ := h ⟨x,hx⟩
  have ex : traceHilbertRepresentation τ (j a) = x := congrArg Subtype.val ha
  exact ⟨f a,Subtype.ext ((he a).symm.trans ((congrArg e.conjStarAlgEquiv ex).trans eq))⟩

end Microstates.TraceOnto
