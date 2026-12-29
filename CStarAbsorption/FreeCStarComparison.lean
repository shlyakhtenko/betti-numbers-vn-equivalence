import CStarAbsorption.TraceCStarCoreRange
import CStarAbsorption.PairedRealization

/-! Actual C*-isomorphisms from faithful free realizations with equal factor marginals. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {ι B C : Type*}
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {D : ι → Type*} [∀ i, Ring (D i)] [∀ i, Algebra ℂ (D i)] [∀ i, StarRing (D i)]
  (f : ∀ i, D i →⋆ₐ[ℂ] B) (g : ∀ i, D i →⋆ₐ[ℂ] C)
  (φ : FaithfulTracialState B) (ψ : FaithfulTracialState C)
  (hm : ∀ i d, φ.positiveMap (f i d) = ψ.positiveMap (g i d))
  (hf : FreeFactorFamily (fun i => (f i).range.toSubalgebra) φ.positiveMap.toLinearMap)
  (hg : FreeFactorFamily (fun i => (g i).range.toSubalgebra) ψ.positiveMap.toLinearMap)
  (hB : Dense ((pairedFirst f g).range : Set B))
  (hC : Dense ((pairedSecond f g).range : Set C))

noncomputable def freeCStarRepresentedComparison :
    ((traceHilbertRepresentation φ).comp (pairedFirst f g).range.subtype).range.topologicalClosure
      ≃⋆ₐ[ℂ]
    ((traceHilbertRepresentation ψ).comp (pairedSecond f g).range.subtype).range.topologicalClosure :=
  freePairedClosureEquiv f g φ.positiveMap.toLinearMap ψ.positiveMap.toLinearMap
    φ.normalized ψ.normalized hm hf hg
    (fun a => ⟨φ.faithful a, fun h => by simp [h]⟩)
    (fun a => ⟨ψ.faithful a, fun h => by simp [h]⟩)
    (traceHilbertRepresentation φ) (traceHilbertRepresentation ψ)
    (traceHilbertInclusion (faithfulTraceOfState φ) 1)
    (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
    (traceHilbertRepresentation_state φ) (traceHilbertRepresentation_state ψ)
    (traceCStarCore_cyclic φ _ hB) (traceCStarCore_cyclic ψ _ hC)

/-- The equivalence is between the original algebras, not enlarged bicommutants. -/
noncomputable def freeCStarComparison : B ≃⋆ₐ[ℂ] C :=
  (traceCStarCoreEquiv φ _ hB).trans
    ((freeCStarRepresentedComparison f g φ ψ hm hf hg hB hC).trans
      (traceCStarCoreEquiv ψ _ hC).symm)

theorem freeCStarComparison_representation (b : B) :
    traceHilbertRepresentation ψ (freeCStarComparison f g φ ψ hm hf hg hB hC b) =
      (freeCStarRepresentedComparison f g φ ψ hm hf hg hB hC
        (traceCStarCoreEquiv φ _ hB b) : TraceHilbert (faithfulTraceOfState ψ) →L[ℂ]
          TraceHilbert (faithfulTraceOfState ψ)) :=
  congrArg Subtype.val ((traceCStarCoreEquiv ψ _ hC).apply_symm_apply
    (freeCStarRepresentedComparison f g φ ψ hm hf hg hB hC (traceCStarCoreEquiv φ _ hB b)))

theorem freeCStarComparison_factor (i : ι) (d : D i) :
    freeCStarComparison f g φ ψ hm hf hg hB hC (f i d) = g i d :=
  traceHilbertRepresentation_injective ψ
    ((freeCStarComparison_representation f g φ ψ hm hf hg hB hC (f i d)).trans
      (freePairedClosureEquiv_evaluation f g φ.positiveMap.toLinearMap ψ.positiveMap.toLinearMap
        φ.normalized ψ.normalized hm hf hg
        (fun a => ⟨φ.faithful a, fun h => by simp [h]⟩)
        (fun a => ⟨ψ.faithful a, fun h => by simp [h]⟩)
        (traceHilbertRepresentation φ) (traceHilbertRepresentation ψ)
        (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
        (traceHilbertRepresentation_state φ) (traceHilbertRepresentation_state ψ)
        (traceCStarCore_cyclic φ _ hB) (traceCStarCore_cyclic ψ _ hC)
        (pairedFactorElement f g i d) (traceCStarCoreEquiv φ _ hB (f i d)) rfl))

theorem freeCStarComparison_state (b : B) :
    ψ.positiveMap (freeCStarComparison f g φ ψ hm hf hg hB hC b) = φ.positiveMap b :=
  calc
    _ = inner ℂ (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
        (traceHilbertRepresentation ψ (freeCStarComparison f g φ ψ hm hf hg hB hC b)
          (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) :=
      (traceHilbertRepresentation_state ψ _).symm
    _ = inner ℂ (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
        ((freeCStarRepresentedComparison f g φ ψ hm hf hg hB hC
          (traceCStarCoreEquiv φ _ hB b)).val (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) :=
      congrArg (fun T : TraceHilbert (faithfulTraceOfState ψ) →L[ℂ]
        TraceHilbert (faithfulTraceOfState ψ) => inner ℂ (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
        (T (traceHilbertInclusion (faithfulTraceOfState ψ) 1)))
        (freeCStarComparison_representation f g φ ψ hm hf hg hB hC b)
    _ = inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        ((traceCStarCoreEquiv φ _ hB b).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) :=
      freePairedClosureEquiv_state f g φ.positiveMap.toLinearMap ψ.positiveMap.toLinearMap
        φ.normalized ψ.normalized hm hf hg
        (fun a => ⟨φ.faithful a, fun h => by simp [h]⟩)
        (fun a => ⟨ψ.faithful a, fun h => by simp [h]⟩)
        (traceHilbertRepresentation φ) (traceHilbertRepresentation ψ)
        (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
        (traceHilbertRepresentation_state φ) (traceHilbertRepresentation_state ψ)
        (traceCStarCore_cyclic φ _ hB) (traceCStarCore_cyclic ψ _ hC)
        (traceCStarCoreEquiv φ _ hB b)
    _ = φ.positiveMap b := traceHilbertRepresentation_state φ b

include hm hf hg in
/-- Freeness, factor marginals and norm generation construct the actual ambient equivalence. -/
theorem freeCStarEquiv_exists
    (hgenB : Dense ((StarAlgebra.adjoin ℂ {b | ∃ i, b ∈ (f i).range}) : Set B))
    (hgenC : Dense ((StarAlgebra.adjoin ℂ {c | ∃ i, c ∈ (g i).range}) : Set C)) :
    ∃ e : B ≃⋆ₐ[ℂ] C, (∀ b, ψ.positiveMap (e b) = φ.positiveMap b) ∧
      ∀ i d, e (f i d) = g i d :=
  let hdB := (congrArg (fun S : StarSubalgebra ℂ B => Dense (S : Set B))
    (pairedFirst_range f g)).mpr hgenB
  let hdC := (congrArg (fun S : StarSubalgebra ℂ C => Dense (S : Set C))
    (pairedSecond_range f g)).mpr hgenC
  ⟨freeCStarComparison f g φ ψ hm hf hg hdB hdC,
    freeCStarComparison_state f g φ ψ hm hf hg hdB hdC,
    freeCStarComparison_factor f g φ ψ hm hf hg hdB hdC⟩

end CStarAbsorption
