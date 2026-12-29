import CStarAbsorption.StrongStarHomLimit
import CStarAbsorption.TraceGNSBoundedCompleteness

/-! Constructing limit representations from pointwise L2-Cauchy sequences. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {A B : Type*} [CStarAlgebra A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceGNS_cauchy_hom_limit (φ : FaithfulTracialState B)
    (f : ℕ → A →⋆ₐ[ℂ] (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hf : ∀ n a, f n a ∈ operatorBicommutant (traceHilbertRepresentation φ).range)
    (hc : ∀ a, CauchySeq (fun n => f n a
      (traceHilbertInclusion (faithfulTraceOfState φ) 1))) :
    ∃ g : A →⋆ₐ[ℂ] (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)),
      (∀ a, g a ∈ operatorBicommutant (traceHilbertRepresentation φ).range) ∧
      ∀ a x, Tendsto (fun n => f n a x) atTop (𝓝 (g a x)) := by
  have hex (a : A) := traceGNS_bounded_cauchy_limit φ (fun n => f n a)
    (fun n => hf n a) ‖a‖ (norm_nonneg a)
    (fun n => NonUnitalStarAlgHom.norm_apply_le (f n) a) (hc a)
  choose S hS hbound hlim using hex
  exact ⟨starAlgHomOfStrongLimit atTop f S hlim, hS, hlim⟩

variable [PartialOrder A] [StarOrderedRing A]

theorem faithfulVectorStateHom_injective {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : FaithfulTracialState A) (g : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (htrace : ∀ a, inner ℂ Ω (g a Ω) = ψ.positiveMap a) : Function.Injective g := by
  intro a b hab
  apply sub_eq_zero.mp
  apply ψ.faithful
  rw [← htrace (star (a - b) * (a - b))]
  simp only [map_mul, map_star, map_sub, hab, sub_self, star_zero, zero_mul,
    ContinuousLinearMap.zero_apply, inner_zero_right]

theorem traceGNS_cauchy_embedding_limit (ψ : FaithfulTracialState A)
    (φ : FaithfulTracialState B)
    (f : ℕ → A →⋆ₐ[ℂ] (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hf : ∀ n a, f n a ∈ operatorBicommutant (traceHilbertRepresentation φ).range)
    (hc : ∀ a, CauchySeq (fun n => f n a
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (htrace : ∀ n a, inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (f n a (traceHilbertInclusion (faithfulTraceOfState φ) 1)) = ψ.positiveMap a)
    (Q : StarSubalgebra ℂ A)
    (ι : A →⋆ₐ[ℂ] (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hfix : ∀ n a, a ∈ Q → f n a = ι a) :
    ∃ g : A →⋆ₐ[ℂ] (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)),
      Function.Injective g ∧
      (∀ a, g a ∈ operatorBicommutant (traceHilbertRepresentation φ).range) ∧
      (∀ a x, Tendsto (fun n => f n a x) atTop (𝓝 (g a x))) ∧
      (∀ a, inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (g a (traceHilbertInclusion (faithfulTraceOfState φ) 1)) = ψ.positiveMap a) ∧
      ∀ a ∈ Q, g a = ι a := by
  obtain ⟨g, hg, hlim⟩ := traceGNS_cauchy_hom_limit φ f hf hc
  have ht (a : A) : inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (g a (traceHilbertInclusion (faithfulTraceOfState φ) 1)) = ψ.positiveMap a :=
    strongLimit_vector_state atTop f (fun a => g a) hlim
      (traceHilbertInclusion (faithfulTraceOfState φ) 1) ψ.positiveMap htrace a
  refine ⟨g, faithfulVectorStateHom_injective ψ g _ ht, hg, hlim, ht, ?_⟩
  intro a ha
  exact strongLimit_fixed atTop f (fun a => g a) hlim a (ι a) (fun n => hfix n a ha)

end CStarAbsorption
