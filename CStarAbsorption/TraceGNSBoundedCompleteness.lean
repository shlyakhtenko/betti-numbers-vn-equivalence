import CStarAbsorption.BoundedStrongCompleteness
import CStarAbsorption.TraceRightMultiplication

/-! Bounded L2-Cauchy sequences converge inside the actual faithful trace GNS closure. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceHilbertRight_mem_centralizer (φ : FaithfulTracialState B) (a : B) :
    traceHilbertRight φ a ∈ Set.centralizer
      ((traceHilbertRepresentation φ).range : Set
        (TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ))) := by
  rintro _ ⟨b, rfl⟩
  exact traceHilbertLeft_right_commute φ b a

theorem traceGNS_bounded_cauchy_limit (φ : FaithfulTracialState B)
    (T : ℕ → TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ))
    (hT : ∀ n, T n ∈ operatorBicommutant (traceHilbertRepresentation φ).range)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖T n‖ ≤ M)
    (hc : CauchySeq (fun n => T n (traceHilbertInclusion (faithfulTraceOfState φ) 1))) :
    ∃ S : TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
        TraceHilbert (faithfulTraceOfState φ),
      S ∈ operatorBicommutant (traceHilbertRepresentation φ).range ∧ ‖S‖ ≤ M ∧
      ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x)) := by
  apply vonNeumann_bounded_vector_cauchy_limit
    (operatorBicommutant (traceHilbertRepresentation φ).range)
    (traceHilbertInclusion (faithfulTraceOfState φ) 1) (traceHilbertRight φ)
    (traceHilbertRight_cyclic φ) T hT ?_ M hM hbound hc
  intro n a
  have hn := hT n
  change T n ∈ (operatorBicommutant (traceHilbertRepresentation φ).range : Set _) at hn
  rw [operatorBicommutant_coe] at hn
  have he := hn (traceHilbertRight φ a) (traceHilbertRight_mem_centralizer φ a)
  exact (congrArg (fun R => R (traceHilbertInclusion (faithfulTraceOfState φ) 1)) he).symm

theorem traceGNS_vector_injective (φ : FaithfulTracialState B)
    (S T : TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ))
    (hS : S ∈ operatorBicommutant (traceHilbertRepresentation φ).range)
    (hT : T ∈ operatorBicommutant (traceHilbertRepresentation φ).range)
    (h : S (traceHilbertInclusion (faithfulTraceOfState φ) 1) =
      T (traceHilbertInclusion (faithfulTraceOfState φ) 1)) : S = T := by
  change S ∈ (operatorBicommutant (traceHilbertRepresentation φ).range : Set _) at hS
  change T ∈ (operatorBicommutant (traceHilbertRepresentation φ).range : Set _) at hT
  rw [operatorBicommutant_coe] at hS hT
  apply DFunLike.coe_injective
  apply (traceHilbertRight_cyclic φ).equalizer S.continuous T.continuous
  funext a
  have hs := congrArg (fun R => R (traceHilbertInclusion (faithfulTraceOfState φ) 1))
    (hS (traceHilbertRight φ a) (traceHilbertRight_mem_centralizer φ a))
  have ht := congrArg (fun R => R (traceHilbertInclusion (faithfulTraceOfState φ) 1))
    (hT (traceHilbertRight φ a) (traceHilbertRight_mem_centralizer φ a))
  exact hs.symm.trans ((congrArg (traceHilbertRight φ a) h).trans ht)

end CStarAbsorption
