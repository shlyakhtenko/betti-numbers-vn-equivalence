import Microstates.StageTests
import CStarAbsorption.TraceConjugation
import CStarAbsorption.BoundedTraceCompleteness

/-! Closedness of the unitaries in the trace metric, for Lemma 5.3. -/
namespace Microstates.UnitaryLimit
open CStarAbsorption Filter
open scoped Topology ComplexOrder
noncomputable section
section Algebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem adjoint {a : ℕ → A} {x : A}
    (h : Tendsto (fun n => J (a n)) atTop (𝓝 (J x))) :
    Tendsto (fun n => J (star (a n))) atTop (𝓝 (J (star x))) := by
  simpa only [Function.comp_def,traceConjugation_inclusion] using
    ((traceConjugation_isometry τ).continuous.tendsto _).comp h

theorem left_inverse (u : ℕ → unitary A) (x : A)
    (h : Tendsto (fun n => J (u n).val) atTop (𝓝 (J x))) : star x * x = 1 := by
  have hmul : Tendsto (fun n => J (star (u n).val * x)) atTop (𝓝 (J (star x * x))) := by
    simpa only [Function.comp_def,traceHilbertRight_inclusion] using
      ((traceHilbertRight τ x).continuous.tendsto _).comp (adjoint τ h)
  apply traceHilbertInclusion_injective (faithfulTraceOfState τ)
  apply tendsto_nhds_unique hmul
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply (tendsto_iff_norm_sub_tendsto_zero.mp h).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [← map_sub]
  change ‖WordFlow.inclusion τ ((u n).val - x)‖ =
    ‖WordFlow.inclusion τ (star (u n).val * x - 1)‖
  rw [← WordFlow.left_unitary τ (u n).val (u n).property (star (u n).val * x - 1),
    mul_sub,← mul_assoc,(u n).property.2,one_mul,mul_one,← neg_sub,map_neg,norm_neg]

theorem unitary_limit (u : ℕ → unitary A) (x : A)
    (h : Tendsto (fun n => J (u n).val) atTop (𝓝 (J x))) : x ∈ unitary A := by
  refine ⟨left_inverse τ u x h,?_⟩
  simpa only [star_star] using left_inverse τ (fun n => (u n)⁻¹) (star x) (adjoint τ h)
end Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem exists_limit (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (u : ℕ → unitary V.toStarSubalgebra)
    (hc : CauchySeq (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (u n).val)) :
    ∃ v : unitary V.toStarSubalgebra,
      Tendsto (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (u n).val) atTop
        (𝓝 (traceHilbertInclusion (faithfulTraceOfState τ) v.val)) := by
  have hb : ∀ n, ‖(u n).val‖ ≤ 1 := by
    intro n
    rcases subsingleton_or_nontrivial V.toStarSubalgebra with hs | ht
    · rw [hs.elim (u n).val 0,norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary (u n)).le
  obtain ⟨x,_,_,hx⟩ := bounded_traceHilbert_cauchy_exists_limit V τ hnormal
    (fun n => (u n).val) 1 zero_le_one hb hc
  exact ⟨⟨x,unitary_limit τ u x hx⟩,hx⟩

end
end Microstates.UnitaryLimit
