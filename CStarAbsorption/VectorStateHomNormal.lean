import CStarAbsorption.SeparatingVectorPositive
import CStarAbsorption.VonNeumannStarOrder
import Mathlib.Analysis.CStarAlgebra.Hom

/-! State-preserving homomorphisms are normal when the target vector is separating. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H K I : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]

theorem vectorStateHom_preserves_positive_isLUB
    (N : VonNeumannAlgebra K) (M : VonNeumannAlgebra H) (ξ : K) (Ω : H)
    (g : N.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H)) (hg : ∀ a, g a ∈ M)
    (hsep : ∀ R : H →L[ℂ] H, R ∈ M → R Ω = 0 → R = 0)
    (htrace : ∀ a, inner ℂ Ω (g a Ω) = inner ℂ ξ (a.val ξ))
    (T : I → N.toStarSubalgebra) (S : N.toStarSubalgebra)
    (hpos : ∀ i, 0 ≤ T i) (hmono : Monotone T) (hS : IsLUB (Set.range T) S) :
    IsLUB (Set.range (fun i => g (T i))) (g S) := by
  letI := vonNeumann_norm_isClosed N
  letI := vonNeumannStarOrderedRing N
  have hm : Monotone (fun i => g (T i)) :=
    (OrderHomClass.monotone g).comp hmono
  have hb (i : I) : ‖g (T i)‖ ≤ ‖S‖ :=
    (NonUnitalStarAlgHom.norm_apply_le g (T i)).trans
      (CStarAlgebra.norm_le_norm_of_nonneg_of_le (hpos i) (hS.1 (Set.mem_range_self i)))
  obtain ⟨R, hR, hlim⟩ := monotone_operator_exists_strong_lub
    (fun i => g (T i)) hm ‖S‖ (norm_nonneg _) hb
  have hRM : R ∈ M := vonNeumann_strong_limit_mem M _ R atTop (fun i => hg (T i)) hlim
  have hle : R ≤ g S := hR.2 (by
    rintro _ ⟨i, rfl⟩
    exact OrderHomClass.monotone g (hS.1 (Set.mem_range_self i)))
  have h1 : Tendsto (fun i => inner ℂ Ω (g (T i) Ω)) atTop
      (𝓝 (inner ℂ Ω (R Ω))) := tendsto_const_nhds.inner (hlim Ω)
  have h2 : Tendsto (fun i => inner ℂ Ω (g (T i) Ω)) atTop
      (𝓝 (inner ℂ Ω (g S Ω))) := by
    simp_rw [htrace]
    exact tendsto_const_nhds.inner (vonNeumann_positive_tendsto_isLUB N T S hpos hmono hS ξ)
  have he := tendsto_nhds_unique h1 h2
  have hz : g S - R = 0 := separatingVector_positive_eq_zero M Ω hsep _
    (M.toStarSubalgebra.sub_mem (hg S) hRM) (sub_nonneg.mpr hle) (by
      simp only [ContinuousLinearMap.sub_apply, inner_sub_right, he, sub_self])
  exact (sub_eq_zero.mp hz).symm ▸ hR

theorem traceGNSHom_preserves_positive_isLUB {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : FaithfulTracialState B) (N : VonNeumannAlgebra K) (ξ : K)
    (g : N.toStarSubalgebra →⋆ₐ[ℂ]
      (TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ)))
    (hg : ∀ a, g a ∈ operatorBicommutant (traceHilbertRepresentation φ).range)
    (htrace : ∀ a, inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (g a (traceHilbertInclusion (faithfulTraceOfState φ) 1)) = inner ℂ ξ (a.val ξ))
    (T : I → N.toStarSubalgebra) (S : N.toStarSubalgebra)
    (hpos : ∀ i, 0 ≤ T i) (hmono : Monotone T) (hS : IsLUB (Set.range T) S) :
    IsLUB (Set.range (fun i => g (T i))) (g S) := by
  apply vectorStateHom_preserves_positive_isLUB N
    (operatorBicommutant (traceHilbertRepresentation φ).range) ξ
    (traceHilbertInclusion (faithfulTraceOfState φ) 1) g hg ?_ htrace T S hpos hmono hS
  intro R hR hz
  exact traceGNS_vector_injective φ R 0 hR
    (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra.zero_mem
    (by simpa only [ContinuousLinearMap.zero_apply] using hz)

end CStarAbsorption
