import CStarAbsorption.BoundedSpanConvergence
import CStarAbsorption.HeadAmplificationBicommutant

/-! Strong convergence on uniformly bounded families for the canonical amplification. -/
namespace CStarAbsorption
open Complementation Filter
open scoped Topology

theorem headAmplification_strong_zero {G I : Type*}
    (T : I → GroupHilbert G →L[ℂ] GroupHilbert G) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ n, ‖T n‖ ≤ M) (l : Filter I)
    (h : ∀ ξ, Tendsto (fun n => T n ξ) l (𝓝 0)) (ξ : ListHilbert G) :
    Tendsto (fun n => headAmplification (T n) ξ) l (𝓝 0) := by
  apply boundedOperators_tendsto_zero_of_dense_span
    (Set.range (groupDelta (G := G × List G)))
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span _))
    (fun n => headAmplification (T n)) M hM
    (fun n => (headAmplification_norm_le _).trans (hbound n)) l ?_ ξ
  rintro _ ⟨⟨g, t⟩, rfl⟩
  rw [← tailEmbedding_delta t g]
  simp_rw [headAmplification_tailEmbedding]
  simpa only [map_zero] using
    (tailEmbedding G t).continuous.continuousAt.tendsto.comp (h (groupDelta g))

theorem headAmplification_strong_tendsto {G I : Type*}
    (T : I → GroupHilbert G →L[ℂ] GroupHilbert G)
    (S : GroupHilbert G →L[ℂ] GroupHilbert G) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ n, ‖T n‖ ≤ M) (l : Filter I)
    (h : ∀ ξ, Tendsto (fun n => T n ξ) l (𝓝 (S ξ))) (ξ : ListHilbert G) :
    Tendsto (fun n => headAmplification (T n) ξ) l (𝓝 (headAmplification S ξ)) := by
  have hb (n : I) : ‖T n - S‖ ≤ M + ‖S‖ :=
    (norm_sub_le _ _).trans (add_le_add (hbound n) le_rfl)
  have hd (η : GroupHilbert G) :
      Tendsto (fun n => (T n - S) η) l (𝓝 0) := by
    simpa only [ContinuousLinearMap.sub_apply, sub_self] using
      (h η).sub (tendsto_const_nhds (x := S η))
  have hz := headAmplification_strong_zero (fun n => T n - S) (M + ‖S‖)
    (add_nonneg hM (norm_nonneg _)) hb l hd ξ
  have he (n : I) : headAmplification (T n - S) =
      headAmplification (T n) - headAmplification S := map_sub (headAmplificationHom G) _ _
  simp_rw [he, ContinuousLinearMap.sub_apply] at hz
  simpa only [zero_add, sub_add_cancel] using hz.add_const (headAmplification S ξ)

theorem groupVonNeumannInclusion_strong_tendsto {G I : Type*} [Group G]
    (T : I → (groupVonNeumannAlgebra G).toStarSubalgebra)
    (S : (groupVonNeumannAlgebra G).toStarSubalgebra) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ n, ‖T n‖ ≤ M) (l : Filter I)
    (h : ∀ ξ, Tendsto (fun n => (T n).val ξ) l (𝓝 (S.val ξ))) (ξ : ListHilbert G) :
    Tendsto (fun n => (groupVonNeumannInclusion G (T n)).val ξ) l
      (𝓝 ((groupVonNeumannInclusion G S).val ξ)) :=
  headAmplification_strong_tendsto (fun n => (T n).val) S.val M hM hbound l h ξ

end CStarAbsorption
