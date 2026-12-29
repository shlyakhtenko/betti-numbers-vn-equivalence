import CStarAbsorption.TailCompression

/-! Spatial agreement with amplification extends to bicommutants. -/
namespace CStarAbsorption
open Complementation

noncomputable def spatialTailIntertwiner {G : Type*}
    (W : GroupHilbert G ≃ₗᵢ[ℂ] ListHilbert G) (t : List G) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  W.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (tailEmbedding G t).toContinuousLinearMap

theorem spatialTailIntertwiner_commutes {G : Type*}
    (W : GroupHilbert G ≃ₗᵢ[ℂ] ListHilbert G)
    (a : GroupHilbert G →L[ℂ] GroupHilbert G)
    (ha : W.conjStarAlgEquiv a = headAmplification a) (t : List G) :
    a * spatialTailIntertwiner W t = spatialTailIntertwiner W t * a := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply W.injective
  change W (a (W.symm (tailEmbedding G t ξ))) = W (W.symm (tailEmbedding G t (a ξ)))
  rw [W.apply_symm_apply]
  change W.conjStarAlgEquiv a (tailEmbedding G t ξ) = tailEmbedding G t (a ξ)
  rw [ha, headAmplification_tailEmbedding]

theorem spatial_eq_headAmplification_on_bicommutant {G : Type*}
    (W : GroupHilbert G ≃ₗᵢ[ℂ] ListHilbert G)
    (S : Set (GroupHilbert G →L[ℂ] GroupHilbert G))
    (hS : ∀ a ∈ S, W.conjStarAlgEquiv a = headAmplification a)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hT : T ∈ Set.centralizer (Set.centralizer S)) :
    W.conjStarAlgEquiv T = headAmplification T := by
  have ht (t : List G) : spatialTailIntertwiner W t ∈ Set.centralizer S :=
    fun a ha => spatialTailIntertwiner_commutes W a (hS a ha) t
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span (G × List G)))
  rintro _ ⟨⟨g, t⟩, rfl⟩
  rw [← tailEmbedding_delta t g, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    headAmplification_tailEmbedding]
  have he : W.symm (tailEmbedding G t (T (groupDelta g))) =
      T (W.symm (tailEmbedding G t (groupDelta g))) :=
    DFunLike.congr_fun (hT (spatialTailIntertwiner W t) (ht t)) (groupDelta g)
  exact (congrArg W he).symm.trans (W.apply_symm_apply _)

end CStarAbsorption
