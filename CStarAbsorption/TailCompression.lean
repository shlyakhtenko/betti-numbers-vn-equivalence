import CStarAbsorption.TailEmbeddingCoordinates

/-! Bounded tail slices and operator matrix entries. -/
namespace CStarAbsorption
open Complementation

theorem tailSlice_norm_le {G : Type*} (ξ : ListHilbert G) (t : List G) :
    ‖tailSlice ξ t‖ ≤ ‖ξ‖ := by
  classical
  have h := (tailSlice_norm_sq_summable ξ).sum_le_tsum {t} (fun _ _ => sq_nonneg _)
  simp only [Finset.sum_singleton, ← norm_sq_eq_tail_sum] at h
  nlinarith [norm_nonneg (tailSlice ξ t), norm_nonneg ξ]

noncomputable def tailSliceCLM (G : Type*) (t : List G) :
    ListHilbert G →L[ℂ] GroupHilbert G :=
  ({ toFun := fun ξ => tailSlice ξ t
     map_add' := fun ξ η => tailSlice_add ξ η t
     map_smul' := fun c ξ => tailSlice_smul c ξ t } : ListHilbert G →ₗ[ℂ] GroupHilbert G).mkContinuous 1 (fun ξ => by simpa only [one_mul] using tailSlice_norm_le ξ t)

theorem tailSliceCLM_apply {G : Type*} (t : List G) (ξ : ListHilbert G) :
    tailSliceCLM G t ξ = tailSlice ξ t := rfl

noncomputable def tailCompression {G : Type*}
    (R : ListHilbert G →L[ℂ] ListHilbert G) (s t : List G) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  (tailSliceCLM G s).comp (R.comp (tailEmbedding G t).toContinuousLinearMap)

theorem tailCompression_apply {G : Type*}
    (R : ListHilbert G →L[ℂ] ListHilbert G) (s t : List G) (ξ : GroupHilbert G) :
    tailCompression R s t ξ = tailSlice (R (tailEmbedding G t ξ)) s := rfl

theorem tailCompression_commutes {G : Type*}
    (R : ListHilbert G →L[ℂ] ListHilbert G)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (h : R * headAmplification T = headAmplification T * R) (s t : List G) :
    tailCompression R s t * T = T * tailCompression R s t := by
  apply ContinuousLinearMap.ext
  intro ξ
  change tailSlice (R (tailEmbedding G t (T ξ))) s =
    T (tailSlice (R (tailEmbedding G t ξ)) s)
  rw [← headAmplification_tailEmbedding,
    ← tailSlice_headAmplification T (R (tailEmbedding G t ξ)) s]
  exact congrArg (fun z => tailSlice z s) (DFunLike.congr_fun h (tailEmbedding G t ξ))

theorem tailCompression_ext {G : Type*}
    {R Q : ListHilbert G →L[ℂ] ListHilbert G}
    (h : ∀ s t, tailCompression R s t = tailCompression Q s t) : R = Q := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span (G × List G)))
  rintro _ ⟨w, rfl⟩
  apply lp.ext
  funext v
  have h' := congrArg (fun P : GroupHilbert G →L[ℂ] GroupHilbert G =>
    P (groupDelta w.1) v.1) (h v.2 w.2)
  simpa only [tailCompression_apply, tailSlice_apply, tailEmbedding_delta, Prod.eta] using h'

theorem headAmplification_commutes_of_tailCompression {G : Type*}
    (R : ListHilbert G →L[ℂ] ListHilbert G)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (h : ∀ s t, tailCompression R s t * T = T * tailCompression R s t) :
    R * headAmplification T = headAmplification T * R := by
  apply tailCompression_ext
  intro s t
  apply ContinuousLinearMap.ext
  intro ξ
  change tailSlice (R (headAmplification T (tailEmbedding G t ξ))) s =
    tailSlice (headAmplification T (R (tailEmbedding G t ξ))) s
  rw [headAmplification_tailEmbedding, tailSlice_headAmplification]
  exact DFunLike.congr_fun (h s t) ξ

end CStarAbsorption
