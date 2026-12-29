import CStarAbsorption.TailEmbeddingCoordinates

/-! Creation compression for arbitrary bounded head operators on the list Hilbert space. -/
namespace CStarAbsorption
open Complementation
variable {I : Type*} [One I]

theorem annihilation_coordinate (ξ : ListHilbert I) (w : ListWord I) :
    (star (creation I) ξ) w = ξ (prependIdentity w) :=
  (groupDelta_inner w (star (creation I) ξ)).symm.trans
    ((ContinuousLinearMap.adjoint_inner_right (creation I) (groupDelta w) ξ).trans
      ((congrArg (fun z => inner ℂ z ξ) (creation_delta w)).trans
        (groupDelta_inner (prependIdentity w) ξ)))

theorem annihilation_tailEmbedding_cons (g : I) (t : List I) (ξ : GroupHilbert I) :
    star (creation I) (tailEmbedding I (g :: t) ξ) = ξ 1 • groupDelta (g, t) :=
  lp.ext (funext (fun w => by
    classical
    simp [annihilation_coordinate, tailEmbedding_apply, prependIdentity,
      lp.coeFn_smul, groupDelta_eq_single, lp.single_apply, Pi.single_apply, Prod.ext_iff, eq_comm]))

theorem creation_head_compression_delta
    (T : GroupHilbert I →L[ℂ] GroupHilbert I) (g : I) (t : List I) :
    star (creation I) (headAmplification T (creation I (groupDelta (g, t)))) =
      (T (groupDelta 1)) 1 • groupDelta (g, t) :=
  (congrArg (fun ξ => star (creation I) (headAmplification T ξ))
    (creation_delta (g, t))).trans
    ((congrArg (fun ξ => star (creation I) (headAmplification T ξ))
      (tailEmbedding_delta (g :: t) (1 : I)).symm).trans
      ((congrArg (fun ξ : ListHilbert I => star (creation I) ξ)
        (headAmplification_tailEmbedding T (g :: t) (groupDelta 1))).trans
        (annihilation_tailEmbedding_cons g t (T (groupDelta 1)))))

theorem creation_head_compression (T : GroupHilbert I →L[ℂ] GroupHilbert I) :
    star (creation I) * headAmplification T * creation I =
      (T (groupDelta 1)) 1 • (1 : ListHilbert I →L[ℂ] ListHilbert I) :=
  ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (groupDelta_dense_span (ListWord I)))
    (fun _ h => match h with | ⟨w, hw⟩ => hw ▸ creation_head_compression_delta T w.1 w.2)

theorem creation_head_compression_inner (T : GroupHilbert I →L[ℂ] GroupHilbert I) :
    star (creation I) * headAmplification T * creation I =
      inner ℂ (groupDelta 1) (T (groupDelta 1)) • (1 : ListHilbert I →L[ℂ] ListHilbert I) :=
  (creation_head_compression T).trans
    (congrArg (fun c : ℂ => c • (1 : ListHilbert I →L[ℂ] ListHilbert I))
      (groupDelta_inner 1 (T (groupDelta 1))).symm)

theorem general_annihilation_singleton_sector (ξ : GroupHilbert I) :
    star (creation I) (tailEmbedding I [] ξ) = 0 :=
  lp.ext (g := (0 : ListHilbert I)) (funext (fun w => by
    classical
    simp [annihilation_coordinate, tailEmbedding_apply, prependIdentity]
    rfl))

end CStarAbsorption
