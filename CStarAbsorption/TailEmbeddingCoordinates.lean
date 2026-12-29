import CStarAbsorption.HeadAmplificationAlgebra

/-! Coordinate formulas for fixed-tail Hilbert space embeddings. -/
namespace CStarAbsorption
open Complementation

theorem tailEmbedding_hasSum {G : Type*} (t : List G) (ξ : GroupHilbert G) :
    HasSum (fun g => ξ g • groupDelta (g, t)) (tailEmbedding G t ξ) := by
  simpa only [map_smul, LinearIsometry.coe_toContinuousLinearMap, tailEmbedding_delta] using
    (tailEmbedding G t).toContinuousLinearMap.hasSum (groupHilbert_hasSum ξ)

theorem tailEmbedding_apply {G : Type*} [DecidableEq G] (t : List G) (ξ : GroupHilbert G)
    (w : G × List G) :
    tailEmbedding G t ξ w = if w.2 = t then ξ w.1 else 0 := by
  classical
  have h := (lp.evalCLM ℂ (fun _ : G × List G => ℂ) 2 w).hasSum
    (tailEmbedding_hasSum t ξ)
  change HasSum (fun g => (ξ g • groupDelta (g, t)) w) (tailEmbedding G t ξ w) at h
  rw [← h.tsum_eq]
  rcases w with ⟨g, s⟩
  by_cases ht : s = t
  · subst s
    simp [lp.coeFn_smul, groupDelta_eq_single, lp.single_apply, Pi.single_apply,
      Prod.mk.injEq]
    simpa only [eq_comm] using (tsum_ite_eq g (fun b => ξ b))
  · simp [lp.coeFn_smul, groupDelta_eq_single, lp.single_apply, Prod.mk.injEq, ht]

theorem tailSlice_tailEmbedding {G : Type*} [DecidableEq G]
    (t s : List G) (ξ : GroupHilbert G) :
    tailSlice (tailEmbedding G t ξ) s = if s = t then ξ else 0 := by
  apply lp.ext
  funext g
  by_cases h : s = t <;> simp [tailSlice_apply, tailEmbedding_apply, h]
  rfl

theorem headAmplification_tailEmbedding {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (t : List G) (ξ : GroupHilbert G) :
    headAmplification T (tailEmbedding G t ξ) = tailEmbedding G t (T ξ) := by
  classical
  apply lp.ext
  funext w
  by_cases h : w.2 = t <;>
    simp [headAmplification_apply, tailSlice_tailEmbedding, tailEmbedding_apply, h]
  rfl

theorem headAmplification_norm {G : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) : ‖headAmplification T‖ = ‖T‖ := by
  apply le_antisymm (headAmplification_norm_le T)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  have h := (headAmplification T).le_opNorm (tailEmbedding G [] ξ)
  simpa only [headAmplification_tailEmbedding, (tailEmbedding G []).norm_map] using h

theorem headAmplification_vacuum {G : Type*} [Group G]
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    headAmplification T (vacuum G) = tailEmbedding G [] (T (groupDelta (1 : G))) := by
  simpa only [tailEmbedding_delta] using
    headAmplification_tailEmbedding T [] (groupDelta (1 : G))

end CStarAbsorption
