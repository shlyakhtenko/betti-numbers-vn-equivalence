import CStarAbsorption.TracialPositivePart

/-! Upper clipping and its norm bounds for positive approximants. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem positivePart_le_scalar (x : B) (hx : IsSelfAdjoint x) (r : ℝ) (hr : 0 ≤ r)
    (hbound : x ≤ algebraMap ℝ B r) : x⁺ ≤ algebraMap ℝ B r := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  apply cfc_le_algebraMap (fun t : ℝ => t⁺) r x
  intro t ht
  change max t 0 ≤ r
  exact max_le ((le_algebraMap_iff_spectrum_le (R := ℝ) hx).mp hbound t ht) hr

noncomputable def positiveClip (r : ℝ) (x : B) : B :=
  algebraMap ℝ B r - (algebraMap ℝ B r - x⁺)⁺

theorem positiveClip_bounds (r : ℝ) (hr : 0 ≤ r) (x : B) :
    0 ≤ positiveClip r x ∧ positiveClip r x ≤ algebraMap ℝ B r := by
  have hs : IsSelfAdjoint (algebraMap ℝ B r) :=
    (show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap B
  have hb := hs.sub (CFC.posPart_nonneg x).isSelfAdjoint
  have h := positivePart_le_scalar (algebraMap ℝ B r - x⁺) hb r hr
    (sub_le_self _ (CFC.posPart_nonneg x))
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (CFC.posPart_nonneg _)⟩

theorem positiveClip_norm_le (r : ℝ) (hr : 0 ≤ r) (x : B) :
    ‖positiveClip r x‖ ≤ r :=
  (CStarAlgebra.norm_le_iff_le_algebraMap _ hr (positiveClip_bounds r hr x).1).mpr
    (positiveClip_bounds r hr x).2

theorem positiveClip_l2_le (φ : FaithfulTracialState B) (r : ℝ)
    (x y : B) (hx : IsSelfAdjoint x) (hy : 0 ≤ y) (hyr : y ≤ algebraMap ℝ B r) :
    ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (positiveClip r x - y)‖ ≤
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (x - y)‖ := by
  have hs : IsSelfAdjoint (algebraMap ℝ B r) :=
    (show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap B
  have h := tracialPositivePart_norm_le φ
    (algebraMap ℝ B r - x⁺) (algebraMap ℝ B r - y)
    (hs.sub (CFC.posPart_nonneg x).isSelfAdjoint) (sub_nonneg.mpr hyr)
  have he1 : (algebraMap ℝ B r - x⁺)⁺ - (algebraMap ℝ B r - y) =
      -(positiveClip r x - y) := by
    dsimp only [positiveClip]
    abel
  have he2 : (algebraMap ℝ B r - x⁺) - (algebraMap ℝ B r - y) = -(x⁺ - y) := by
    abel
  rw [he1, he2, map_neg, map_neg, norm_neg, norm_neg] at h
  exact h.trans (tracialPositivePart_norm_le φ x y hx hy)

end CStarAbsorption
