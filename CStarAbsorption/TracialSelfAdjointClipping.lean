import CStarAbsorption.TracialClipping

/-! Shifting positive clipping to bounded selfadjoint targets. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def selfAdjointClip (r : ℝ) (x : B) : B :=
  positiveClip (r + r) (x + algebraMap ℝ B r) - algebraMap ℝ B r

theorem selfAdjointClip_isSelfAdjoint (r : ℝ) (hr : 0 ≤ r) (x : B) :
    IsSelfAdjoint (selfAdjointClip r x) := by
  exact (positiveClip_bounds (r + r) (add_nonneg hr hr) _).1.isSelfAdjoint.sub
    ((show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap B)

theorem selfAdjointClip_norm_le (r : ℝ) (hr : 0 ≤ r) (x : B) :
    ‖selfAdjointClip r x‖ ≤ 3 * r := by
  have hs : ‖algebraMap ℝ B r‖ ≤ r := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hr ?_).mpr le_rfl
    exact algebraMap_nonneg B hr
  have h := positiveClip_norm_le (r + r) (add_nonneg hr hr) (x + algebraMap ℝ B r)
  exact (norm_sub_le _ _).trans (by linarith)

theorem selfAdjointClip_l2_le (φ : FaithfulTracialState B) (r : ℝ) (x y : B)
    (hx : IsSelfAdjoint x) (hylo : -(algebraMap ℝ B r) ≤ y)
    (hyhi : y ≤ algebraMap ℝ B r) :
    ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (selfAdjointClip r x - y)‖ ≤
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (x - y)‖ := by
  have hs : IsSelfAdjoint (algebraMap ℝ B r) :=
    (show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap B
  have hlo : 0 ≤ y + algebraMap ℝ B r := by
    simpa [add_comm] using add_le_add_right hylo (algebraMap ℝ B r)
  have hhi : y + algebraMap ℝ B r ≤ algebraMap ℝ B (r + r) := by
    simpa only [map_add, add_comm] using add_le_add_right hyhi (algebraMap ℝ B r)
  have h := positiveClip_l2_le φ (r + r) (x + algebraMap ℝ B r)
    (y + algebraMap ℝ B r) (hx.add hs) hlo hhi
  have he : positiveClip (r + r) (x + algebraMap ℝ B r) -
      (y + algebraMap ℝ B r) = selfAdjointClip r x - y := by
    dsimp only [selfAdjointClip]
    abel
  simpa only [he, add_sub_add_right_eq_sub] using h

theorem selfAdjointClip_l2_le_at_norm (φ : FaithfulTracialState B) (x y : B)
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (selfAdjointClip ‖y‖ x - y)‖ ≤
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (x - y)‖ :=
  selfAdjointClip_l2_le φ ‖y‖ x y hx hy.neg_algebraMap_norm_le_self
    hy.le_algebraMap_norm_self

end CStarAbsorption
