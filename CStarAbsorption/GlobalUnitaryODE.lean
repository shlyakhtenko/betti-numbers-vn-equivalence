import CStarAbsorption.GlobalMultiplicationODE
import CStarAbsorption.SkewMultiplicationODE

/-! # Global norm continuously differentiable unitary solutions -/
namespace CStarAbsorption
open scoped NNReal
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B]
  [CStarRing B] [StarModule ℂ B] [NormOneClass B] [CompleteSpace B]

theorem skewActionODE_global_unitary_exists (α : ℝ → B →⋆ₐ[ℂ] B)
    (hzero : α 0 = 1) (hadd : ∀ s t, α (s + t) = α s * α t)
    (hcont : ∀ s, Continuous (α s)) (H : B) (K : ℝ≥0)
    (hK : ∀ t, ‖α t H‖ ≤ K) (horbit : Continuous (fun t => α t H))
    (hH : star H = -H) :
    ∃ V : ℝ → B, V 0 = 1 ∧ Continuous (fun t => α t H * V t) ∧
      ∀ t, HasDerivAt V (α t H * V t) t ∧
        star (V t) * V t = 1 ∧ V t * star (V t) = 1 ∧ ‖V t - 1‖ ≤ |t| * K := by
  obtain ⟨V, hV0, hV, hdc⟩ :=
    multiplicationODE_global_exists α hzero hadd hcont H K hK horbit
  have hstar (t : ℝ) : star (α t H) = -α t H := by rw [← map_star, hH, map_neg]
  refine ⟨V, hV0, hdc, ?_⟩
  intro t
  have hε : 0 < |t| + 1 := by positivity
  have ht : t ∈ Set.Ioo (-(|t| + 1)) (|t| + 1) := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  exact ⟨hV t,
    skewMultiplicationODE_left_unitary (fun u => α u H) V (|t| + 1) hε hstar hV0
      (fun u _ => hV u) t ht,
    skewMultiplicationODE_right_unitary (fun u => α u H) V (|t| + 1) hε K hK hstar hV0
      (fun u _ => hV u) t ht,
    skewMultiplicationODE_displacement (fun u => α u H) V (|t| + 1) hε K hK hstar hV0
      (fun u _ => hV u) t ht⟩

end CStarAbsorption
