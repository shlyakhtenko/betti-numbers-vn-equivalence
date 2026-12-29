import Microstates.TraceDomination
import Microstates.StableCoding
import Microstates.FrameTrace
import Microstates.ChartTrace

namespace Microstates.StableWeights
open MinimalTrace Complementation CornerChart CStarAbsorption TraceDomination Stabilization
open scoped ComplexOrder
noncomputable section
variable {G H : Type*} [Group G] [Group H] {n : ℕ}
local instance (D : Type*) [Group D] :
    IsClosed ((groupVonNeumannAlgebra D).toStarSubalgebra : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

theorem canonical (G : Type*) [Group G] : Law (τ (G := G)) := by
  refine ⟨cyclic,fun a hn => ?_⟩
  change 0 < (groupVectorFunctional (star a.val*a.val)).re
  rw [groupVectorFunctional_square_re]
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro hz
  apply hn
  apply Subtype.ext
  apply (groupVectorFunctional_square_eq_zero_iff a.property).mp
  rw [groupVectorFunctional_star_mul,hz,inner_zero_right]

variable {r : Matrix (Fin n) (Fin n) (M G)} (D : CornerChart.Chart (M H) (Matrix (Fin n) (Fin n) (M G)) r)

def weight : M H →ₗ[ℂ] ℂ := LinearMap.comp (R₁ := ℂ) (R₂ := ℂ) (R₃ := ℂ) (σ₁₂ := RingHom.id ℂ) (σ₂₃ := RingHom.id ℂ) (FrameTrace.tr (G := G) (n := n)) D.inc

theorem law : Law (weight D) :=
  ⟨ChartTrace.cyclicity D FrameTrace.tr FrameTrace.cycle,
   ChartTrace.positive D FrameTrace.tr FrameTrace.positive⟩

theorem comparison (fd : FiniteDimensional ℂ (FCCenter.Z H)) :
    (∃ c : ℝ, 0 < c ∧ ∀ x : M H, 0 ≤ x → (weight D x).re ≤ c*(τ x).re) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x : M H, 0 ≤ x → (τ x).re ≤ c*(weight D x).re) :=
  ⟨TraceDomination.compare (groupVonNeumannAlgebra H) fd (canonical H) (law D),
    TraceDomination.compare (groupVonNeumannAlgebra H) fd (law D) (canonical H)⟩

end
end Microstates.StableWeights
