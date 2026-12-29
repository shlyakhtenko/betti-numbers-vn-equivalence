import Microstates.TraceChange
import Microstates.StableWeights
import Microstates.CanonicalTrace

namespace Microstates.CornerState
open MinimalTrace Complementation CornerChart CStarAbsorption StableWeights
open scoped ComplexOrder
noncomputable section
variable {G H : Type*} [Group G] [Group H] {n : ℕ}
local instance (D : Type*) [Group D] :
    IsClosed ((groupVonNeumannAlgebra D).toStarSubalgebra : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type*) [Group D] : StarOrderedRing (M D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

theorem real (a : Matrix (Fin n) (Fin n) (M G)) :
    (FrameTrace.tr (star a*a)).im = 0 := by
  change (∑ i, τ ((star a*a) i i)).im = 0
  simp only [Matrix.mul_apply,map_sum,Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  change (groupVectorFunctional (star (a j i).val*(a j i).val)).im = 0
  rw [groupVectorFunctional_star_mul,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
  exact Complex.ofReal_im _

variable {r : Matrix (Fin n) (Fin n) (M G)} (D : Chart (M H) (Matrix (Fin n) (Fin n) (M G)) r)

theorem squares (x : M H) : (weight D (star x*x)).im = 0 := by
  change (FrameTrace.tr (D.inc (star x*x))).im = 0
  rw [D.mul,D.adj]
  exact real _

theorem pos : 0 < (weight D 1).re := by
  have hn : (1 : M H) ≠ 0 := fun hz => by
    have he := (CanonicalTrace.state H).normalized
    rw [hz,map_zero] at he
    exact zero_ne_one he
  simpa only [star_one,one_mul] using (law D).strict _ hn

def state : FaithfulTracialState (M H) :=
  TraceBlend.normalize (weight D) (law D) (squares D) _ (pos D) (by
    apply Complex.ext
    · rfl
    simpa only [star_one,one_mul,Complex.ofReal_im] using squares D 1)

theorem formula (x : M H) :
    (state D).positiveMap x = weight D x / weight D 1 := by
  have h : weight D 1 = ((weight D 1).re : ℂ) := by
    apply Complex.ext
    · rfl
    simpa only [star_one,one_mul,Complex.ofReal_im] using squares D 1
  change (((weight D 1).re : ℂ)⁻¹)*weight D x = _
  rw [div_eq_mul_inv,mul_comm,← h]

theorem transfer (fd : FiniteDimensional ℂ (FCCenter.Z H))
    {l : ℕ} (X : Fin l → M H)
    (models : ∀ η : FaithfulTracialState (M H), TraceMixture.Models X η.positiveMap.toLinearMap) :
    OrbitRate.Bounded (state D).positiveMap.toLinearMap X ↔
      OrbitRate.Bounded (CanonicalTrace.state H).positiveMap.toLinearMap X :=
  TraceChange.iff_of_models (groupVonNeumannAlgebra H) fd X models _ _

end
end Microstates.CornerState
