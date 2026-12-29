import Microstates.HaarLog
import Microstates.HaarReduction
namespace Microstates.WordIsomorphism
open LogCore JointRelative FactorStep CanonicalTrace NielsenShear CStarAbsorption Complementation
  LocalWords FreeConjugation NormedSpace ThreeSteps
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder

local instance : IsClosed (M : Set (GroupHilbert (Joint G) →L[ℂ] GroupHilbert (Joint G))) :=
  vonNeumann_norm_isClosed _
local instance : StarOrderedRing M := vonNeumannStarOrderedRing (groupVonNeumannAlgebra (Joint G))
local notation "σ" => state (Joint G)

theorem logs (j : Fin 3) : ∃ X : M, X ∈ HaarReduction.noise ∧
    (σ).positiveMap X = 0 ∧ star X = -X ∧ exp X = new j := by
  let v := (regular (Joint G)).comp (Monoid.Coprod.inr : FreeGroup (Fin 3) →* Joint G)
  have hm : leftRegularOperator (fresh j : Joint G) ∈ RingDensity.closureOf v :=
    RegularBase.mem v (FreeGroup.of j)
  exact HaarLog.logarithm (fresh j) (ShiftRange.fresh_powers j) HaarLog.inversion
    (HaarLog.on_fresh j) (RingDensity.closureOf v) hm

theorem simultaneous {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Fin 3 → WordAssembly.Letters) (φ : N ≃⋆ₐ[ℂ] M), (∀ a, (σ).positiveMap (φ a) = (σ).positiveMap a.val) ∧
      (∀ a : N, a.val ∈ Q → φ a = a.val) ∧
      (∀ j, gap σ (φ ⟨old (StageModel.letter family j),contains _⟩)
        (old (StageModel.letter family j)) < ε) ∧
      ∀ j, gap σ (φ ⟨old (WordAssembly.embed (w j)),contains _⟩) (new j) < ε := by
  choose s hs ht hk hn using logs
  exact HaarReduction.approximate s hs ht hk hn he

end
end Microstates.WordIsomorphism
