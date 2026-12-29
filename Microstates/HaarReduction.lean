import Microstates.JointLogs
import Microstates.CoprodFree
namespace Microstates.HaarReduction
open LogCore JointRelative FactorStep CanonicalTrace NielsenShear CStarAbsorption Complementation
  LocalWords FreeConjugation NormedSpace ThreeSteps
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder

local instance : IsClosed (M : Set (GroupHilbert (Joint G) →L[ℂ] GroupHilbert (Joint G))) :=
  vonNeumann_norm_isClosed _
local instance : StarOrderedRing M := vonNeumannStarOrderedRing (groupVonNeumannAlgebra (Joint G))
local notation "σ" => state (Joint G)

def noise := CoprodFree.factors G (FreeGroup (Fin 3)) (some ())

theorem approximate (s : Fin 3 → M) (hs : ∀ j, s j ∈ noise)
    (ts : ∀ j, (σ).positiveMap (s j) = 0) (sk : ∀ j, star (s j) = -s j)
    (hn : ∀ j, exp (s j) = new j)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Fin 3 → WordAssembly.Letters) (φ : N ≃⋆ₐ[ℂ] M), (∀ a, (σ).positiveMap (φ a) = (σ).positiveMap a.val) ∧
      (∀ a : N, a.val ∈ Q → φ a = a.val) ∧
      (∀ j, gap σ (φ ⟨old (StageModel.letter family j),contains _⟩)
        (old (StageModel.letter family j)) < ε) ∧
      ∀ j, gap σ (φ ⟨old (WordAssembly.embed (w j)),contains _⟩) (new j) < ε := by
  exact JointLogs.approximate _ (CoprodFree.free G (FreeGroup (Fin 3)))
    (fun g => RegularBase.mem JointRelative.rep g) s hs ts sk hn he

end
end Microstates.HaarReduction
