import Microstates.WordIsomorphism
import Microstates.RepresentedGroup
import Microstates.StageIdentification
namespace Microstates.WordEndpoint
open LogCore JointRelative FactorStep CanonicalTrace NielsenShear CStarAbsorption Complementation
  LocalWords FreeConjugation NormedSpace ThreeSteps
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder

local instance : IsClosed (M : Set (GroupHilbert (Joint G) →L[ℂ] GroupHilbert (Joint G))) :=
  vonNeumann_norm_isClosed _
local instance : StarOrderedRing M := vonNeumannStarOrderedRing (groupVonNeumannAlgebra (Joint G))
local notation "σ" => state (Joint G)


local instance : IsClosed (N : Set M) :=
  (vonNeumann_norm_isClosed (RingDensity.closureOf JointRelative.rep)).preimage
    (continuous_subtype_val : Continuous (fun x : M => x.val))

set_option maxHeartbeats 1200000 in
theorem identify (φ : N ≃⋆ₐ[ℂ] M)
    (ht : ∀ a, (σ).positiveMap (φ a) = (σ).positiveMap a.val) :
    ∃ p : StageIdentification.Iso G (Joint G),
      ∀ g, p.e (regular G g).val = φ ⟨old g,contains g⟩ :=
  RepresentedGroup.regularIso (G := G) (D := Joint G) N JointRelative.rep contains φ
    (RingDensity.dense JointRelative.rep) ht JointLogs.centered

def estimates (ε : ℝ) (w : Fin 3 → WordAssembly.Letters) (f : G → M) : Prop :=
  (∀ k : K, f (SemidirectProduct.inr k) = old (SemidirectProduct.inr k)) ∧
  (∀ j, gap σ (f (StageModel.letter family j)) (old (StageModel.letter family j)) < ε) ∧
  ∀ j, gap σ (f (WordAssembly.embed (w j))) (new j) < ε

theorem fixes (k : K) : old (SemidirectProduct.inr k) ∈ Q :=
  RegularBase.mem base k

set_option maxHeartbeats 3500000 in
theorem words {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Fin 3 → WordAssembly.Letters) (p : StageIdentification.Iso G (Joint G)),
      estimates ε w (fun g => p.e (regular G g).val) := by
  obtain ⟨w,φ,ht,hq,hx,hw⟩ := WordIsomorphism.simultaneous he
  obtain ⟨p,val⟩ := identify φ ht
  have hh : estimates ε w (fun g => φ ⟨old g,contains g⟩) :=
    ⟨fun k => hq ⟨old (SemidirectProduct.inr k),contains _⟩ (fixes k),hx,hw⟩
  exact ⟨w,p,Eq.mpr (congrArg (estimates ε w) (funext val)) hh⟩

end
end Microstates.WordEndpoint
