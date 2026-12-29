import Microstates.FlowComposition
import Microstates.JointFlow
import Microstates.CoreRange
import Microstates.WordAssembly

namespace Microstates.FactorStep
open CanonicalTrace NielsenShear CStarAbsorption Complementation Monoid.Coprod FactorShear
  LocalWords WordCapture FreeConjugation NormedSpace ThreeSteps
open scoped ComplexOrder
noncomputable section
abbrev M := (groupVonNeumannAlgebra (Joint G)).toStarSubalgebra
local instance : IsClosed (M : Set (GroupHilbert (Joint G) →L[ℂ] GroupHilbert (Joint G))) :=
  vonNeumann_norm_isClosed _
local instance : StarOrderedRing M := vonNeumannStarOrderedRing (groupVonNeumannAlgebra (Joint G))

def old (g : G) : M := unit (inl g)
def new (j : Fin 3) : M := unit (fresh j)

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A) (i : A →⋆ₐ[ℂ] M)
    (hi : ∀ a, groupVectorFunctional (i a).val = τ.positiveMap a)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "σ" => state (Joint G)

set_option maxHeartbeats 1400000 in
include hi in
theorem step (u : G →* S) (hu : ∀ g, star (u g) = u g⁻¹)
    (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ.positiveMap.toLinearMap B)
    (hm : ∀ g, (u g : A) ∈ B none) (hg : ∀ g, g ≠ 1 → τ.positiveMap (u g : A) = 0)
    (hS : DenseRange S.subtype)
    (s : Fin 3 → S) (hs : ∀ j, (s j : A) ∈ B (some ()))
    (ts : ∀ j, τ.positiveMap (s j : A) = 0) (sk : ∀ j, star (s j) = -s j)
    (gen : Algebra.adjoin ℂ (Set.range u ∪ Set.range s) = ⊤)
    (ho : ∀ g, i (u g) = old g) (hn : ∀ j, i (exp (s j : A)) = new j)
    {c : G → GroupHilbert G} (hc : Good c) (j : Fin 3) (w : G) :
    ∃ θ : M ≃⋆ₐ[ℂ] M, (∀ a, (σ).positiveMap (θ a) = (σ).positiveMap a) ∧
      (∀ k : K, θ (old (SemidirectProduct.inr k)) = old (SemidirectProduct.inr k)) ∧
      (∀ l, j < l → θ (new l) = new l) ∧
      (∀ g, gap σ (θ (old g)) (old g) ≤ ‖J (s j)‖ * ‖c g‖) ∧
      gap σ (θ (old w)) (new j) ≤ ‖J (s j)‖ * ‖c w - groupDelta 1‖ := by
  have cover := CoreRange.covers i (fun g => ⟨_,ho g⟩) (fun l => ⟨_,hn l⟩)
  have inv (g : G) : old g⁻¹ * old g = 1 := by
    unfold old
    rw [← unit_mul,← map_mul,inv_mul_cancel,map_one,unit,map_one]
    rfl
  exact FlowComposition.combine τ S σ i hi old new inv
    (SpatialFlow.extend τ i hi cover) (fun l v => shear_map l v)
    u hu B hf hm hg hS s hs ts sk gen ho hn hc j w

end
end Microstates.FactorStep
