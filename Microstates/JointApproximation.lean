import Microstates.FactorStep
import Microstates.LongWords
namespace Microstates.JointApproximation
open FactorStep
open CanonicalTrace NielsenShear CStarAbsorption Complementation Monoid.Coprod FactorShear
  LocalWords WordCapture FreeConjugation NormedSpace ThreeSteps
open scoped ComplexOrder
noncomputable section
-- Use the Loewner order of CanonicalTrace.state in this proof.
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance : IsClosed (M : Set (GroupHilbert (Joint G) →L[ℂ] GroupHilbert (Joint G))) :=
  vonNeumann_norm_isClosed _
local instance : StarOrderedRing M := vonNeumannStarOrderedRing (groupVonNeumannAlgebra (Joint G))

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A) (i : A →⋆ₐ[ℂ] M)
    (hi : ∀ a, groupVectorFunctional (i a).val = τ.positiveMap a)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "σ" => state (Joint G)

set_option maxHeartbeats 1400000 in
include hi in
theorem approximate (u : G →* S) (hu : ∀ g, star (u g) = u g⁻¹)
    (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ.positiveMap.toLinearMap B)
    (hm : ∀ g, (u g : A) ∈ B none) (hg : ∀ g, g ≠ 1 → τ.positiveMap (u g : A) = 0)
    (hS : DenseRange S.subtype)
    (s : Fin 3 → S) (hs : ∀ j, (s j : A) ∈ B (some ()))
    (ts : ∀ j, τ.positiveMap (s j : A) = 0) (sk : ∀ j, star (s j) = -s j)
    (gen : Algebra.adjoin ℂ (Set.range u ∪ Set.range s) = ⊤)
    (ho : ∀ g, i (u g) = old g) (hn : ∀ j, i (exp (s j : A)) = new j)
    (N Q : StarSubalgebra ℂ M) (hN : ∀ g, old g ∈ N)
    (hQ : Q.toSubalgebra = Algebra.adjoin ℂ (Set.range (fun k : K => old (SemidirectProduct.inr k))))
    (near : RelativeTracialIsomorphismApprox σ N Q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Fin 3 → WordAssembly.Letters) (φ : N ≃⋆ₐ[ℂ] M), (∀ a, (σ).positiveMap (φ a) = (σ).positiveMap a.val) ∧
      (∀ a : N, a.val ∈ Q → φ a = a.val) ∧
      (∀ j, gap σ (φ ⟨old (StageModel.letter family j),hN _⟩)
        (old (StageModel.letter family j)) < ε) ∧
      ∀ j, gap σ (φ ⟨old (WordAssembly.embed (w j)),hN _⟩) (new j) < ε := by
  exact WordAssembly.assemble σ N Q (fun g => ⟨old g,hN g⟩) new hQ near LongWords.single
    (fun j => ‖J (s j)‖) (fun _ => norm_nonneg _)
    (fun j w c hc => FactorStep.step τ S i hi u hu B hf hm hg hS s hs ts sk gen ho hn hc j w) he

end
end Microstates.JointApproximation
