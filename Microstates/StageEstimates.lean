import Microstates.StageLift
import Microstates.StageWords
import Microstates.WordEndpoint

namespace Microstates.StageEstimates
open StageModel StagePairs StageBase CommonStage SemidirectProduct StageDiagram Transvection
  StageIdentification CStarAbsorption Complementation CanonicalTrace StageDensity ThreeSteps
open scoped Classical ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
variable (n : ℕ)
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 14000000

theorem exact_of_zero {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (x y : A) (h : gap τ x y = 0) : x = y := by
  apply sub_eq_zero.mp
  apply traceHilbertInclusion_injective (faithfulTraceOfState τ)
  rw [map_zero]
  exact norm_eq_zero.mp h

theorem estimates (r : G n →* G (n+1))
    (ha : ∀ k : A n, r (inr k) = inr (StageInclusion.iota n k)) {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Fin 3 → WordAssembly.Letters) (p : Iso (G (n+1)) (common n)),
      (∀ x, p.e (regular (G (n+1)) (NextAmalgam.left n x)).val =
        (regular (common n) (includeP n x)).val) ∧
      (∀ j, gap (state (common n)) (p.e (regular (G (n+1)) (old (n+1) j)).val)
        (regular (common n) (includeOld n (kept n j))).val < ε) ∧
      ∀ j, gap (state (common n)) (p.e (regular (G (n+1))
        (ConnectingMaps.wordMap n (WordAssembly.embed (w j)))).val)
        (regular (common n) (FreshStage.noise n r j)).val < ε := by
  obtain ⟨m,ma,mb,mp,mq,hl,hn⟩ := commonDiagram n r ha
  obtain ⟨w,e,hfix,hx,hw⟩ := WordEndpoint.words he
  obtain ⟨p,hp,hq⟩ := StageLift.lift n m ma mb mp mq e hfix
  let f := fun x y => gap (state (common n)) (p.e (regular (G (n+1)) x).val) (regular (common n) y).val
  refine ⟨w,p,fun x => exact_of_zero _ _ _ (hp x),?_,?_⟩
  · intro j
    have h := hq (letter LocalWords.family j) (JointStage.incl (letter LocalWords.family j))
    exact (congrArg₂ f (NextAmalgam.right_letter n j) (hl j)).symm.trans_lt (h.trans_lt (hx j))
  · intro j
    have h := hq (WordAssembly.embed (w j)) (JointStage.noise j)
    exact (congrArg₂ f (StageWords.word n _) (hn j)).symm.trans_lt (h.trans_lt (hw j))

end
end Microstates.StageEstimates
