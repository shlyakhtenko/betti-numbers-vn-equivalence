import Microstates.StageDiagram
import Microstates.PairIso
import Microstates.ProductIso

namespace Microstates.StageLift
open StageModel StagePairs StageBase CommonStage SemidirectProduct PairAmalgam StageDiagram
  StageIdentification CStarAbsorption Complementation CanonicalTrace StageDensity ThreeSteps
open scoped Classical ComplexOrder
noncomputable section
variable (n : ℕ)
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 6000000

theorem lift (m : Diagram (Base n) (P n) (CommonAmalgam.Side n) (common n))
    (ma : m.a = a n) (mb : m.b = c n) (mp : m.p = includeP n)
    (mq : Function.Injective m.q) (e : Iso LocalWords.G JointStage.J)
    (fix : ∀ k : LocalWords.K, e.e (regular LocalWords.G (inr k)).val =
      (regular JointStage.J (JointStage.incl (inr k))).val) :
    ∃ p : Iso (G (n+1)) (common n),
      (∀ x, gap (state (common n)) (p.e (regular (G (n+1)) (NextAmalgam.left n x)).val)
        (regular (common n) (includeP n x)).val = 0) ∧
      ∀ x y, gap (state (common n)) (p.e (regular (G (n+1)) (NextAmalgam.right n (1,x))).val)
        (regular (common n) (m.q (1,y))).val =
        gap (state JointStage.J) (e.e (regular LocalWords.G x).val) (regular JointStage.J y).val := by
  letI : Fintype (Base n) := Fintype.ofFinite _
  letI : Countable (P n) := StageDiagram.count (fresh n)
  letI : Countable JointStage.J := joint
  let k : LocalWords.K →* LocalWords.G := inr
  obtain ⟨u,hu,du⟩ := ProductIso.amplify (Flips n) (JointStage.incl.comp k) k e fix
  have baseFix : ∀ d, u.e (regular (NextAmalgam.Side n) ((nextDiagram n).b d)).val =
      (regular (CommonAmalgam.Side n) (m.b d)).val := by
    rw [mb]
    exact fun d => hu d.1 d.2
  obtain ⟨p,hp,hq⟩ := PairIso.transfer m (nextDiagram n) (ma.symm ▸ injA n)
    (mb.symm ▸ injC n) (mp.symm ▸ (CommonStage.embeddings n).1) mq ma.symm u baseFix
  rw [mp] at hp
  refine ⟨p,hp,?_⟩
  intro x y
  refine (hq (1,x) (1,y)).trans ((du x y).trans ?_)
  rw [RingDensity.gap_column,on_group,dist_comm]

end
end Microstates.StageLift
