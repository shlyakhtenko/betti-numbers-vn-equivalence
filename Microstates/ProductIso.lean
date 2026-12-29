import Microstates.ProductTotal
import Microstates.AmalgamIso

namespace Microstates.ProductIso
open CStarAbsorption Complementation StageIdentification CanonicalTrace ProductCopy StageDensity
open scoped ComplexOrder
noncomputable section
variable {D B F K : Type} [Group D] [Group B] [Group F] [Group K]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 4200000

theorem amplify (D : Type) [Group D] (f : B →* F) (k : B →* K)
    (e : Iso K F) (fix : ∀ b, e.e (regular K (k b)).val = (regular F (f b)).val) :
    ∃ p : Iso (D × K) (D × F),
      (∀ d b, p.e (regular (D × K) (d,k b)).val = (regular (D × F) (d,f b)).val) ∧
      ∀ x y, ThreeSteps.gap (state (D × F)) (p.e (regular (D × K) (1,x)).val)
        (regular (D × F) (1,y)).val = dist (column (e.e (regular K x).val)) (groupDelta y) := by
  let v := regular (D × F)
  let τ := state (D × F)
  obtain ⟨u,agree,tr,fw,bw,gap⟩ := AmalgamMove.move (MonoidHom.inr D F)
    (fun _ _ h => congrArg Prod.snd h) f k e fix
  have hc := ProductCopy.commute τ v u fw
  have ht := ProductCopy.trace τ v u hc fw
    (fun _ h => groupVectorFunctional_regular_of_ne h) tr
  have span := ProductTotal.total τ v u hc (RegularBase.total _) bw
  obtain ⟨p,hp⟩ := AmalgamIso.identify _ ht span
  refine ⟨p,?_,?_⟩
  · intro d b
    rw [hp]
    change (v (d,1) * u (k b)).val = (v (d,f b)).val
    have a : u (k b) = v (1,f b) := (agree b).symm
    rw [a,← map_mul]
    simp
  · intro x y
    have a : product v u hc (1,x) = u x := by
      change v 1 * u x = _
      rw [map_one,one_mul]
    exact (congrArg (fun z => ThreeSteps.gap τ z (v (1,y)).val)
      ((hp (1,x)).trans (congrArg Subtype.val a))).trans (gap x y)

end
end Microstates.ProductIso
