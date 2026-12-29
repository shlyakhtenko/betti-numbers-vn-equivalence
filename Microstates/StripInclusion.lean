import Microstates.StripSemifinite
import Microstates.FibreSpatial
import Complementation.Operator.VectorFunctional

namespace Microstates.StripInclusion
open MeasureTheory CutAction StripRegular StripMirror StripAlgebra StripCrossed
  Complementation FibreSpatial ContinuousLinearMap
open scoped InnerProductSpace Classical
noncomputable section
variable {Ω G I : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω)
  (e : Lp ℂ 2 a.μ ≃ₗᵢ[ℂ] GroupHilbert I)
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
local notation "B" => (GroupHilbert G →L[ℂ] GroupHilbert G)
set_option maxHeartbeats 800000

theorem shift (g : G) : amplify G e (leftRegularOperator g) = left a g := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  apply e.injective
  apply lp.ext
  funext i
  rw [FibreSpatial.coord]
  rfl

theorem belongs {T : B} (ht : T ∈ groupVonNeumannAlgebra G) :
    amplify G e T ∈ algebra a := by
  apply (mem a).mpr
  intro R hR
  let f := (arrange G e).symm.conjStarAlgEquiv
  have h (g : G) : Amplification.amplify I (leftRegularOperator g) * f.symm R =
      f.symm R * Amplification.amplify I (leftRegularOperator g) := by
    have fc : f.toRingEquiv (f.symm R) = R := f.apply_symm_apply R
    apply f.injective
    rw [map_mul,map_mul,fc]
    change amplify G e (leftRegularOperator g) * R = R * amplify G e (leftRegularOperator g)
    rw [shift]
    exact hR _ (StarAlgebra.subset_adjoin ℂ (generators a) (Or.inl ⟨g,rfl⟩))
  have eq := congrArg f (Amplification.commute ht h)
  rw [map_mul,map_mul,f.apply_symm_apply] at eq
  exact eq.symm

theorem injective [Nonempty I] : Function.Injective (amplify G e) :=
  (arrange G e).symm.conjStarAlgEquiv.injective.comp (Amplification.injective (I := I))

theorem coefficient (T : B) (x y : Lp ℂ 2 a.μ) :
    ⟪vac a x,amplify G e T (vac a y)⟫_ℂ = groupVectorFunctional T * ⟪x,y⟫_ℂ := by
  rw [vac,lp.inner_single_left,vac,entry,inner_smul_right,groupVectorFunctional,groupDelta_inner]

end
end Microstates.StripInclusion
