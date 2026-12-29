import Microstates.CutTrace

/-! The overlap trace formula (2.6) in the covariant field representation.
The identity group coordinate is enough to evaluate the canonical weight
against an operator which is constant on the base. -/
namespace Microstates.CutOverlap

open Complementation MeasureTheory DiagonalCut CutNorm CutTrace RangeTrace
noncomputable section
variable {G Ω : Type*} [Group G] [MeasurableSpace Ω]
  (a : CutAction.Data G Ω) (F : Type*) [Fintype F]

theorem translates (ω : Ω) (g : G) :
    diagMap F (leftRegularOperator g) * diag a F ω * diagMap F (leftRegularOperator g⁻¹) =
      translate a F ω g := conjugate_left _ _ _

omit [Fintype F] in
theorem commute_translates (ω : Ω) (g h : G) :
    Commute (translate a F ω g) (translate a F ω h) :=
  DiagonalCut.commute _ _ _

def p (ω : Ω) := mask {k | ω ∈ a.S k}

theorem conjugate (ω : Ω) (g : G) (y : GroupHilbert G) :
    (leftRegularOperator g * p a ω * leftRegularOperator g⁻¹) y =
      mask {k | ω ∈ a.S (g⁻¹ * k)} y := by
  apply lp.ext
  funext k
  change leftRegular g (p a ω (leftRegular g⁻¹ y)) k = _
  by_cases h : ω ∈ a.S (g⁻¹ * k) <;> simp [leftRegular_apply, p, mask_apply, h]

theorem overlap (A : GroupHilbert G →L[ℂ] GroupHilbert G) (g : G) :
    (∫ ω, groupVectorFunctional (A * p a ω *
      (leftRegularOperator g * p a ω * leftRegularOperator g⁻¹)) ∂a.μ) =
    a.q g • groupVectorFunctional A := by
  have he (ω : Ω) : groupVectorFunctional (A * p a ω *
      (leftRegularOperator g * p a ω * leftRegularOperator g⁻¹)) =
      (a.S g⁻¹ ∩ a.S 1).indicator (fun _ => groupVectorFunctional A) ω := by
    simp only [groupVectorFunctional, groupDelta_inner]
    change A (p a ω ((leftRegularOperator g * p a ω * leftRegularOperator g⁻¹)
      (groupDelta 1))) 1 = _
    rw [conjugate, mask_delta, p]
    by_cases hg : ω ∈ a.S g⁻¹ <;> by_cases h : ω ∈ a.S 1 <;> simp [hg, h, mask_delta] <;> rfl
  simp_rw [he]
  rw [integral_indicator_const _ ((a.meas g⁻¹).inter (a.meas 1)), ← a.inv g]
  rfl

end
end Microstates.CutOverlap
