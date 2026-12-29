import Complementation.Operator.RegularAdjoint

/-! # Continuous extraction of group coefficients from bounded operators -/

namespace Complementation

noncomputable def operatorCoefficient {G : Type*} [Group G] (h : G) :
    (GroupHilbert G →L[ℂ] GroupHilbert G) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : G => ℂ) 2 h).comp
    (ContinuousLinearMap.apply ℂ (GroupHilbert G) (groupDelta (1 : G)))

theorem operatorCoefficient_apply {G : Type*} [Group G] (h : G)
    (x : GroupHilbert G →L[ℂ] GroupHilbert G) :
    operatorCoefficient h x = x (groupDelta (1 : G)) h := rfl

theorem operatorCoefficient_regular {G : Type*} [Group G] [DecidableEq G] (h g : G) :
    operatorCoefficient h (leftRegularOperator g) = if h = g then 1 else 0 := by
  change (leftRegular g (groupDelta (1 : G))) h = _
  rw [leftRegular_delta, mul_one]
  simp [groupDelta_eq_single, lp.single_apply, Pi.single_apply]

end Complementation
