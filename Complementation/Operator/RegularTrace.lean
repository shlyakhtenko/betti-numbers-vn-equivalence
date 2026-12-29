import Complementation.Operator.VectorFunctional
import Complementation.Operator.CoefficientMap

/-! # The character moments of the actual group trace -/

namespace Complementation

theorem groupVectorFunctional_regular {G : Type*} [Group G] [DecidableEq G] (g : G) :
    groupVectorFunctional (leftRegularOperator g) = if g = 1 then 1 else 0 := by
  simpa only [groupVectorFunctional, groupDelta_inner, operatorCoefficient_apply, eq_comm] using
    operatorCoefficient_regular (1 : G) g

theorem groupVectorFunctional_regular_of_ne {G : Type*} [Group G] {g : G} (hg : g ≠ 1) :
    groupVectorFunctional (leftRegularOperator g) = 0 := by
  classical
  simp only [groupVectorFunctional_regular, if_neg hg]

end Complementation
