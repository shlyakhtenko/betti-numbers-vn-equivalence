import Microstates.TraceUnitary
import Complementation.Operator.RegularTrace
import Complementation.Operator.TraceCoefficients
import CStarAbsorption.VonNeumannMonotoneLimits

namespace Microstates.CanonicalTrace
open CStarAbsorption Complementation Filter
open scoped Topology ComplexOrder Classical
noncomputable section
variable (G : Type*) [Group G]
local notation "V" => groupVonNeumannAlgebra G
local instance : IsClosed ((groupVonNeumannAlgebra G).toStarSubalgebra : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) :=
  vonNeumann_norm_isClosed V
local instance : StarOrderedRing (groupVonNeumannAlgebra G).toStarSubalgebra := vonNeumannStarOrderedRing V

def state : FaithfulTracialState (groupVonNeumannAlgebra G).toStarSubalgebra where
  positiveMap := {
    toFun := fun x => groupVectorFunctional x.val
    map_add' := fun x y => groupVectorFunctional_add x.val y.val
    map_smul' := fun c x => groupVectorFunctional_smul c x.val
    monotone' := by
      intro x y h
      have ht := ((ContinuousLinearMap.le_def x.val y.val).mp h).inner_nonneg_right
        (groupDelta (1 : G))
      simpa only [groupVectorFunctional,ContinuousLinearMap.sub_apply,inner_sub_right,sub_nonneg] using ht }
  normalized := groupVectorFunctional_one G
  faithful := fun x hx => Subtype.ext ((groupVectorFunctional_square_eq_zero_iff x.property).mp hx)
  tracial := fun x y => groupVectorFunctional_tracial x.property y.property

theorem normal (T : ℕ → (groupVonNeumannAlgebra G).toStarSubalgebra) (S : (groupVonNeumannAlgebra G).toStarSubalgebra) (hp : ∀ n, 0 ≤ T n) (hm : Monotone T)
    (hs : IsLUB (Set.range T) S) :
    Tendsto (fun n => (state G).positiveMap (T n)) atTop (𝓝 ((state G).positiveMap S)) := by
  exact tendsto_const_nhds.inner (vonNeumann_positive_tendsto_isLUB V T S hp hm hs (groupDelta (1 : G)))

def regular : G →* unitary (groupVonNeumannAlgebra G).toStarSubalgebra where
  toFun g := ⟨⟨leftRegularOperator g,leftRegularOperator_mem_groupVonNeumann g⟩,
    Subtype.ext (leftRegularOperator_unitary g).1,Subtype.ext (leftRegularOperator_unitary g).2⟩
  map_one' := Subtype.ext (Subtype.ext leftRegularOperator_one)
  map_mul' g h := Subtype.ext (Subtype.ext (leftRegularOperator_mul g h))

theorem character (g : G) :
    (state G).positiveMap (regular G g).val = if g = 1 then 1 else 0 := by
  by_cases h : g = 1
  · rw [h,map_one,if_pos rfl]
    exact (state G).normalized
  rw [if_neg h]
  exact groupVectorFunctional_regular_of_ne h

end
end Microstates.CanonicalTrace
