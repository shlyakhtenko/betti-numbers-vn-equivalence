import Microstates.WickCalculus
import CStarAbsorption.UnitaryCircleCalculus

namespace Microstates.WickHaar
open CStarAbsorption WickChain WickCalculus
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [Nontrivial A] {x : A}

theorem zero : (fourier 0 : C(UnitAddCircle, ℂ)) = 1 :=
  ContinuousMap.ext fun _ => fourier_zero

theorem add (n m : ℤ) :
    (fourier (n+m) : C(UnitAddCircle, ℂ)) = fourier n * fourier m :=
  ContinuousMap.ext fun _ => fourier_add

def characters (F : C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] A) : Multiplicative ℤ →* unitary A where
  toFun n := ⟨F (fourier n.toAdd), by
    apply Unitary.mem_iff.mpr
    rw [← map_star, ← circle_fourier_neg_star, ← map_mul, ← map_mul,
      ← add, ← add, neg_add_cancel, add_neg_cancel, zero, map_one]
    exact ⟨rfl,rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    change F (fourier 0) = 1
    rw [zero, map_one]
  map_mul' n m := by
    apply Subtype.ext
    change F (fourier (n.toAdd+m.toAdd)) = F (fourier n.toAdd) * F (fourier m.toAdd)
    rw [add, map_mul]

variable [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)

theorem haar (sa : IsSelfAdjoint x) (hw : Standard τ.positiveMap.toLinearMap x)
    (n : Multiplicative ℤ) (ne : n ≠ 1) :
    τ.positiveMap (characters (circle sa (WickNorm.bound τ sa hw)) n).val = 0 := by
  change τ.positiveMap (circle sa _ (fourier n.toAdd)) = 0
  rw [circleTrace τ sa _ hw, unitCircle_fourier_integral, if_neg]
  exact fun h => ne (congrArg Multiplicative.ofAdd h)

end
end Microstates.WickHaar
