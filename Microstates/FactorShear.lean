import Microstates.NielsenShear
import Microstates.RegularAutomorphism

namespace Microstates.FactorShear
open CanonicalTrace NielsenShear CStarAbsorption Complementation Monoid.Coprod
noncomputable section
variable {G : Type*} [Group G]
local notation "L" => groupVonNeumannAlgebra (Joint G)

def unit (g : Joint G) : (L).toStarSubalgebra := (regular (Joint G) g).val

theorem unit_mul (x y : Joint G) : unit (x*y) = unit x * unit y :=
  congrArg Subtype.val (map_mul (regular (Joint G)) x y)

set_option maxHeartbeats 800000 in
theorem shear_map (j : Fin 3) (w : G) :
    ∃ θ : (L).toStarSubalgebra ≃⋆ₐ[ℂ] (L).toStarSubalgebra,
      (∀ x, groupVectorFunctional (θ x).val = groupVectorFunctional x.val) ∧
      (∀ g : G, θ (unit (inl g)) = unit (inl g)) ∧
      (∀ i, i ≠ j → θ (unit (fresh i)) = unit (fresh i)) ∧
      θ (unit (fresh j)) = unit (fresh j) * unit (inl w⁻¹) := by
  obtain ⟨θ,ht,h⟩ := RegularAutomorphism.lift (shear j w)
  have a (g : Joint G) : θ (unit g) = unit (shift j w⁻¹ g) := h g
  refine ⟨θ,ht,fun g => a (inl g),?_,?_⟩
  · intro i ne
    rw [a,letter,if_neg ne]
  · rw [a,letter,if_pos rfl,unit_mul]

end
end Microstates.FactorShear
