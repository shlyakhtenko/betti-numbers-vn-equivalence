import Microstates.GroupWords

namespace Microstates.GroupRotation
open GroupWords RightAction ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) (u : G →* A)

theorem unit (x : φ.GNS) : rotate φ ht u 1 x = x := by
  rw [rotate,inv_one,map_one,GroupWords.one,map_one,one_apply]

theorem mul (a b : G) (x : φ.GNS) :
    rotate φ ht u a (rotate φ ht u b x) = rotate φ ht u (a*b) x := by
  rw [rotate,rotate,RightAction.commute,rotate,mul_inv_rev,map_mul u,map_mul u,
    map_mul,op_mul,mul_apply,mul_apply]

theorem dual (hu : ∀ g, star (u g) = u g⁻¹) (g : G) (x y : φ.GNS) :
    ⟪x,rotate φ ht u g y⟫_ℂ = ⟪rotate φ ht u g⁻¹ x,y⟫_ℂ := by
  rw [rotate,← adjoint_inner_left,← adjoint_inner_left,← star_eq_adjoint,
    ← star_eq_adjoint,star_op,← map_star φ.gnsStarAlgHom,hu,hu,RightAction.commute,rotate]

end
end Microstates.GroupRotation
