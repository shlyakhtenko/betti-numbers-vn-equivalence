import Microstates.NoiseMotion

namespace Microstates.InverseVelocity
open Complementation FreeComplements TracialAction RightAction Reducing DiagonalNoise DiagonalOrbit
open scoped ComplexOrder
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

def vector (g : G) : W := WithLp.toLp 2 (fun j => hilbertPermutation (Equiv.inv G) (c j g))

theorem inverse (hc : ∀ j, IsRegularCocycle (c j)) (g : G) :
    vector c g⁻¹ = -diag (rightRegularOperator g⁻¹) (vector c g) := by
  ext j h
  change c j g⁻¹ h⁻¹ = -(rightRegular g⁻¹ (vector c g j) h)
  rw [rightRegular_apply]
  change c j g⁻¹ h⁻¹ = -c j g (h*g⁻¹)⁻¹
  simpa only [mul_inv_rev,inv_inv,inv_mul_cancel_left] using
    (Regular.inverse_and_distance (hc j) g (h*g⁻¹)⁻¹).1

variable (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a))
  (u : G →* A) (S : Fin m → A) (L : PiLp 2 (fun _ : Fin m => GroupHilbert G) →ₗᵢ[ℂ] φ.GNS)
  (hL : ∀ i, L (basic i) = orbit φ u S i)

def velocity (g : G) : φ.GNS := Complex.I • RightAction.op φ ht (u g) (L (vector c g))

include hL in
theorem adjoint (hc : ∀ j, IsRegularCocycle (c j)) (g : G) :
    velocity c φ ht u L g⁻¹ =
      (-Complex.I) • φ.gnsStarAlgHom (u g⁻¹) (L (vector c g)) := by
  have e : RightAction.op φ ht (u g⁻¹) * RightAction.op φ ht (u g) = 1 := by
    rw [← op_mul,← map_mul,mul_inv_cancel,map_one]
    apply ContinuousLinearMap.ext
    refine RightAction.induction φ ?_ ?_
    · exact isClosed_eq (RightAction.op φ ht 1).continuous continuous_id
    · intro a
      rw [op_embed,mul_one]
      rfl
  rw [velocity,inverse c hc, map_neg, equivariant φ ht u S L hL, act,
    ContinuousLinearMap.comp_apply, map_neg, ← ContinuousLinearMap.mul_apply,e,
    ContinuousLinearMap.one_apply,neg_smul,smul_neg]

end
end Microstates.InverseVelocity
