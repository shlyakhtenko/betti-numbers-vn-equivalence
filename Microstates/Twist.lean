import Microstates.UnitaryPath

namespace Microstates.Twist
open TracialAction RightAction
open scoped ComplexOrder
noncomputable section
variable {A G : Type} [Group G] [CStarAlgebra A] (u : G →* A)
    (inv : ∀ g, star (u g) = u g⁻¹) (V : G → A)

def Law := (∀ g, V g ∈ unitary A) ∧
  ∀ g h, V (g*h) * u g = V g * u g * V h

theorem one (h : Law u V) : V 1 = 1 := by
  have e := h.2 1 1
  rw [one_mul,map_one,mul_one] at e
  have e' := congrArg (fun x => star (V 1) * x) e
  dsimp only at e'
  rw [← mul_assoc,(h.1 1).1,one_mul] at e'
  exact e'.symm

def rep (h : Law u V) : G →* A where
  toFun g := V g * u g
  map_one' := by rw [one u V h,map_one,one_mul]
  map_mul' g k := by rw [map_mul,← mul_assoc,h.2,mul_assoc]

include inv in
theorem adjoint (h : Law u V) (g : G) : star (rep u V h g) = rep u V h g⁻¹ := by
  have e : star (rep u V h g) * rep u V h g = 1 := by
    change star (V g * u g) * (V g * u g) = 1
    rw [star_mul,inv,mul_assoc,← mul_assoc (star (V g)),(h.1 g).1,one_mul,
      ← map_mul,inv_mul_cancel,map_one]
  calc
    _ = star (rep u V h g) * (rep u V h g * rep u V h g⁻¹) := by
      rw [← map_mul,mul_inv_cancel,map_one,mul_one]
    _ = _ := by rw [← mul_assoc,e,one_mul]

variable [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a))

include inv in
theorem isometry (g : G) (x : φ.GNS) : ‖op φ ht (u g) x‖ = ‖x‖ := by
  revert x
  refine RightAction.induction φ (isClosed_eq (op φ ht (u g)).continuous.norm continuous_norm) ?_
  intro a
  change ‖op φ ht (u g) (embed φ a)‖ = _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [op_embed,norm_sq,norm_sq,star_mul,inv,ht,← mul_assoc, mul_assoc a,
    ← map_mul,mul_inv_cancel,map_one,mul_one,ht a]

include inv in
theorem error (g : G) (x : φ.GNS) (ε : ℝ) :
    ‖embed φ (V g * u g) - embed φ (u g) - ε • (Complex.I • op φ ht (u g) x)‖ =
      ‖embed φ (V g) - embed φ 1 - ε • (Complex.I • x)‖ := by
  rw [← isometry u inv φ ht g (embed φ (V g) - embed φ 1 - ε • (Complex.I • x)),
    map_sub,map_sub,op_embed,op_embed,one_mul]
  simp only [← Complex.coe_smul,map_smul]

end
end Microstates.Twist
