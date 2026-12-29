import Microstates.RotationCauchy

namespace Microstates.RotationComposition
open CStarAbsorption TraceDistance InverseRotation RotationCauchy
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => τ.positiveMap.toLinearMap

theorem conjugate {a : A} (ha : a ∈ unitary A) (x : A) :
    square L (a * x * star a) = square L x := by
  have h := ha.1
  rw [square,star_mul,star_star,star_mul,mul_assoc a,(faithful τ).trace a]
  simp only [mul_assoc,h,mul_one,show ∀ z : A, star a * (a*z) = z from
    fun z => by rw [← mul_assoc,h,one_mul],square]

theorem local_bound {a b : A} (ha : a ∈ unitary A) (hb : b ∈ unitary A) (x y z : A) :
    square L (z - (b*star a)*y*star (b*star a)) ≤
      2 * (square L (z - b*x*star b) + square L (y - a*x*star a)) := by
  let v := b*star a
  have hu : v ∈ unitary A := mul_mem hb (Unitary.star_mem ha)
  have eq : z - v*y*star v = (z - b*x*star b) - v*(y - a*x*star a)*star v := by
    have e : v*a = b := by rw [show v = b*star a from rfl,mul_assoc,ha.1,mul_one]
    rw [mul_sub,sub_mul,← mul_assoc v (a*x),← mul_assoc v a,e,
      mul_assoc (b*x),← star_mul,e,sub_sub_sub_cancel_right]
  change square L (z - v*y*star v) ≤ _
  rw [eq,← conjugate τ hu (y - a*x*star a),RotationCauchy.sq,RotationCauchy.sq,RotationCauchy.sq,map_sub]
  generalize J (z - b*x*star b) = p
  generalize J (v*(y - a*x*star a)*star v) = q
  nlinarith [norm_sub_le p q,norm_nonneg (p-q),sq_nonneg (‖p‖ - ‖q‖)]

variable {W : ℝ → StarSubalgebra ℂ A} {X Y Z U V : ℝ → A}
    {u : ℕ → ℝ} {n : ℕ} {t : ℝ}

theorem bound (hm : Monotone W) (hx : Adapted W X) (hy : Adapted W Y) (hz : Adapted W Z)
    (cx : Centered L W X) (cy : Centered L W Y) (cz : Centered L W Z)
    (hu : Adapted W U) (hv : Adapted W V)
    (un : ∀ s ≥ 0, U s ∈ unitary A) (vn : ∀ s ≥ 0, V s ∈ unitary A)
    (p : Partition u n t) :
    square L (Z t - Z 0 - step (fun s => V s * star (U s)) Y u n) ≤
      2 * (square L (Z t - Z 0 - step V X u n) + square L (Y t - Y 0 - step U X u n)) := by
  have ha : Adapted W (fun s => V s * star (U s)) :=
    fun s h => mul_mem (hv s h) (star_mem (hu s h))
  rw [square_error_sum (faithful τ) hm ha hy hz cy cz p,
    square_error_sum (faithful τ) hm hv hx hz cx cz p,
    square_error_sum (faithful τ) hm hu hx hy cx cy p,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => local_bound τ (un _ (p.nonneg i)) (vn _ (p.nonneg i))
    (increment X u i) (increment Y u i) (increment Z u i)

end
end Microstates.RotationComposition
