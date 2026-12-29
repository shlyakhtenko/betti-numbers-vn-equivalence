import Microstates.FiltrationDistance
import Microstates.QuotientDistance

namespace Microstates.ActionQuotient
open CStarAbsorption TraceDistance
open scoped ComplexOrder
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {W B : StarSubalgebra ℂ A}

theorem law (α : G → W ≃⋆ₐ[ℂ] W) (V : G → W)
    (tr : ∀ g x, τ.positiveMap (α g x).val = τ.positiveMap x.val)
    (hin : B ≤ W) (stable : ∀ g x, (α g x).val ∈ B ↔ x.val ∈ B)
    (hu : ∀ g, V g ∈ unitary W) (hv : ∀ g h, V (g*h) = V g * α g (V h)) :
    QuotientDistance.Law τ.positiveMap.toLinearMap B (fun g => (V g).val) := by
  intro g h
  have he : star (V g) * V h = α g (V (g⁻¹*h)) := by
    have e := hv g (g⁻¹*h)
    rw [mul_inv_cancel_left] at e
    exact (congrArg (star (V g) * ·) e).trans
      (by rw [← mul_assoc, (Unitary.mem_iff.mp (hu g)).1, one_mul])
  change distanceSq _ B (star (V g) * V h).val = _
  rw [he]
  exact FiltrationDistance.invariant τ (α g) (tr g) hin (stable g) _

end
end Microstates.ActionQuotient
