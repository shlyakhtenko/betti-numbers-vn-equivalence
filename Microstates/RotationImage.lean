import Microstates.RotationChain
import Microstates.TraceGraphLimit

namespace Microstates.RotationImage
open CStarAbsorption RotationChain TraceGraph
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {S : StarSubalgebra ℂ A} {f : S →⋆ₐ[ℂ] A}
    {X Y U V : ℝ → A} {t : ℝ} {x y : A}

theorem transport (tr : ∀ a : S, τ.positiveMap (f a) = τ.positiveMap a.val)
    (ht : 0 < t) (hx : x ∈ S)
    (hu : ∀ r ≥ 0, r ≤ t → Maps f (U r) (V r))
    (hs : ∀ r ≥ 0, r ≤ t → Maps f (X r) (Y r))
    (a : Limit τ U X t x) (b : Limit τ V Y t y) : Maps f x y := by
  refine TraceGraphLimit.pass (a := sum U X t) (b := sum V Y t) tr ?_ hx a b
  intro n
  have p := MeshSample.partition ht n
  unfold sum InverseRotation.step
  refine TraceGraphLimit.sum _ ?_
  intro j hj
  have hk := Finset.mem_range.mp hj
  have h := (hu _ (p.nonneg j) (p.le_end hk.le)).adj
  exact (h.mul ((hs _ (p.nonneg (j+1)) (p.le_end hk)).sub
    (hs _ (p.nonneg j) (p.le_end hk.le)))).mul h.adj

end
end Microstates.RotationImage
