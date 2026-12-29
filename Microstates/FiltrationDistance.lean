import Microstates.FiltrationAction
import Microstates.TraceDistance

namespace Microstates.FiltrationDistance
open CStarAbsorption TraceDistance
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : FaithfulTracialState A) {W B : StarSubalgebra ℂ A}
local notation "L" => τ.positiveMap.toLinearMap

theorem invariant (α : W ≃⋆ₐ[ℂ] W)
    (tr : ∀ x : W, τ.positiveMap (α x).val = τ.positiveMap x.val)
    (hin : B ≤ W) (stable : ∀ x : W, (α x).val ∈ B ↔ x.val ∈ B) (x : W) :
    distanceSq L B (α x).val = distanceSq L B x.val := by
  let liftB : B → W := fun b => ⟨b.val,hin b.property⟩
  let f : B → B := fun b => ⟨(α (liftB b)).val,(stable _).mpr b.property⟩
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨y,hy⟩ := α.surjective (liftB b)
    change α y = liftB b at hy
    have h : y.val ∈ B := (stable _).mp (by rw [hy]; exact b.property)
    exact ⟨⟨y.val,h⟩,Subtype.ext (congrArg (fun a : W => a.val) hy)⟩
  unfold distanceSq
  rw [← hs.iInf_comp (fun b : B => square L ((α x).val - b.val))]
  apply iInf_congr
  intro b
  have e := tr (star (x - liftB b) * (x - liftB b))
  rw [map_mul,map_star,map_sub] at e
  exact congrArg Complex.re e

end
end Microstates.FiltrationDistance
