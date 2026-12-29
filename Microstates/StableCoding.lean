import Microstates.FrameRange
import Microstates.CoordinateCorner

namespace Microstates.StableCoding
open StableAlgebra Stabilization MinimalTrace CornerChart
noncomputable section
variable {G H : Type*} [Group G] [Group H]
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

def coordinate (G : Type*) [Group G] : Chart (M G) (Stable G) (base G) where
  inc := CoordinateCorner.insertBlock
  read := CoordinateCorner.extract
  left := CoordinateCorner.left
  right := CoordinateCorner.right
  unit := rfl
  mul := CoordinateCorner.mul
  adj := CoordinateCorner.adj

theorem realization (e : Stable G ≃⋆ₐ[ℂ] Stable H) (fd : FiniteDimensional ℂ (FCCenter.Z H)) :
    ∃ (n : ℕ) (r : Matrix (Fin n) (Fin n) (M G)),
      Nonempty (Chart (M H) (Matrix (Fin n) (Fin n) (M G)) r) := by
  obtain ⟨n,v,hv,h⟩ := StableFrame.frame e fd
  exact ⟨n,_,⟨FrameRange.chart (transport (coordinate G) e) (coordinate H) v
    (fun i => (hv i).1) (fun i => (hv i).2) h⟩⟩

end
end Microstates.StableCoding
