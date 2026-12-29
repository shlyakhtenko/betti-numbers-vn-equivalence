import Microstates.StableCoding

namespace Microstates.StablePair
open StableAlgebra Stabilization
variable {G H : Type*} [Group G] [Group H]
set_option maxHeartbeats 1800000

theorem opposite (e : Stable G ≃⋆ₐ[ℂ] Stable H) (fd : FiniteDimensional ℂ (FCCenter.Z G)) :
    ∃ n : ℕ, ∃ v : Fin n → Stable H, (∀ i, v i*base H = v i) ∧
      (∀ i, e (base G)*v i = v i) ∧ ∑ i, v i*star (v i) = e (base G) := by
  obtain ⟨n,w,hw,h⟩ := StableFrame.frame e.symm fd
  refine ⟨n,fun i => e (w i),?_,?_,?_⟩
  · intro i
    simpa only [map_mul,e.apply_symm_apply] using congrArg e (hw i).1
  · intro i
    rw [← map_mul,(hw i).2]
  · simpa only [map_sum,map_mul,map_star] using congrArg e h

end Microstates.StablePair
