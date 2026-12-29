import Microstates.StableMass
import Microstates.CornerPeeling

namespace Microstates.StableFrame
open StableAlgebra Stabilization StableMass
variable {G H : Type*} [Group G] [Group H]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

theorem image (e : Stable G ≃⋆ₐ[ℂ] Stable H) (t : Stable H)
    (hc : t ∈ Subalgebra.center ℂ (Stable H)) (hn : t ≠ 0) : t*e (base G) ≠ 0 := by
  have c : e.symm t ∈ Subalgebra.center ℂ (Stable G) := by
    apply Subalgebra.mem_center_iff.mpr
    intro b
    apply e.injective
    change e (b*e.symm t) = e (e.symm t*b)
    rw [map_mul,map_mul,e.apply_symm_apply]
    exact Subalgebra.mem_center_iff.mp hc _
  intro h
  apply full (e.symm t) c (by intro hz; exact hn (e.symm.injective (hz.trans (map_zero e.symm).symm)))
  apply e.injective
  change e (e.symm t * base G) = e 0
  rw [map_mul,e.apply_symm_apply,h,map_zero]

theorem frame (e : Stable G ≃⋆ₐ[ℂ] Stable H) (fd : FiniteDimensional ℂ (FCCenter.Z H)) :
    ∃ n : ℕ, ∃ v : Fin n → Stable H, (∀ i, v i*e (base G) = v i ∧ base H*v i = v i) ∧
      ∑ i, v i*star (v i) = base H := by
  letI : IsClosed ((ambient H).toStarSubalgebra : Set (Stabilization.Op H)) :=
    CStarAbsorption.vonNeumann_norm_isClosed (ambient H)
  have sp : star (e (base G)) = e (base G) := by rw [← map_star,adj]
  have ep : e (base G)*e (base G) = e (base G) := by rw [← map_mul,idem]
  exact CornerPeeling.frame (ambient H) (StableAlgebra.finite fd) (e (base G)) (base H)
    (StableMass.trace H) sp ep (adj H) (idem H) (fun t hc _ _ hn => image e t hc hn)

end Microstates.StableFrame
