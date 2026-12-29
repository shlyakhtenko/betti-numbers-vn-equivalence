import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic.NoncommRing

/-! The small implementer for an automorphism formed from two absorption isomorphisms. -/
namespace CStarAbsorption
open scoped CStarAlgebra

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [CStarAlgebra B]

theorem transition_implements (φ ψ : A ≃⋆ₐ[ℂ] B) (ι : A → B) (u v : B)
    (hu : star u * u = 1) (x : A)
    (hψ : ψ x = u * ι x * star u) (hφ : φ x = v * ι x * star v) :
    let α := ψ.symm.trans φ
    α (ι x) = (star (α u) * v) * ι x * star (star (α u) * v) := by
  let α := ψ.symm.trans φ
  have hunit : star (α u) * α u = 1 := by
    simpa only [map_mul, map_star, map_one] using congrArg α hu
  have hcomp : α (ψ x) = φ x := by simp [α]
  change α (ι x) = _
  calc
    α (ι x) = star (α u) * α (ψ x) * α u := by
      rw [hψ, map_mul, map_mul, map_star]
      symm
      calc
        star (α u) * (α u * α (ι x) * star (α u)) * α u =
            (star (α u) * α u) * α (ι x) * (star (α u) * α u) := by noncomm_ring
        _ = α (ι x) := by rw [hunit, one_mul, mul_one]
    _ = star (α u) * (v * ι x * star v) * α u := by rw [hcomp, hφ]
    _ = (star (α u) * v) * ι x * star (star (α u) * v) := by
      simp only [star_mul, star_star]
      noncomm_ring

theorem transition_implementer_unitary (α : B ≃⋆ₐ[ℂ] B) {u v : B}
    (hu : u ∈ unitary B) (hv : v ∈ unitary B) :
    star (α u) * v ∈ unitary B := by
  have hau : α u ∈ unitary B := by
    obtain ⟨hl, hr⟩ := Unitary.mem_iff.mp hu
    apply Unitary.mem_iff.mpr
    constructor
    · simpa only [map_mul, map_star, map_one] using congrArg α hl
    · simpa only [map_mul, map_star, map_one] using congrArg α hr
  exact (unitary B).mul_mem (Unitary.star_mem hau) hv

theorem transition_implementer_norm (α : B ≃⋆ₐ[ℂ] B) {u v : B}
    (hu : u ∈ unitary B) :
    ‖star (α u) * v - 1‖ ≤ ‖v - 1‖ + ‖u - 1‖ := by
  have hau : star (α u) ∈ unitary B := by
    have h := transition_implementer_unitary α hu (show (1 : B) ∈ unitary B from (unitary B).one_mem)
    simpa only [mul_one] using h
  calc
    ‖star (α u) * v - 1‖ = ‖star (α u) * (v - 1) + (star (α u) - 1)‖ := by
      congr 1
      noncomm_ring
    _ ≤ ‖star (α u) * (v - 1)‖ + ‖star (α u) - 1‖ := norm_add_le _ _
    _ = ‖v - 1‖ + ‖u - 1‖ := by
      rw [CStarRing.norm_mem_unitary_mul _ hau]
      congr 1
      rw [← star_one, ← star_sub, norm_star, ← map_one α, ← map_sub,
        StarAlgEquiv.norm_map]
      simp only [map_one, star_one]

end CStarAbsorption
