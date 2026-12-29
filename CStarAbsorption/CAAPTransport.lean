import CStarAbsorption.NormCAAP
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! Relative norm-CAAP, including its small implementer, is invariant under state-preserving
C*-isomorphisms. -/
namespace CStarAbsorption
open scoped CStarAlgebra
set_option maxHeartbeats 800000

variable {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]

theorem relativeNormCAAPWithImplementation_transport
    (e : B ≃⋆ₐ[ℂ] C) (τ : B → ℂ) (υ : C → ℂ)
    (hτ : ∀ x, υ (e x) = τ x) (A Q E : StarSubalgebra ℂ B)
    (h : RelativeNormCAAPWithImplementation τ A Q E) :
    RelativeNormCAAPWithImplementation υ (A.map (e : B →⋆ₐ[ℂ] C))
      (Q.map (e : B →⋆ₐ[ℂ] C)) (E.map (e : B →⋆ₐ[ℂ] C)) := by
  intro F hF hFA z η ε κ hη hε hκ
  have hFin : (e ⁻¹' F).Finite := Set.Finite.preimage e.injective.injOn hF
  have hA : e ⁻¹' F ⊆ A := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := StarSubalgebra.mem_map.mp (hFA hx)
    exact (e.injective heq) ▸ hy
  obtain ⟨α, U, ht, hq, hf, ⟨b, hb, hz⟩, hu, hu', hk, hi⟩ :=
    h (e ⁻¹' F) hFin hA (e.symm z) η ε κ hη hε hκ
  let β := (e.symm.trans α).trans e
  refine ⟨β, e U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change υ (e (α (e.symm x))) = υ x
    rw [hτ, ht, ← hτ, e.apply_symm_apply]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := StarSubalgebra.mem_map.mp hx
    change e (α (e.symm (e y))) = e y
    rw [e.symm_apply_apply, hq hy]
    rfl
  · intro x hx
    have hn := hf (e.symm x) (by simpa using hx)
    change ‖e (α (e.symm x)) - x‖ < η
    rw [← e.apply_symm_apply x, ← map_sub, StarAlgEquiv.norm_map]
    simpa only [e.symm_apply_apply] using hn
  · refine ⟨e b, StarSubalgebra.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    change ‖e (α (e.symm (e b))) - z‖ < ε
    rw [e.symm_apply_apply, ← e.apply_symm_apply z, ← map_sub, StarAlgEquiv.norm_map]
    exact hz
  · simpa only [map_mul, map_star, map_one] using congrArg e hu
  · simpa only [map_mul, map_star, map_one] using congrArg e hu'
  · rw [← map_one e, ← map_sub, StarAlgEquiv.norm_map]
    exact hk
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := StarSubalgebra.mem_map.mp hx
    change e (α (e.symm (e y))) = e U * e y * star (e U)
    rw [e.symm_apply_apply, hi hy, map_mul, map_mul, map_star]

end CStarAbsorption
