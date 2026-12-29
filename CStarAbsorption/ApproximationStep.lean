import CStarAbsorption.NormCAAP
import CStarAbsorption.UnitarySubdivision
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # A protected step in the norm-CAAP intertwining construction -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B]

/-- Correct on the domain side, preserving all previously chosen witnesses in `F`. -/
theorem relativeNormCAAP_step (τ : B → ℂ) (A Q : StarSubalgebra ℂ B)
    (h : RelativeNormCAAP τ A Q) (α : B ≃⋆ₐ[ℂ] B)
    (htrace : ∀ b, τ (α b) = τ b) (hfix : Set.EqOn α id Q)
    (F : Set B) (hF : F.Finite) (hFA : F ⊆ A)
    (z : B) (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ γ : B ≃⋆ₐ[ℂ] B, (∀ b, τ (γ b) = τ b) ∧ Set.EqOn γ id Q ∧
      (∀ a ∈ F, ‖γ a - α a‖ < η) ∧ ∃ b ∈ A, ‖γ b - z‖ < ε := by
  obtain ⟨β, hβtrace, hβfix, hβmove, b, hb, happrox⟩ :=
    h F hF hFA (α.symm z) η ε hη hε
  refine ⟨β.trans α, (fun b => (htrace (β b)).trans (hβtrace b)),
    (fun b hb => by change α (β b) = b; rw [hβfix hb]; exact hfix hb), ?_, b, hb, ?_⟩
  · intro a ha
    simpa only [StarAlgEquiv.trans_apply, ← map_sub, StarAlgEquiv.norm_map] using hβmove a ha
  · simpa only [← StarAlgEquiv.norm_map α (β b - α.symm z), map_sub,
      StarAlgEquiv.apply_symm_apply] using happrox

/-- The implementer must be updated as `α V * U` in a domain-side correction. -/
theorem relativeNormCAAPWithImplementation_step (τ : B → ℂ)
    (A Q E : StarSubalgebra ℂ B) (h : RelativeNormCAAPWithImplementation τ A Q E)
    (α : B ≃⋆ₐ[ℂ] B) (U : B) (hUl : star U * U = 1) (hUr : U * star U = 1)
    (htrace : ∀ b, τ (α b) = τ b) (hfix : Set.EqOn α id Q)
    (himpl : Set.EqOn α (fun b => U * b * star U) E)
    (F : Set B) (hF : F.Finite) (hFA : F ⊆ A)
    (z : B) (η ε κ : ℝ) (hη : 0 < η) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ γ : B ≃⋆ₐ[ℂ] B, ∃ W : B,
      (∀ b, τ (γ b) = τ b) ∧ Set.EqOn γ id Q ∧
      (∀ a ∈ F, ‖γ a - α a‖ < η) ∧ (∃ b ∈ A, ‖γ b - z‖ < ε) ∧
      star W * W = 1 ∧ W * star W = 1 ∧ ‖W - U‖ < κ ∧
      Set.EqOn γ (fun b => W * b * star W) E := by
  obtain ⟨β, V, hβtrace, hβfix, hβmove, ⟨b, hb, happrox⟩, hVl, hVr, hV, hi⟩ :=
    h F hF hFA (α.symm z) η ε κ hη hε hκ
  refine ⟨β.trans α, α V * U,
    (fun b => (htrace (β b)).trans (hβtrace b)),
    (fun b hb => by change α (β b) = b; rw [hβfix hb]; exact hfix hb),
    ?_, ⟨b, hb, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simpa only [StarAlgEquiv.trans_apply, ← map_sub, StarAlgEquiv.norm_map] using hβmove a ha
  · simpa only [← StarAlgEquiv.norm_map α (β b - α.symm z), map_sub,
      StarAlgEquiv.apply_symm_apply] using happrox
  · rw [star_mul, mul_assoc, ← mul_assoc (star (α V)),
      ← map_star, ← map_mul, hVl, map_one, one_mul, hUl]
  · rw [star_mul, mul_assoc, ← mul_assoc U, hUr, one_mul, ← map_star,
      ← map_mul, hVr, map_one]
  · have he : α V * U - U = (α V - 1) * U := by noncomm_ring
    rw [he, CStarRing.norm_mul_mem_unitary _ (show U ∈ unitary B from ⟨hUl, hUr⟩),
      ← map_one α, ← map_sub, StarAlgEquiv.norm_map]
    exact hV
  · intro a ha
    change α (β a) = _
    rw [hi ha, map_mul, map_mul, map_star, himpl ha, star_mul]
    simp only [mul_assoc]

end CStarAbsorption
