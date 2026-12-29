import CStarAbsorption.VectorAAPStep
import CStarAbsorption.CAAPTransition

/-! L2 transition estimates for the converse AAP direction. -/
namespace CStarAbsorption
variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Ring A] [StarRing A] [Algebra ℂ A]

theorem vectorTransition_sub_norm (M : VonNeumannAlgebra H) (Ω : H)
    (φ ψ : A ≃⋆ₐ[ℂ] M.toStarSubalgebra) (ι : A → M.toStarSubalgebra)
    (hφ : ∀ a, inner ℂ Ω ((φ a).val Ω) = inner ℂ Ω ((ι a).val Ω))
    (hψ : ∀ a, inner ℂ Ω ((ψ a).val Ω) = inner ℂ Ω ((ι a).val Ω))
    (x : M.toStarSubalgebra) (a : A) :
    ‖(((ψ.symm.trans φ) x).val - (φ a).val) Ω‖ = ‖(x.val - (ψ a).val) Ω‖ := by
  letI := vonNeumann_norm_isClosed M
  have ht := caapTransition_trace φ ψ ι (fun b => inner ℂ Ω (b.val Ω)) hφ hψ
  have hn := vectorStateEquiv_norm M.toStarSubalgebra Ω (ψ.symm.trans φ) ht (x - ψ a)
  simpa only [map_sub, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply] using hn

theorem vectorTransition_displacement (M : VonNeumannAlgebra H) (Ω : H)
    (φ ψ : A ≃⋆ₐ[ℂ] M.toStarSubalgebra) (ι : A → M.toStarSubalgebra)
    (hφ : ∀ a, inner ℂ Ω ((φ a).val Ω) = inner ℂ Ω ((ι a).val Ω))
    (hψ : ∀ a, inner ℂ Ω ((ψ a).val Ω) = inner ℂ Ω ((ι a).val Ω))
    (a : A) {δ ε : ℝ}
    (hψm : ‖((ψ a).val - (ι a).val) Ω‖ < δ)
    (hφm : ‖((φ a).val - (ι a).val) Ω‖ < ε) :
    ‖(((ψ.symm.trans φ) (ι a)).val - (ι a).val) Ω‖ < δ + ε := by
  have he := vectorTransition_sub_norm M Ω φ ψ ι hφ hψ (ι a) a
  simp only [ContinuousLinearMap.sub_apply] at he hψm hφm ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((φ a).val Ω) _).trans_lt
    (add_lt_add ((he.trans (norm_sub_rev _ _)).trans_lt hψm) hφm)

theorem vectorTransition_target_norm (M : VonNeumannAlgebra H) (Ω : H)
    (φ ψ : A ≃⋆ₐ[ℂ] M.toStarSubalgebra) (ι : A → M.toStarSubalgebra)
    (hφ : ∀ a, inner ℂ Ω ((φ a).val Ω) = inner ℂ Ω ((ι a).val Ω))
    (hψ : ∀ a, inner ℂ Ω ((ψ a).val Ω) = inner ℂ Ω ((ι a).val Ω))
    (z : M.toStarSubalgebra) :
    ‖(((ψ.symm.trans φ) (ι (φ.symm z))).val - z.val) Ω‖ =
      ‖((ψ (φ.symm z)).val - (ι (φ.symm z)).val) Ω‖ := by
  have he := vectorTransition_sub_norm M Ω φ ψ ι hφ hψ (ι (φ.symm z)) (φ.symm z)
  rw [φ.apply_symm_apply] at he
  simp only [ContinuousLinearMap.sub_apply] at he ⊢
  exact he.trans (norm_sub_rev _ _)

end CStarAbsorption
