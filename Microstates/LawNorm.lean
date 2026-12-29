import Microstates.PolynomialClip

namespace Microstates.LawNorm
open scoped ComplexOrder
open TracialAction PolynomialClip TraceClip Polynomial MicrostateProfile
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {x : A}
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ψ : B →ₚ[ℂ] ℂ} {y : B}

omit [StarOrderedRing A] [StarOrderedRing B] in
theorem eval_eq (hlaw : ∀ k : ℕ, ψ (y^k) = φ (x^k)) (p : Polynomial ℝ) :
    ψ (aeval y p) = φ (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← Complex.coe_smul c, map_smul, hlaw]

theorem residual (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (hlaw : ∀ k : ℕ, ψ (y^k) = φ (x^k)) (p : Polynomial ℝ) :
    ‖embed ψ (aeval y p - y)‖ = ‖embed φ (aeval x p - x)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,norm_sq,((selfadjoint hy p).sub hy).star_eq,((selfadjoint hx p).sub hx).star_eq]
  have h := eval_eq hlaw ((p - Polynomial.X)*(p - Polynomial.X))
  simp only [map_mul, map_sub, aeval_X] at h
  rw [h]

theorem le (hψ : ψ 1 = 1) (hφ : φ 1 = 1) (htr : ∀ a b, φ (a*b) = φ (b*a))
    (hf : Function.Injective (embed ψ)) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (hlaw : ∀ k : ℕ, ψ (y^k) = φ (x^k)) : ‖y‖ ≤ ‖x‖ := by
  have h : embed ψ (selfAdjointClip ‖x‖ y - y) = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro δ hd
    obtain ⟨p,hp⟩ := exists_good ‖x‖ (max ‖x‖ ‖y‖) (half_pos hd)
    have h₁ := (embed_norm_le φ hφ _).trans (near hp (half_pos hd).le hx (le_max_left _ _))
    have h₂ := (embed_norm_le ψ hψ _).trans (near hp (half_pos hd).le hy (le_max_right _ _))
    have h₃ := selfAdjointClip_traceL2_le φ htr ‖x‖ x x hx hx le_rfl
    rw [sub_self,map_zero,norm_zero] at h₃
    have h₄ := residual hx hy hlaw p
    have h₅ := norm_sub_norm_le (embed φ (aeval x p - x))
      (embed φ (selfAdjointClip ‖x‖ x - x))
    have h₇ := norm_sub_norm_le (embed ψ (selfAdjointClip ‖x‖ y - y))
      (embed ψ (aeval y p - y))
    rw [← map_sub, sub_sub_sub_cancel_right] at h₅
    rw [norm_sub_rev, ← map_sub, sub_sub_sub_cancel_right] at h₇
    linarith only [h₁,h₂,h₃,h₄,h₅,h₇]
  have he := sub_eq_zero.mp (hf (h.trans (map_zero (embed ψ)).symm))
  exact he ▸ selfAdjointClip_norm_le_radius ‖x‖ (norm_nonneg _) y

theorem tuple {n : ℕ} {X Y : Fin n → A}
    (hφ : φ 1 = 1) (htr : ∀ a b, φ (a*b) = φ (b*a))
    (hf : Function.Injective (embed φ)) (hx : ∀ j, IsSelfAdjoint (X j))
    (hy : ∀ j, IsSelfAdjoint (Y j))
    (hlaw : ∀ w, φ (word Y w) = φ (word X w)) (j : Fin n) : ‖Y j‖ = ‖X j‖ := by
  have hpow (k : ℕ) : φ ((Y j)^k) = φ ((X j)^k) := by
    simpa only [word,List.map_replicate,List.prod_replicate] using hlaw (List.replicate k j)
  exact le_antisymm (le hφ hφ htr hf (hx j) (hy j) hpow)
    (le hφ hφ htr hf (hy j) (hx j) (fun k => (hpow k).symm))

end
end Microstates.LawNorm
