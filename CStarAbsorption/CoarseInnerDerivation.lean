import CStarAbsorption.CoarseAdjoint
import CStarAbsorption.ConjugateVariable

/-! # Coarse inner derivations and their partial-trace conjugate variables -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

variable (A : Type*) [Ring A] [Algebra ℂ A]

noncomputable def coarseInnerDerivation (Q : CoarseTensor A) : CoarseDerivation A where
  toFun a := coarseLeft A a Q - coarseRight A Q a
  map_add' a b := by
    simp [coarseLeft, coarseRight, TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul]
    abel
  map_smul' c a := by
    simp only [coarseLeft, coarseRight, op_smul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, _root_.smul_mul_assoc, smul_sub, RingHom.id_apply]
  leibniz' a b := by
    simp [coarseLeft, coarseRight, mul_sub, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul]

theorem coarseInnerDerivation_apply (Q : CoarseTensor A) (a : A) :
    (coarseInnerDerivation A Q).toLinearMap a = coarseLeft A a Q - coarseRight A Q a := rfl

theorem coarseInnerDerivation_integral (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b) = τ (b*a)) (Q : CoarseTensor A) (b : A) :
    τ ((coarsePartialRight A τ Q - coarsePartialLeft A τ Q) * b) =
      coarseTrace A τ ((coarseInnerDerivation A Q).toLinearMap b) := by
  rw [coarseInnerDerivation_apply, map_sub, coarseTrace_left, coarseTrace_right,
    sub_mul, map_sub, htr (coarsePartialRight A τ Q) b]

variable [StarRing A] [StarModule ℂ A]

theorem coarseInnerDerivation_real (Q : CoarseTensor A) (hQ : coarseDagger A Q = -Q) :
    coarseDerivationIsReal A (coarseInnerDerivation A Q) := by
  intro a
  rw [coarseInnerDerivation_apply, coarseInnerDerivation_apply,
    map_sub, coarseDagger_left, coarseDagger_right, hQ]
  change (star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) * Q - (1 ⊗ₜ[ℂ] op (star a)) * Q =
    (1 ⊗ₜ[ℂ] op (star a)) * (-Q) - (star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) * (-Q)
  have hn (X : CoarseTensor A) : X * (-Q) = -(X * Q) := mul_neg X Q
  rw [hn, hn]
  abel

theorem coarseInner_conjugate_selfadjoint (τ : A →ₗ[ℂ] ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) (Q : CoarseTensor A)
    (hQ : coarseDagger A Q = -Q) :
    star (coarsePartialRight A τ Q - coarsePartialLeft A τ Q) =
      coarsePartialRight A τ Q - coarsePartialLeft A τ Q := by
  rw [star_sub, ← coarsePartialLeft_dagger A τ hτ,
    ← coarsePartialRight_dagger A τ hτ, hQ, map_neg, map_neg]
  abel

theorem coarseInnerDerivation_conjugate (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b) = τ (b*a)) (hτ : ∀ a, τ (star a) = star (τ a))
    (Q : CoarseTensor A) (hQ : coarseDagger A Q = -Q) :
    IsCoarseConjugateVariable A τ (coarseInnerDerivation A Q)
      (coarsePartialRight A τ Q - coarsePartialLeft A τ Q) :=
  ⟨coarseInner_conjugate_selfadjoint A τ hτ Q hQ,
    coarseInnerDerivation_integral A τ htr Q⟩

theorem coarseInnerDerivation_adjoint_one (τ : FaithfulTraceData A)
    (Q : CoarseTensor A) (hQ : coarseDagger A Q = -Q) :
    ∃ hdom : coarseHilbertRealization (traceHilbertInclusion τ) 1 ∈
      (traceCoarseOperator τ (coarseInnerDerivation A Q)).adjoint.domain,
      (traceCoarseOperator τ (coarseInnerDerivation A Q)).adjoint
        ⟨coarseHilbertRealization (traceHilbertInclusion τ) 1, hdom⟩ =
      traceHilbertInclusion τ
        (coarsePartialRight A τ.functional Q - coarsePartialLeft A τ.functional Q) := by
  apply (adjoint_one_iff_conjugateVariable τ (coarseInnerDerivation A Q)
    (coarseInnerDerivation_real A Q hQ) _).mpr
  exact coarseInnerDerivation_conjugate A τ.functional τ.tracial τ.star_preserving Q hQ

end CStarAbsorption
