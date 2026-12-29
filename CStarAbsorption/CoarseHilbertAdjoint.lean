import CStarAbsorption.CoarseAdjoint
import CStarAbsorption.DenseCoreOperator

/-! # Passage from the algebraic coarse adjoint to Hilbert-space operators -/
namespace CStarAbsorption

variable {A H K : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

noncomputable def coarseHilbertOperator (δ : CoarseDerivation A)
    (i : A →ₗ[ℂ] H) (hi : Function.Injective i) (j : CoarseTensor A →ₗ[ℂ] K) :
    H →ₗ.[ℂ] K := coreOperator i hi (j.comp δ.toLinearMap)

noncomputable def coarseHilbertAdjointCore (τ : A →ₗ[ℂ] ℂ) (δ : CoarseDerivation A) (ξ : A)
    (i : A →ₗ[ℂ] H) (j : CoarseTensor A →ₗ[ℂ] K) (hj : Function.Injective j) :
    K →ₗ.[ℂ] H := coreOperator j hj (i.comp (coarseAdjointMap A τ δ ξ))

theorem coarseHilbert_formalAdjoint (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (hstar : ∀ a, τ (star a) = star (τ a))
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ)
    (i : A →ₗ[ℂ] H) (hi : Function.Injective i)
    (j : CoarseTensor A →ₗ[ℂ] K) (hj : Function.Injective j)
    (hH : ∀ a b, inner ℂ (i a) (i b) = τ (star a * b))
    (hK : ∀ U V, inner ℂ (j U) (j V) = coarsePair A τ U V) :
    (coarseHilbertAdjointCore τ δ ξ i j hj).IsFormalAdjoint
      (coarseHilbertOperator δ i hi j) := by
  apply coreOperator_formalAdjoint
  intro U z
  simp only [LinearMap.comp_apply, hH, hK]
  exact (coarseAdjoint_identity A τ htr hstar δ hδ ξ hξ U z).symm

theorem coarseHilbert_adjointCore_le [CompleteSpace H] (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (hstar : ∀ a, τ (star a) = star (τ a))
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ)
    (i : A →ₗ[ℂ] H) (hi : Function.Injective i)
    (j : CoarseTensor A →ₗ[ℂ] K) (hj : Function.Injective j)
    (hH : ∀ a b, inner ℂ (i a) (i b) = τ (star a * b))
    (hK : ∀ U V, inner ℂ (j U) (j V) = coarsePair A τ U V) (hdense : DenseRange i) :
    coarseHilbertAdjointCore τ δ ξ i j hj ≤ (coarseHilbertOperator δ i hi j).adjoint := by
  exact (coarseHilbert_formalAdjoint τ htr hstar δ hδ ξ hξ i hi j hj hH hK).symm.le_adjoint
    (coreOperator_dense_domain i hi (j.comp δ.toLinearMap) hdense)

theorem coarseHilbert_closable [CompleteSpace K] (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (hstar : ∀ a, τ (star a) = star (τ a))
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ)
    (i : A →ₗ[ℂ] H) (hi : Function.Injective i)
    (j : CoarseTensor A →ₗ[ℂ] K) (hj : Function.Injective j)
    (hH : ∀ a b, inner ℂ (i a) (i b) = τ (star a * b))
    (hK : ∀ U V, inner ℂ (j U) (j V) = coarsePair A τ U V) (hdense : DenseRange j) :
    (coarseHilbertOperator δ i hi j).IsClosable := by
  have hd := coreOperator_dense_domain j hj (i.comp (coarseAdjointMap A τ δ ξ)) hdense
  exact (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable
    ((coarseHilbert_formalAdjoint τ htr hstar δ hδ ξ hξ i hi j hj hH hK).le_adjoint hd)

end CStarAbsorption
