import CStarAbsorption.CoarseHilbertAdjoint
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.RingTheory.Flat.Basic

/-! # Realizing coarse tensors in a tensor inner product space -/
namespace CStarAbsorption

open scoped TensorProduct
open MulOpposite

variable {A H : Type*} [Ring A] [Algebra ℂ A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def coarseTensorRealization (i : A →ₗ[ℂ] H) :
    CoarseTensor A →ₗ[ℂ] H ⊗[ℂ] H :=
  TensorProduct.map i (i.comp (opLinearEquiv ℂ).symm.toLinearMap)

theorem coarseTensorRealization_tmul (i : A →ₗ[ℂ] H) (a b : A) :
    coarseTensorRealization i (a ⊗ₜ[ℂ] op b) = i a ⊗ₜ[ℂ] i b := by
  simp [coarseTensorRealization]

theorem coarseTensorRealization_injective (i : A →ₗ[ℂ] H) (hi : Function.Injective i) :
    Function.Injective (coarseTensorRealization i) := by
  exact TensorProduct.map_injective_of_flat_flat _ _ hi
    (hi.comp (opLinearEquiv ℂ).symm.injective)

noncomputable def coarseHilbertRealization (i : A →ₗ[ℂ] H) :
    CoarseTensor A →ₗ[ℂ] UniformSpace.Completion (H ⊗[ℂ] H) :=
  UniformSpace.Completion.toComplₗᵢ.toLinearMap.comp (coarseTensorRealization i)

theorem coarseHilbertRealization_injective (i : A →ₗ[ℂ] H) (hi : Function.Injective i) :
    Function.Injective (coarseHilbertRealization i) := by
  exact (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := H ⊗[ℂ] H)).injective.comp (coarseTensorRealization_injective i hi)

theorem coarseTensorRealization_dense (i : A →ₗ[ℂ] H) (hd : DenseRange i) :
    DenseRange (coarseTensorRealization i) := by
  let B := (TensorProduct.mk ℂ H H).mkContinuous₂ 1 (by intro x y; simp)
  have hc : Continuous (fun p : H × H => p.1 ⊗ₜ[ℂ] p.2) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  let S := (LinearMap.range (coarseTensorRealization i)).topologicalClosure
  have ht : ∀ x y : H, x ⊗ₜ[ℂ] y ∈ S := by
    intro x y
    refine hd.induction_on₂ ((LinearMap.range (coarseTensorRealization i)).isClosed_topologicalClosure.preimage hc) ?_ x y
    intro a b
    apply Submodule.le_topologicalClosure
    exact ⟨a ⊗ₜ[ℂ] op b, coarseTensorRealization_tmul i a b⟩
  change Dense (LinearMap.range (coarseTensorRealization i) : Set (H ⊗[ℂ] H))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  intro U _
  induction U using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul x y => exact ht x y
  | add U V hU hV => exact S.add_mem (hU Submodule.mem_top) (hV Submodule.mem_top)

theorem coarseHilbertRealization_dense (i : A →ₗ[ℂ] H) (hd : DenseRange i) :
    DenseRange (coarseHilbertRealization i) := by
  exact UniformSpace.Completion.denseRange_coe.comp (coarseTensorRealization_dense i hd)
    (UniformSpace.Completion.continuous_coe _)

variable [StarRing A] [StarModule ℂ A]

theorem coarseTensorRealization_inner (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (i : A →ₗ[ℂ] H) (hi : ∀ a b, inner ℂ (i a) (i b) = τ (star a * b))
    (U V : CoarseTensor A) :
    inner ℂ (coarseTensorRealization i U) (coarseTensorRealization i V) =
      coarsePair A τ U V := by
  induction U using TensorProduct.induction_on with
  | zero => simp [coarsePair]
  | tmul a b =>
    induction V using TensorProduct.induction_on with
    | zero => simp [coarsePair]
    | tmul c d =>
      simp [coarseTensorRealization, TensorProduct.inner_tmul, hi, coarsePair,
        coarseTrace, coarsePartialRight, Algebra.TensorProduct.tmul_mul_tmul,
        htr (star (unop b)) (unop d), mul_comm]
    | add V W hV hW =>
      simp only [map_add, inner_add_right, coarsePair, mul_add] at hV hW ⊢
      simp only [hV, hW]
  | add U W hU hW =>
    simp only [map_add, inner_add_left, coarsePair, star_add, add_mul] at hU hW ⊢
    simp only [hU, hW]

theorem coarseHilbertRealization_inner (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (i : A →ₗ[ℂ] H) (hi : ∀ a b, inner ℂ (i a) (i b) = τ (star a * b))
    (U V : CoarseTensor A) :
    inner ℂ (coarseHilbertRealization i U) (coarseHilbertRealization i V) =
      coarsePair A τ U V := by
  exact ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := H ⊗[ℂ] H)).inner_map_map _ _).trans
    (coarseTensorRealization_inner τ htr i hi U V)

theorem coarseRealized_closable (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (hstar : ∀ a, τ (star a) = star (τ a))
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ)
    (i : A →ₗ[ℂ] H) (hinj : Function.Injective i) (hdense : DenseRange i)
    (hinner : ∀ a b, inner ℂ (i a) (i b) = τ (star a * b)) :
    (coarseHilbertOperator δ i hinj (coarseHilbertRealization i)).IsClosable := by
  exact coarseHilbert_closable τ htr hstar δ hδ ξ hξ i hinj
    (coarseHilbertRealization i) (coarseHilbertRealization_injective i hinj) hinner
    (coarseHilbertRealization_inner τ htr i hinner) (coarseHilbertRealization_dense i hdense)

theorem coarseRealized_adjointCore_le [CompleteSpace H] (τ : A →ₗ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a))
    (hstar : ∀ a, τ (star a) = star (τ a))
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ δ ξ)
    (i : A →ₗ[ℂ] H) (hinj : Function.Injective i) (hdense : DenseRange i)
    (hinner : ∀ a b, inner ℂ (i a) (i b) = τ (star a * b)) :
    coarseHilbertAdjointCore τ δ ξ i (coarseHilbertRealization i)
      (coarseHilbertRealization_injective i hinj) ≤
      (coarseHilbertOperator δ i hinj (coarseHilbertRealization i)).adjoint := by
  exact coarseHilbert_adjointCore_le τ htr hstar δ hδ ξ hξ i hinj
    (coarseHilbertRealization i) (coarseHilbertRealization_injective i hinj) hinner
    (coarseHilbertRealization_inner τ htr i hinner) hdense

end CStarAbsorption
