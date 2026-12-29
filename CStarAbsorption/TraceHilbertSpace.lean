import CStarAbsorption.CoarseTensorRealization

/-! # The Hilbert completion of a faithful trace pairing -/
namespace CStarAbsorption

open scoped TensorProduct

variable (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- Algebraic trace data needed for the faithful trace Hilbert construction. -/
structure FaithfulTraceData where
  functional : A →ₗ[ℂ] ℂ
  star_preserving : ∀ a, functional (star a) = star (functional a)
  positive : ∀ a, 0 ≤ (functional (star a * a)).re
  faithful : ∀ a, functional (star a * a) = 0 → a = 0
  tracial : ∀ a b, functional (a * b) = functional (b * a)

/-- A type copy keeps the trace norm separate from any operator norm on A. -/
def TracePreHilbert (_τ : FaithfulTraceData A) := A

variable {A}

abbrev tracePreHilbertAddCommGroup (τ : FaithfulTraceData A) :
    AddCommGroup (TracePreHilbert A τ) := inferInstanceAs (AddCommGroup A)
attribute [instance] tracePreHilbertAddCommGroup

abbrev tracePreHilbertModule (τ : FaithfulTraceData A) :
    Module ℂ (TracePreHilbert A τ) := inferInstanceAs (Module ℂ A)
attribute [instance] tracePreHilbertModule

noncomputable abbrev traceAlgebraInnerCore (τ : FaithfulTraceData A) :
    InnerProductSpace.Core ℂ A where
  inner x y := τ.functional (star (x : A) * (y : A))
  conj_inner_symm x y := by
    change star (τ.functional (star (y : A) * (x : A))) = _
    rw [← τ.star_preserving, star_mul, star_star]
  re_inner_nonneg x := τ.positive x
  add_left x y z := by
    change τ.functional (star ((x : A) + y) * z) = _
    simp only [star_add, add_mul, map_add]
  smul_left x y r := by
    change τ.functional (star (r • (x : A)) * y) = _
    simp only [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]
    rfl
  definite x hx := τ.faithful x hx

noncomputable abbrev traceInnerCore (τ : FaithfulTraceData A) :
    InnerProductSpace.Core ℂ (TracePreHilbert A τ) := traceAlgebraInnerCore (A := A) τ

noncomputable abbrev tracePreHilbertNormedAddCommGroup (τ : FaithfulTraceData A) :
    NormedAddCommGroup (TracePreHilbert A τ) :=
  letI := traceInnerCore τ
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
attribute [instance] tracePreHilbertNormedAddCommGroup

noncomputable abbrev tracePreHilbertInnerProductSpace (τ : FaithfulTraceData A) :
    InnerProductSpace ℂ (TracePreHilbert A τ) :=
  InnerProductSpace.ofCore (traceInnerCore τ).toCore
attribute [instance] tracePreHilbertInnerProductSpace

noncomputable def tracePreHilbertEquiv (τ : FaithfulTraceData A) :
    A ≃ₗ[ℂ] TracePreHilbert A τ := LinearEquiv.refl ℂ A

abbrev TraceHilbert (τ : FaithfulTraceData A) := UniformSpace.Completion (TracePreHilbert A τ)

noncomputable def traceHilbertInclusion (τ : FaithfulTraceData A) : A →ₗ[ℂ] TraceHilbert τ :=
  UniformSpace.Completion.toComplₗᵢ.toLinearMap.comp (tracePreHilbertEquiv τ).toLinearMap

theorem traceHilbertInclusion_injective (τ : FaithfulTraceData A) :
    Function.Injective (traceHilbertInclusion τ) := by
  exact (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TracePreHilbert A τ)).injective.comp
    (tracePreHilbertEquiv τ).injective

theorem traceHilbertInclusion_inner (τ : FaithfulTraceData A) (a b : A) :
    inner ℂ (traceHilbertInclusion τ a) (traceHilbertInclusion τ b) =
      τ.functional (star a * b) := by
  exact (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TracePreHilbert A τ)).inner_map_map _ _

theorem traceHilbertInclusion_dense (τ : FaithfulTraceData A) :
    DenseRange (traceHilbertInclusion τ) := by
  exact UniformSpace.Completion.denseRange_coe.comp (tracePreHilbertEquiv τ).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

noncomputable def traceCoarseOperator (τ : FaithfulTraceData A) (δ : CoarseDerivation A) :
    TraceHilbert τ →ₗ.[ℂ]
      UniformSpace.Completion (TraceHilbert τ ⊗[ℂ] TraceHilbert τ) :=
  coarseHilbertOperator δ (traceHilbertInclusion τ) (traceHilbertInclusion_injective τ)
    (coarseHilbertRealization (traceHilbertInclusion τ))

theorem traceCoarseOperator_closable (τ : FaithfulTraceData A)
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ.functional δ ξ) :
    (traceCoarseOperator τ δ).IsClosable := by
  exact coarseRealized_closable τ.functional τ.tracial τ.star_preserving δ hδ ξ hξ
    (traceHilbertInclusion τ) (traceHilbertInclusion_injective τ)
    (traceHilbertInclusion_dense τ) (traceHilbertInclusion_inner τ)

theorem traceCoarseOperator_adjointCore_le (τ : FaithfulTraceData A)
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ)
    (ξ : A) (hξ : IsCoarseConjugateVariable A τ.functional δ ξ) :
    coarseHilbertAdjointCore τ.functional δ ξ (traceHilbertInclusion τ)
      (coarseHilbertRealization (traceHilbertInclusion τ))
      (coarseHilbertRealization_injective _ (traceHilbertInclusion_injective τ)) ≤
      (traceCoarseOperator τ δ).adjoint := by
  exact coarseRealized_adjointCore_le τ.functional τ.tracial τ.star_preserving δ hδ ξ hξ
    (traceHilbertInclusion τ) (traceHilbertInclusion_injective τ)
    (traceHilbertInclusion_dense τ) (traceHilbertInclusion_inner τ)

end CStarAbsorption
