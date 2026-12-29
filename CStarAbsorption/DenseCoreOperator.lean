import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # Operators specified on an injectively embedded algebraic core -/
namespace CStarAbsorption

variable {D E H K : Type*}
variable [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Transport a core map to the range of an injective realization. -/
noncomputable def coreOperator (i : D →ₗ[ℂ] H) (hi : Function.Injective i)
    (d : D →ₗ[ℂ] K) : H →ₗ.[ℂ] K where
  domain := LinearMap.range i
  toFun := d.comp (LinearEquiv.ofInjective i hi).symm.toLinearMap

theorem coreOperator_apply (i : D →ₗ[ℂ] H) (hi : Function.Injective i)
    (d : D →ₗ[ℂ] K) (x : D) :
    coreOperator i hi d ((LinearEquiv.ofInjective i hi) x) = d x := by
  simp [coreOperator]

theorem coreOperator_formalAdjoint
    (i : D →ₗ[ℂ] H) (hi : Function.Injective i)
    (j : E →ₗ[ℂ] K) (hj : Function.Injective j)
    (d : D →ₗ[ℂ] K) (e : E →ₗ[ℂ] H)
    (h : ∀ x y, inner ℂ (d x) (j y) = inner ℂ (i x) (e y)) :
    (coreOperator i hi d).IsFormalAdjoint (coreOperator j hj e) := by
  intro x y
  obtain ⟨x, rfl⟩ := (LinearEquiv.ofInjective i hi).surjective x
  obtain ⟨y, rfl⟩ := (LinearEquiv.ofInjective j hj).surjective y
  simpa [coreOperator_apply] using h x y

theorem coreOperator_dense_domain (i : D →ₗ[ℂ] H) (hi : Function.Injective i)
    (d : D →ₗ[ℂ] K) (hdense : DenseRange i) :
    Dense ((coreOperator i hi d).domain : Set H) := hdense

theorem coreOperator_closable [CompleteSpace K]
    (i : D →ₗ[ℂ] H) (hi : Function.Injective i)
    (j : E →ₗ[ℂ] K) (hj : Function.Injective j) (hdense : DenseRange j)
    (d : D →ₗ[ℂ] K) (e : E →ₗ[ℂ] H)
    (h : ∀ x y, inner ℂ (d x) (j y) = inner ℂ (i x) (e y)) :
    (coreOperator i hi d).IsClosable := by
  exact (LinearPMap.adjoint_isClosed (coreOperator_dense_domain j hj e hdense)).isClosable.leIsClosable
    ((coreOperator_formalAdjoint i hi j hj d e h).symm.le_adjoint
      (coreOperator_dense_domain j hj e hdense))

end CStarAbsorption
