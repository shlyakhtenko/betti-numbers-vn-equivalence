import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The isometry in the polar decomposition of an injective operator

This version applies to the coboundary operator between two different Hilbert spaces.
Its range need not be closed. The isometry is obtained by extending the map
`√(D†D) x ↦ D x` from its dense domain.
-/

namespace Microstates.Polar

open ContinuousLinearMap

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- A densely defined norm-preserving factorization extends to an isometry. -/
theorem exists_isometry_of_denseRange (D : H →L[ℂ] W) (S : H →L[ℂ] H)
    (hs : DenseRange S) (hn : ∀ x, ‖S x‖ = ‖D x‖) :
    ∃ U : H →ₗᵢ[ℂ] W, (∀ x, U (S x) = D x) ∧ Set.range U = closure (Set.range D) := by
  let V := D.toLinearMap.extendOfNorm S.toLinearMap
  have hv (x : H) : V (S x) = D x := by
    apply LinearMap.extendOfNorm_eq (e := S.toLinearMap) (f := D.toLinearMap) hs
    exact ⟨1, fun y ↦ by rw [one_mul]; exact (hn y).symm.le⟩
  have hnorm : ∀ y, ‖V y‖ = ‖y‖ := by
    refine hs.induction ?_ (isClosed_eq V.continuous.norm continuous_norm)
    rintro _ ⟨x, rfl⟩
    rw [hv, hn]
  let U : H →ₗᵢ[ℂ] W := { V.toLinearMap with norm_map' := hnorm }
  have hu (x : H) : U (S x) = D x := hv x
  refine ⟨U, hu, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine hs.induction (P := fun x ↦ U x ∈ closure (Set.range D)) ?_
      (isClosed_closure.preimage U.continuous) y
    rintro _ ⟨x, rfl⟩
    exact subset_closure ⟨x, (hu x).symm⟩
  · apply closure_minimal _ U.isometry.isUniformInducing.isComplete_range.isClosed
    rintro _ ⟨x, rfl⟩
    exact ⟨S x, hu x⟩

/-- The positive square root of the Gram operator and the original map have the
same pointwise norm. -/
theorem norm_sqrt_adjoint_comp (D : H →L[ℂ] W) (x : H) :
    ‖CFC.sqrt ((adjoint D).comp D) x‖ = ‖D x‖ := by
  let S := CFC.sqrt ((adjoint D).comp D)
  have hstar : adjoint S = S := by
    rw [← star_eq_adjoint]
    exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hs : (adjoint S).comp S = (adjoint D).comp D := by
    rw [hstar]
    exact CFC.sqrt_mul_sqrt_self _ ((nonneg_iff_isPositive _).mpr D.isPositive_adjoint_comp_self)
  rw [S.apply_norm_eq_sqrt_inner_adjoint_left, D.apply_norm_eq_sqrt_inner_adjoint_left, hs]

/-- Injectivity makes the range of the positive factor dense in the entire domain. -/
theorem denseRange_sqrt_adjoint_comp (D : H →L[ℂ] W) (hD : Function.Injective D) :
    DenseRange ⇑(CFC.sqrt ((adjoint D).comp D)) := by
  let S := CFC.sqrt ((adjoint D).comp D)
  have hstar : adjoint S = S := by
    rw [← star_eq_adjoint]
    exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hker : S.ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro x y hxy
    change S x = S y at hxy
    apply hD
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← norm_sqrt_adjoint_comp]
    change ‖S (x - y)‖ = 0
    rw [map_sub, hxy, sub_self, norm_zero]
  change Dense (S.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have h := S.orthogonal_ker
  rw [hstar, hker, Submodule.bot_orthogonal_eq_top] at h
  exact h.symm

/-- Polar decomposition for an injective operator, including its final space. -/
theorem exists_isometry (D : H →L[ℂ] W) (hD : Function.Injective D) :
    ∃ U : H →ₗᵢ[ℂ] W, (∀ x, U (CFC.sqrt ((adjoint D).comp D) x) = D x) ∧
      DenseRange ⇑(CFC.sqrt ((adjoint D).comp D)) ∧ Set.range U = closure (Set.range D) := by
  have hd := denseRange_sqrt_adjoint_comp D hD
  obtain ⟨U, hU, hr⟩ := exists_isometry_of_denseRange D _ hd (norm_sqrt_adjoint_comp D)
  exact ⟨U, hU, hd, hr⟩

end Microstates.Polar
