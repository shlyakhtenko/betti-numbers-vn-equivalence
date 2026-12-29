import CStarAbsorption.BoundedDenseConvergence
import CStarAbsorption.VacuumFaithfulness
import CStarAbsorption.HaarCircleCalculus

/-! Strong convergence from the concrete extension's cyclic commuting right action. -/
namespace CStarAbsorption
open Filter
open scoped Topology

theorem rightPolynomialEvaluation_dense (G : Type) [Group G] :
    DenseRange (fun r : rightPolynomialAlgebra G => r.val (vacuum G)) := by
  apply (rightPolynomialVacuumOrbit_dense G).mono
  rintro ξ ⟨r, hr, rfl⟩
  exact ⟨⟨r, hr⟩, rfl⟩

theorem extension_bounded_vacuum_zero_strong (G : Type) [Group G] {I : Type*}
    (x : I → extensionAlgebra G) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ n, ‖x n‖ ≤ M) (l : Filter I)
    (hv : Tendsto (fun n => (x n).val (vacuum G)) l (𝓝 0)) (ξ : ListHilbert G) :
    Tendsto (fun n => (x n).val ξ) l (𝓝 0) := by
  apply boundedOperators_tendsto_zero_of_denseRange
    (fun r : rightPolynomialAlgebra G => r.val (vacuum G))
    (rightPolynomialEvaluation_dense G) (fun n => (x n).val) M hM hbound l ?_ ξ
  intro r
  have he (n : I) : (x n).val (r.val (vacuum G)) = r.val ((x n).val (vacuum G)) := by
    exact congrArg (fun T : ListHilbert G →L[ℂ] ListHilbert G => T (vacuum G))
      (extension_commutes_right (x n) r)
  simp_rw [he]
  simpa only [Function.comp_def, map_zero] using
    r.val.continuous.continuousAt.tendsto.comp hv

noncomputable def semicircularCutoffError (G : Type) [Group G] (n : ℕ) :
    extensionAlgebra G :=
  ⟨semicircularCutoffOperator G n - semicircularOperator G,
    (extensionAlgebra G).sub_mem (semicircularCutoffOperator_mem_extension G n)
      ((modelPolynomialAlgebra G).le_topologicalClosure
        (semicircular_mem_modelPolynomialAlgebra G))⟩

theorem semicircularCutoffError_norm_le (G : Type) [Group G] (n : ℕ) :
    ‖semicircularCutoffError G n‖ ≤ 4 := by
  change ‖semicircularCutoffOperator G n - semicircularOperator G‖ ≤ 4
  exact (norm_sub_le _ _).trans (by
    linarith [semicircularCutoffOperator_norm_le G n, semicircularOperator_norm_le G])

theorem semicircularCutoffOperator_strong_error_tendsto (G : Type) [Group G]
    (ξ : ListHilbert G) :
    Tendsto (fun n : ℕ => (semicircularCutoffOperator G n - semicircularOperator G) ξ)
      atTop (𝓝 0) :=
  extension_bounded_vacuum_zero_strong G (semicircularCutoffError G) 4 (by norm_num)
    (semicircularCutoffError_norm_le G) atTop
    (semicircularCutoffOperator_vacuum_error_tendsto G) ξ

theorem semicircularCutoffOperator_strong_tendsto (G : Type) [Group G] (ξ : ListHilbert G) :
    Tendsto (fun n : ℕ => semicircularCutoffOperator G n ξ) atTop
      (𝓝 (semicircularOperator G ξ)) := by
  have h := (semicircularCutoffOperator_strong_error_tendsto G ξ).add_const
    (semicircularOperator G ξ)
  simpa only [ContinuousLinearMap.sub_apply, sub_add_cancel, zero_add] using h

end CStarAbsorption
