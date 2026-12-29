import CStarAbsorption.MonotoneOperatorCauchy
import Mathlib.Analysis.Normed.Operator.Completeness

/-! Bounded monotone operator nets have a strong limit equal to their supremum. -/
namespace CStarAbsorption
open Filter
open scoped Topology

theorem monotone_operator_exists_strong_limit {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (T : I → H →L[ℂ] H) (hmono : Monotone T)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ i, ‖T i‖ ≤ M) :
    ∃ S : H →L[ℂ] H, ∀ ξ, Tendsto (fun i => T i ξ) atTop (𝓝 (S ξ)) := by
  choose f hf using monotone_operator_vector_exists_limit T hmono M hM hbound
  have hb : Bornology.IsBounded (Set.range T) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hbound i
  have ht : Tendsto (fun i ξ => T i ξ) atTop (𝓝 f) := tendsto_pi_nhds.mpr hf
  refine ⟨ContinuousLinearMap.ofTendstoOfBoundedRange f T ht hb, ?_⟩
  intro ξ
  exact hf ξ

theorem monotone_operator_exists_strong_lub {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (T : I → H →L[ℂ] H) (hmono : Monotone T)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ i, ‖T i‖ ≤ M) :
    ∃ S : H →L[ℂ] H, IsLUB (Set.range T) S ∧
      ∀ ξ, Tendsto (fun i => T i ξ) atTop (𝓝 (S ξ)) := by
  obtain ⟨S, hS⟩ := monotone_operator_exists_strong_limit T hmono M hM hbound
  exact ⟨S, monotone_strong_limit_isLUB T S hmono hS, hS⟩

theorem monotone_operator_tendsto_lub {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (T : I → H →L[ℂ] H) (S : H →L[ℂ] H) (hmono : Monotone T)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ i, ‖T i‖ ≤ M)
    (hS : IsLUB (Set.range T) S) (ξ : H) :
    Tendsto (fun i => T i ξ) atTop (𝓝 (S ξ)) := by
  obtain ⟨R, hR, hlim⟩ := monotone_operator_exists_strong_lub T hmono M hM hbound
  have he : R = S := hR.unique hS
  exact he ▸ hlim ξ

end CStarAbsorption
