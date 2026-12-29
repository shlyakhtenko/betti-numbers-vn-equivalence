import FreeComplements.Operator.SubgroupNorm
import FreeComplements.Operator.FreeCreation
import FreeComplements.Group.FreeConjugates
import Mathlib.Analysis.CStarAlgebra.Hom
namespace FreeComplements
open Complementation CStarAbsorption
variable {G K : Type*} [Group G] [Group K]
/-- Reindexing by a group isomorphism preserves weighted regular-sum norms. -/
theorem regular_sum_norm_mulEquiv (e : G ≃* K) {J : Type*}
    (s : Finset J) (a : J → G) (c : J → ℂ) :
    ‖∑ j ∈ s, c j • leftRegularOperator (e (a j))‖ =
      ‖∑ j ∈ s, c j • leftRegularOperator (a j)‖ := by
  have he : ∑ j ∈ s, c j • leftRegularOperator (e (a j)) =
      (groupHilbertCongr e.toEquiv).conjStarAlgEquiv
        (∑ j ∈ s, c j • leftRegularOperator (a j)) := by
    simp only [map_sum, map_smul, groupHilbertCongr_conj]
  rw [he]
  exact NonUnitalStarAlgHom.norm_map (groupHilbertCongr e.toEquiv).conjStarAlgEquiv
    (groupHilbertCongr e.toEquiv).conjStarAlgEquiv.injective _
/-- An injective group homomorphism transfers regular-sum upper norm bounds. -/
theorem regular_sum_norm_le_of_injective (f : G →* K) (hf : Function.Injective f)
    {J : Type*} (s : Finset J) (a : J → G) (c : J → ℂ) :
    ‖∑ j ∈ s, c j • leftRegularOperator (f (a j))‖ ≤
      ‖∑ j ∈ s, c j • leftRegularOperator (a j)‖ := by
  have h := subgroup_regular_sum_norm_le f.range s (fun j => MonoidHom.ofInjective hf (a j)) c
  simpa only [MonoidHom.ofInjective_apply, regular_sum_norm_mulEquiv] using h
/-- The actual ambient regular norm estimate for conjugates indexed from one through N. -/
theorem free_conjugate_sum_norm_le {I : Type*} {g x : FreeGroup I}
    (hg : RootFree g) (hx : x ∉ Subgroup.zpowers g) (N : ℕ) :
    ‖∑ j : Fin N, leftRegularOperator
      (g ^ ((j : ℤ) + 1) * x * g ^ (-((j : ℤ) + 1)))‖ ≤ 2 * Real.sqrt N := by
  have h := regular_sum_norm_le_of_injective _ (finiteConjugateLift_injective hg hx N)
    Finset.univ FreeGroup.of (fun _ => (1 : ℂ))
  simpa only [one_smul, FreeGroup.lift_apply_of, Finset.card_univ, Fintype.card_fin] using
    h.trans (by simpa only [one_smul, Finset.card_univ, Fintype.card_fin] using
      free_generator_sum_norm_le (Finset.univ : Finset (Fin N)))
/-- Blueprint G04.1: the normalized conjugate average has norm at most two over sqrt(N). -/
theorem free_conjugate_average_norm_le {I : Type*} {g x : FreeGroup I}
    (hg : RootFree g) (hx : x ∉ Subgroup.zpowers g) {N : ℕ} (hN : 0 < N) :
    ‖(N : ℂ)⁻¹ • ∑ j : Fin N, leftRegularOperator
      (g ^ ((j : ℤ) + 1) * x * g ^ (-((j : ℤ) + 1)))‖ ≤ 2 / Real.sqrt N := by
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * (2 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left (free_conjugate_sum_norm_le hg hx N) (by positivity)
    _ = _ := by
      have hn : (N : ℝ) ≠ 0 := by positivity
      have hs : Real.sqrt N ≠ 0 := by positivity
      field_simp
      exact Real.sq_sqrt (Nat.cast_nonneg N)
end FreeComplements
