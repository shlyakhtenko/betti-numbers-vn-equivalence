import CStarAbsorption.FiniteDerivativeSupport
import CStarAbsorption.NormalizedGenerators
import Mathlib.Algebra.Star.Subalgebra

/-! # Common analytic radius for generation over an arbitrary fixed set -/
namespace CStarAbsorption
variable {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B]

theorem finite_moving_generators_normSeries {I : Type*}
    (x : I → B) (hx : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (D : B →ₗ[ℂ] B) (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (s : Set I) (hs : s.Finite) (hzero : ∀ i ∉ s, D (x i) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : B, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : B → B)^[j] a‖) := by
  apply bounded_generators_finite_derivative_support_normSeries
    (fun i => normalizedGenerator (x i)) ((normalizedGenerators_adjoin x).trans hx)
    1 le_rfl (fun i => normalizedGenerator_norm_le (x i)) D hD s hs
  intro i hi
  exact normalizedGenerator_derivative_zero D (x i) (hzero i hi)

theorem relativeSetGenerated_derivation_normSeries (E s : Set B) (hs : s.Finite)
    (hgen : Algebra.adjoin ℂ (E ∪ s) = ⊤)
    (D : B →ₗ[ℂ] B) (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hfixed : ∀ a ∈ E, D a = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : B, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : B → B)^[j] a‖) := by
  letI := hs.fintype
  let x : E ⊕ s → B := Sum.elim (fun a : E => (a : B)) (fun a : s => (a : B))
  have hx : Algebra.adjoin ℂ (Set.range x) = ⊤ := by
    simpa only [x, Set.Sum.elim_range, Subtype.range_coe_subtype, Set.setOf_mem_eq] using hgen
  apply finite_moving_generators_normSeries x hx D hD
    (Set.range (Sum.inr : s → E ⊕ s)) (Set.finite_range _) _
  intro i hi
  cases i with
  | inl a => exact hfixed a a.property
  | inr a => exact (hi ⟨a, rfl⟩).elim

theorem relativeStarGenerated_derivation_normSeries [StarRing B] [StarModule ℂ B]
    (E s : Set B) (hs : s.Finite) (hgen : StarAlgebra.adjoin ℂ (E ∪ s) = ⊤)
    (D : B →ₗ[ℂ] B) (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a)) (hfixed : ∀ a ∈ E, D a = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : B, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : B → B)^[j] a‖) := by
  have hg : Algebra.adjoin ℂ ((E ∪ s) ∪ star (E ∪ s)) = ⊤ :=
    (StarAlgebra.adjoin_toSubalgebra ℂ (E ∪ s)).symm.trans
      ((congrArg StarSubalgebra.toSubalgebra hgen).trans StarSubalgebra.top_toSubalgebra)
  have he : (E ∪ s) ∪ star (E ∪ s) = (E ∪ star E) ∪ (s ∪ star s) := by
    rw [Set.union_star]
    ext a
    simp only [Set.mem_union]
    tauto
  rw [he] at hg
  apply relativeSetGenerated_derivation_normSeries (E ∪ star E) (s ∪ star s)
    (hs.union hs.star) hg D hD
  intro a ha
  rcases ha with ha | ha
  · exact hfixed a ha
  · simpa only [hstar, star_star, star_zero] using congrArg star (hfixed (star a) ha)

end CStarAbsorption
