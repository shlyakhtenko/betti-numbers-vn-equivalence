import CStarAbsorption.PolynomialRepresentatives
import CStarAbsorption.CoreFiniteGeneration

/-! # Common analytic radius for the concrete finite-rank polynomial core -/
namespace CStarAbsorption
open Complementation

theorem finiteSetGenerated_derivation_normSeries {B : Type*}
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B]
    (s : Set B) (hs : s.Finite) (hgen : Algebra.adjoin ℂ s = ⊤) (D : B →ₗ[ℂ] B)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : B, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : B → B)^[j] a‖) := by
  letI := hs.fintype
  apply finitely_generated_derivation_normSeries (fun a : s => (a : B)) ?_ D hD
  simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using hgen

theorem existsFiniteSetGenerated_derivation_normSeries {B : Type*}
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B]
    (hgen : ∃ s : Set B, s.Finite ∧ Algebra.adjoin ℂ s = ⊤) (D : B →ₗ[ℂ] B)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : B, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : B → B)^[j] a‖) := by
  obtain ⟨s, hs, hgen⟩ := hgen
  exact finiteSetGenerated_derivation_normSeries s hs hgen D hD

theorem freeGroupCore_derivation_normSeries (n : ℕ)
    (D : ConcreteExtensionCore (FreeGroup (Fin n)) (groupCoreInclusion (FreeGroup (Fin n))) →ₗ[ℂ]
      ConcreteExtensionCore (FreeGroup (Fin n)) (groupCoreInclusion (FreeGroup (Fin n))))
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) :
    ∃ r : ℝ, 0 < r ∧ ∀ a, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : _ → _)^[j] a‖) := by
  letI := listHilbert_nontrivial (FreeGroup (Fin n))
  exact existsFiniteSetGenerated_derivation_normSeries
    (B := ConcreteExtensionCore (FreeGroup (Fin n)) (groupCoreInclusion (FreeGroup (Fin n))))
    (freeGroupPolynomialCore_finitely_generated n) D hD

end CStarAbsorption
