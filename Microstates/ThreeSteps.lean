import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import CStarAbsorption.TracialIsomorphismApprox

namespace Microstates.ThreeSteps
open CStarAbsorption
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def gap (a b : A) := ‖J (a-b)‖

theorem step (θ : A ≃⋆ₐ[ℂ] A) (ht : ∀ a, τ.positiveMap (θ a) = τ.positiveMap a)
    (a b c : A) : gap τ (θ a) c ≤ gap τ a b + gap τ (θ b) c := by
  unfold gap
  rw [← sub_add_sub_cancel (θ a) (θ b) c,map_add,← map_sub θ]
  apply (norm_add_le _ _).trans
  exact le_of_eq (congrArg (· + ‖J (θ b - c)‖)
    (traceHilbertInclusion_norm_of_traceHom τ τ (θ : A →⋆ₐ[ℂ] A) ht (a-b)))

/-- Triangular control of the three words. Later maps move earlier
words only slightly, and earlier maps fix later targets. -/
theorem telescope (θ : Fin 3 → A ≃⋆ₐ[ℂ] A)
    (ht : ∀ i a, τ.positiveMap (θ i a) = τ.positiveMap a)
    (B : StarSubalgebra ℂ A) (hb : ∀ i, Set.EqOn (θ i) id B)
    (x w y : Fin 3 → A) {δ : ℝ}
    (hx : ∀ i j, gap τ (θ i (x j)) (x j) ≤ δ)
    (hw : ∀ i j, j < i → gap τ (θ i (w j)) (w j) ≤ δ)
    (hy : ∀ i, gap τ (θ i (w i)) (y i) ≤ δ)
    (hf : ∀ i j, i < j → θ i (y j) = y j) :
    ∃ φ : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (φ a) = τ.positiveMap a) ∧ Set.EqOn φ id B ∧
      (∀ j, gap τ (φ (x j)) (x j) ≤ 3*δ) ∧
      ∀ j, gap τ (φ (w j)) (y j) ≤ (3 - (j.val : ℝ))*δ := by
  let φ := ((θ 2).trans (θ 1)).trans (θ 0)
  refine ⟨φ,fun a => (ht 0 _).trans ((ht 1 _).trans (ht 2 _)),?_,?_,?_⟩
  · intro a ha
    change θ 0 (θ 1 (θ 2 a)) = a
    simp only [hb 2 ha,id_eq,hb 1 ha,hb 0 ha]
  · intro j
    change gap τ (θ 0 (θ 1 (θ 2 (x j)))) (x j) ≤ _
    refine (step τ _ (ht 0) _ (x j) _).trans ?_
    have h := step τ _ (ht 1) (θ 2 (x j)) (x j) (x j)
    linarith [hx 0 j,hx 1 j,hx 2 j]
  · intro j
    change gap τ (θ 0 (θ 1 (θ 2 (w j)))) (y j) ≤ _
    have fix (i j : Fin 3) (h : i < j) : gap τ (θ i (y j)) (y j) = 0 := by
      simp [gap,hf i j h]
    fin_cases j
    · refine (step τ _ (ht 0) _ (w 0) _).trans ?_
      norm_num
      linarith [step τ _ (ht 1) (θ 2 (w 0)) (w 0) (w 0),hw 2 0 (by decide),
        hw 1 0 (by decide),hy 0]
    · refine (step τ _ (ht 0) _ (y 1) _).trans ?_
      norm_num
      linarith [step τ _ (ht 1) (θ 2 (w 1)) (w 1) (y 1),hw 2 1 (by decide),
        hy 1,fix 0 1 (by decide)]
    · refine (step τ _ (ht 0) _ (y 2) _).trans ?_
      norm_num
      change gap τ (θ 1 (θ 2 (w 2))) (y 2) + gap τ (θ 0 (y 2)) (y 2) ≤ δ
      linarith [step τ _ (ht 1) (θ 2 (w 2)) (y 2) (y 2),hy 2,
        fix 0 2 (by decide),fix 1 2 (by decide)]

end
end Microstates.ThreeSteps
