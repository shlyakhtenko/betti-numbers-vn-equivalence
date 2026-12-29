import Microstates.AlgebraAction
import Microstates.FreeConjugation
import Microstates.RowDimension

/-! Reduction of the row-test cost to freeness and the second moments. -/
namespace Microstates.NoiseCovariance
open FreeConjugation AlgebraAction MicrostateProfile PolynomialAction RowTest
noncomputable section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {n m : ℕ} {τ : A →ₗ[ℂ] ℂ} {D : Option (Fin m) → StarSubalgebra ℂ A}
  {S : Fin m → A} {X : Fin n → A}

theorem mixed (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hf : Free τ D) (hs : ∀ i, S i ∈ D (some i)) (hz : ∀ i, τ (S i) = 0)
    (i j : Fin m) {a b : A} (ha : a ∈ D none) (hb : b ∈ D none) :
    τ (S i * (a * S j * b)) = τ a * (τ b * τ (S i * S j)) := by
  let x := a - τ a • (1 : A)
  let y := b - τ b • (1 : A)
  have hx : x ∈ D none := sub_mem ha ((D none).smul_mem (one_mem _) _)
  have hy : y ∈ D none := sub_mem hb ((D none).smul_mem (one_mem _) _)
  have zx : τ x = 0 := by simp [x,hτ]
  have zy : τ y = 0 := by simp [y,hτ]
  have h₄ : τ (S i * (x * (S j * y))) = 0 :=
    hf (.cons (hs i) (hz i) (by simp) (.cons hx zx (by simp)
      (.cons (hs j) (hz j) (by simp) (.single hy zy))))
  have h₃ : τ (S i * (x * S j)) = 0 :=
    hf (.cons (hs i) (hz i) (by simp) (.cons hx zx (by simp) (.single (hs j) (hz j))))
  have h₂ : τ (S i * (S j * y)) = 0 := by
    rw [htr, mul_assoc]
    exact hf (.cons (hs j) (hz j) (by simp) (.cons hy zy (by simp) (.single (hs i) (hz i))))
  have hx' : τ (S i * (x * (S j * b))) = 0 := by
    simp [y, mul_sub, h₃] at h₄
    exact h₄
  simp [y, mul_sub] at h₂
  simp [x, sub_mul, mul_sub] at hx'
  rw [mul_assoc a]
  exact (sub_eq_zero.mp hx').trans (by rw [sub_eq_zero.mp h₂])

theorem covariance_of_free (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hf : Free τ D) (hs : ∀ i, S i ∈ D (some i)) (hz : ∀ i, τ (S i) = 0)
    (hv : ∀ i, τ (S i * S i) = 1) (hx : ∀ i, X i ∈ D none) :
    covariance X τ S := by
  have hw (a : List (Fin n)) : word X a ∈ D none := by
    induction a with
    | nil => exact one_mem _
    | cons i a ih => exact mul_mem (hx i) ih
  intro i j a b
  rw [mixed hτ htr hf hs hz i j (hw a) (hw b)]
  by_cases h : j = i
  · simp [h,hv]
  · have hij : τ (S i * S j) = 0 :=
      hf (.cons (hs i) (hz i) (by simp [Ne.symm h]) (.single (hs j) (hz j)))
    simp [h,hij]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem error_eq (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hf : Free τ D) (hs : ∀ i, S i ∈ D (some i)) (hz : ∀ i, τ (S i) = 0)
    (hv : ∀ i, τ (S i * S i) = 1) (hx : ∀ i, X i ∈ D none)
    (ι : A →ₗ[ℝ] H) (hι : ∀ a, ‖ι a‖^2 = (τ (star a * a)).re)
    (U : List (Term n n m)) (P : List (Term n m n))
    (ha : ∀ i, IsSelfAdjoint (S i - act X U (act X P S) i)) :
    cost τ X U P = RowDimension.error (fun i => ι (S i))
      (fun i => ι (act X U (act X P S) i)) := by
  rw [residual_cost X τ htr (covariance_of_free hτ htr hf hs hz hv hx), RowDimension.error]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_sub, hι, (ha i).star_eq, sq]

end
end Microstates.NoiseCovariance
