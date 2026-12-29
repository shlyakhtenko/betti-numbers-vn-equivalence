import Microstates.JacobianExpectation
import Microstates.ProjectedScore

namespace Microstates.JacobianScore
open JacobianSecant JacobianTuple JacobianExpectation JacobianBounds
open FisherCut LogTail MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n m : ℕ}
    (P : Fin m → Expr n) (X S : Fin n → A)

def noisy (u : ℝ) := X + ((level u ^ 2 : ℝ) : ℂ) • S

def algebra (u : ℝ) := StarAlgebra.adjoin ℂ (Set.range (noisy X S u))

def score (u : ℝ) := ‖project φ (algebra X S u) n (lift φ S)‖^2

theorem upper (u : ℝ) : score φ X S u ≤ ‖lift φ S‖^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (contract φ (algebra X S u) (lift φ S)) 2

theorem estimate (hP : ∀ i, eval X (P i) = 0)
    {μ : Measure ℝ} {r : ℝ}
    (h : ∀ u > 0, ∃ Q : Vec φ n →L[ℂ] Vec φ n, (∀ v, ‖Q v‖ ≤ ‖v‖) ∧
      (∀ v, level u * ‖Q v‖ ≤ ‖matrix φ ht P X X v‖) ∧
      r ≤ ‖Q (lift φ S)‖^2 + mass μ u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u > 0, r ≤ score φ X S u + mass μ u + K * level u := by
  obtain ⟨L,hL,hd⟩ := perturb φ ht P X S
  obtain ⟨M,hM,hw⟩ := remainder φ ht P X S
  refine ⟨2 * ‖lift φ S‖ * (2 * (L * ‖lift φ S‖ + M)),by positivity,fun u hu => ?_⟩
  obtain ⟨Q,hq,hcut,hr⟩ := h u hu
  have hy : ∀ i, noisy X S u i ∈ algebra X S u :=
    fun i => StarAlgebra.subset_adjoin ℂ (Set.range (noisy X S u)) (Set.mem_range_self i)
  have hp := pow_pos (pos u) 2
  have hb : level u ^ 2 ≤ 1 :=
    pow_le_one₀ (pos u).le (Real.exp_le_one_iff.mpr (by linarith))
  have hf : project φ (algebra X S u) m
      (matrix φ ht P (noisy X S u) X (lift φ S)) =
      matrix φ ht P (noisy X S u) X (lift φ S) := by
    unfold noisy
    rw [quotient φ ht P X S hP (Complex.ofReal_ne_zero.mpr hp.ne'),map_smul]
    exact congrArg (fun v => ((↑(level u ^ 2) : ℂ)⁻¹) • v) (fixed φ _ _ hy P)
  exact ProjectedScore.estimate (matrix φ ht P X X) (matrix φ ht P (noisy X S u) (noisy X S u))
    (project φ (algebra X S u) n) (project φ (algebra X S u) m)
    (contract φ _) (contract φ _) (lift φ S) _ hf (intertwine φ ht _ _ hy P _)
    (hd _ hp.le hb) (hw _ hp.le hb) Q hq hcut hr

end
end Microstates.JacobianScore
