import Microstates.JacobianRank

namespace Microstates.CutoffComparison
open FunctionalCutoff JacobianSecant JacobianTuple MeasureTheory FisherCut
open scoped ComplexOrder
noncomputable section
variable {E H D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

theorem modulus (B : E →L[ℂ] H) (v : E) :
    ‖CFC.sqrt (gram B) v‖ = ‖B v‖ := by
  let Q := CFC.sqrt (gram B)
  have e : star Q = Q := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have he : gram Q = gram B := by
    change (ContinuousLinearMap.adjoint Q).comp Q = _
    rw [← ContinuousLinearMap.star_eq_adjoint,e]
    exact CFC.sqrt_mul_sqrt_self _ (positive B)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← square Q,he,square]

variable {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']

theorem transfer (J : E →L[ℂ] D') (x : E) (T : H →L[ℂ] D) (L : E →L[ℂ] H)
    (hl : ∀ v, ‖L v‖ ≤ ‖v‖) (hd : ∀ v, ‖T (L v)‖ ≤ ‖J v‖) :
    ∀ u > 0, ∃ Q : E →L[ℂ] E, (∀ v, ‖Q v‖ ≤ ‖v‖) ∧
      (∀ v, level u * ‖Q v‖ ≤ ‖J v‖) ∧
      ‖T.kerᗮ.starProjection (L x)‖^2 ≤ ‖Q x‖^2 + LogTail.mass (VectorMeasure.law T (L x)) u := by
  intro u hu
  let B := (cut T (level u)).comp L
  refine ⟨CFC.sqrt (gram B),?_,?_,?_⟩
  · intro v
    rw [modulus]
    exact (contraction T _ _).trans (hl v)
  · intro v
    rw [modulus]
    exact (bound T (pos u) _).trans (hd v)
  rw [modulus,← CutoffMass.identity]
  exact VectorTail.lower T _ (pos u) (Real.exp_le_one_iff.mpr (by linarith))

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n m : ℕ}
    (P : Fin m → Expr n) (X S : Fin n → A)

theorem spectral (T : H →L[ℂ] D) (L : Vec φ n →L[ℂ] H)
    (hl : ∀ v, ‖L v‖ ≤ ‖v‖)
    (hd : ∀ v, ‖T (L v)‖ ≤ ‖matrix φ ht P X X v‖) :
    RelationEntropy.Spectral φ ht P X S (VectorMeasure.law T (L (lift φ S)))
      (‖T.kerᗮ.starProjection (L (lift φ S))‖^2) :=
  transfer _ _ T L hl hd

end
end Microstates.CutoffComparison
