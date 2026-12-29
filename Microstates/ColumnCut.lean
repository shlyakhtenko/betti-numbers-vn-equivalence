import Microstates.CutoffComparison

namespace Microstates.ColumnCut
open FunctionalCutoff MeasureTheory FisherCut LogTail
open scoped ComplexOrder
noncomputable section
variable {E H D F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {n : ℕ}

def columns (L : Fin n → E →L[ℂ] H) : E →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L)

omit [CompleteSpace E] [CompleteSpace H] in
theorem norm (L : Fin n → E →L[ℂ] H) (x : E) :
    ‖columns L x‖^2 = ∑ i, ‖L i x‖^2 := PiLp.norm_sq_eq_of_L2 _ (columns L x)

def measure (T : H →L[ℂ] D) (v : Fin n → H) := ∑ i, VectorMeasure.law T (v i)

instance finite (T : H →L[ℂ] D) (v : Fin n → H) : IsFiniteMeasure (measure T v) := by
  unfold measure
  infer_instance

theorem tail (T : H →L[ℂ] D) (v : Fin n → H) (u : ℝ) :
    LogTail.mass (measure T v) u = ∑ i, LogTail.mass (VectorMeasure.law T (v i)) u := by
  simp only [LogTail.mass,measure,Measure.real,Measure.finsetSum_apply]
  exact ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)

theorem transfer (J : E →L[ℂ] F) (x : E) (T : H →L[ℂ] D)
    (L : Fin n → E →L[ℂ] H) (v : Fin n → H)
    (hx : ∀ i, L i x = v i)
    (hl : ∀ y, ∑ i, ‖L i y‖^2 ≤ ‖y‖^2)
    (hd : ∀ y, ∑ i, ‖T (L i y)‖^2 ≤ ‖J y‖^2) :
    ∀ u > 0, ∃ Q : E →L[ℂ] E, (∀ y, ‖Q y‖ ≤ ‖y‖) ∧
      (∀ y, level u * ‖Q y‖ ≤ ‖J y‖) ∧
      ∑ i, ‖T.kerᗮ.starProjection (v i)‖^2 ≤ ‖Q x‖^2 + LogTail.mass (measure T v) u := by
  intro u hu
  let B := columns (fun i => (cut T (level u)).comp (L i))
  have eq (y : E) : ‖B y‖^2 = ∑ i, ‖cut T (level u) (L i y)‖^2 := norm _ _
  refine ⟨CFC.sqrt (gram B),?_,?_,?_⟩
  · intro y
    rw [CutoffComparison.modulus]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [eq]
    exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (contraction T _ (L i y)) 2).trans (hl y)
  · intro y
    rw [CutoffComparison.modulus]
    apply (sq_le_sq₀ (mul_nonneg (pos u).le (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow,eq,Finset.mul_sum]
    apply le_trans _ (hd y)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (pos u).le (norm_nonneg _)) (bound T (pos u) _) _
  rw [CutoffComparison.modulus,eq,tail,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hx,← CutoffMass.identity]
  exact VectorTail.lower T _ (pos u) (Real.exp_le_one_iff.mpr (by linarith))

end
end Microstates.ColumnCut
