import Microstates.ColumnCut

namespace Microstates.GramMoments
open FunctionalCutoff MeasureTheory Set
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n : ℕ} (T : E →L[ℂ] F) (v : Fin n → E)

theorem support : ∃ B : ℝ, 0 < B ∧ ∀ᵐ x ∂ColumnCut.measure T v, x ∈ Icc 0 B := by
  obtain ⟨b,hb⟩ := (spectrum.isCompact (𝕜 := ℝ) (gram T)).bddAbove
  refine ⟨max 1 b,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  rw [ColumnCut.measure,ae_finsetSum_measure_iff]
  intro i _
  rw [VectorMeasure.law,ae_map_iff (p := fun x : ℝ => x ∈ Icc 0 (max 1 b)) (by fun_prop) measurableSet_Icc]
  exact ae_of_all _ fun x => ⟨spectrum_nonneg_of_nonneg (positive T) x.property,
    le_trans (hb x.property) (le_max_right _ _)⟩

theorem moment (k : ℕ) :
    (∫ x, x^k ∂ColumnCut.measure T v) = ∑ i, (⟪v i,(gram T ^ k) (v i)⟫_ℂ).re := by
  obtain ⟨B,_,hs⟩ := support T v
  rw [ColumnCut.measure,ae_finsetSum_measure_iff] at hs
  have h (i : Fin n) (hi : i ∈ Finset.univ) :
      Integrable (fun x => x^k) (VectorMeasure.law T (v i)) := by
    have he : IntegrableOn (fun x => x^k) (Icc 0 B) (VectorMeasure.law T (v i)) :=
      (continuous_id.pow k).continuousOn.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (hs i hi)] at he
  rw [ColumnCut.measure, integral_finsetSum_measure h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [VectorMeasure.formula T (v i) (fun x => x^k) (continuous_id.pow k),cfc_pow_id (R := ℝ) _ _
    (positive T).isSelfAdjoint,value_apply]

end
end Microstates.GramMoments
