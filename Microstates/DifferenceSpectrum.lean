import Microstates.FoxSpectral
import Microstates.GramMoments

namespace Microstates.DifferenceSpectrum
open Complementation MeasureTheory Set PositiveMatrix
noncomputable section

theorem positiveSupport {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (ht : Function.Injective T) (v : E) :
    ∀ᵐ t ∂VectorMeasure.law T v, 0 < t := by
  have hp : T.kerᗮ.starProjection v = v := by
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [show T.ker = ⊥ from LinearMap.ker_eq_bot.mpr ht]
    intro x hx
    rw [show x = 0 from hx, inner_zero_left]
  have hu : (VectorMeasure.law T v).real univ = ‖v‖^2 := by
    have h := GramMoments.moment T (fun _ : Fin 1 => v) 0
    simpa [ColumnCut.measure,Fin.sum_univ_one,inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h
  change ∀ᵐ t ∂VectorMeasure.law T v, t ∈ Ioi 0
  rw [ae_iff]
  change VectorMeasure.law T v (Ioi 0)ᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [measureReal_compl measurableSet_Ioi,hu,CutoffMass.identity,hp,sub_self]

variable {G : Type} [Group G] {m : ℕ} (q : FreeGroup (Fin m) →* G)

def diff : Matrix (Fin m) (Fin 1) (MonoidAlgebra ℤ G) :=
  fun i _ => MonoidAlgebra.of ℤ G (q (FreeGroup.of i)) - 1

theorem apply_diff (x : W G 1) (i : Fin m) :
    op (diff q) x i = leftRegular (q (FreeGroup.of i)) (x 0) - x 0 := by
  change IntegralRows.row (diff q i) x = _
  rw [IntegralRows.row_apply,Fin.sum_univ_one,diff,map_sub,IntegralRows.eval_of,map_one]
  rfl

theorem injective [Infinite G] (hq : Function.Surjective q) :
    Function.Injective (op (diff q)) := by
  intro x y h
  ext i : 1
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  apply Regular.coboundary_injective q hq
  funext j
  exact (apply_diff q x j).symm.trans (by rw [h,apply_diff])

theorem support [Infinite G] (hq : Function.Surjective q) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ t ∂FoxSpectral.law (diff q), t ∈ Ioc 0 B := by
  obtain ⟨B,hB,h⟩ := GramMoments.support (op (diff q)) (FoxSpectral.basis G 1)
  have hp : ∀ᵐ t ∂FoxSpectral.law (diff q), 0 < t := by
    rw [FoxSpectral.law,ColumnCut.measure,Fin.sum_univ_one]
    exact positiveSupport _ (injective q hq) _
  refine ⟨B,hB,?_⟩
  filter_upwards [hp,h] with t ht hs
  exact ⟨ht,hs.2⟩

end
end Microstates.DifferenceSpectrum
