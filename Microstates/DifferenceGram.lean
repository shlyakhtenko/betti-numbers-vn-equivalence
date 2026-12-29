import Microstates.DifferenceSpectrum
import Microstates.SoficGram

namespace Microstates.DifferenceGram
open Complementation DifferenceSpectrum PositiveMatrix MeasureTheory FunctionalCutoff
open scoped InnerProductSpace
noncomputable section
variable {G : Type} [Group G] {m : ℕ} (q : FreeGroup (Fin m) →* G)

def delta (h : G) : W G 1 := PiLp.single 2 0 (groupDelta h)

theorem mass : (∫ t, t ^ (0 : ℕ) ∂FoxSpectral.law (diff q)) = 1 := by
  rw [FoxSpectral.law,GramMoments.moment,Fin.sum_univ_one,pow_zero]
  simp [FoxSpectral.basis,inner_self_eq_norm_sq_to_K,PiLp.norm_single,groupDelta_norm]

theorem step (h : G) :
    gram (op (diff q)) (delta h) =
      ∑ i, (delta h + delta h - delta (q (FreeGroup.of i) * h) -
        delta ((q (FreeGroup.of i))⁻¹ * h)) := by
  classical
  ext j : 1
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rw [delta,← Blocks.block_apply,SoficGram.formula,ContinuousLinearMap.sum_apply]
  let p : W G 1 →L[ℂ] GroupHilbert G := PiLp.proj 2 (fun _ : Fin 1 => GroupHilbert G) 0
  change _ = p (∑ i, (PiLp.single 2 0 (groupDelta h) + PiLp.single 2 0 (groupDelta h) -
    delta (q (FreeGroup.of i) * h) - delta ((q (FreeGroup.of i))⁻¹ * h)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sub,map_add,delta]
  simp only [p,PiLp.proj_apply,PiLp.single_eq_same]
  rw [diff,map_sub,IntegralRows.eval_of,map_one,star_sub,star_one,
    ContinuousLinearMap.star_eq_adjoint,leftRegularOperator_adjoint,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,
    map_sub]
  change leftRegular _ (leftRegular _ (groupDelta h)) - leftRegular _ (groupDelta h) -
    (leftRegular _ (groupDelta h) - groupDelta h) = _
  rw [← leftRegular_mul,inv_mul_cancel,leftRegular_one,leftRegular_delta,leftRegular_delta]
  abel

end
end Microstates.DifferenceGram
