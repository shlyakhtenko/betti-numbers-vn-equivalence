import Microstates.DiagonalCut
import Microstates.StageIdentification

namespace Microstates.MeanMask
open CStarAbsorption Complementation StageIdentification StageDensity CanonicalTrace DiagonalCut
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {K : Type} [Group K]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 1500000

def cut (S : Set K) : Alg K →ₗ[ℂ] GroupHilbert K :=
  (mask S).toLinearMap.comp column

theorem norm_column (a : Alg K) :
    ‖column a‖ = ‖traceHilbertInclusion (faithfulTraceOfState (state K)) a‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  exact congrArg (fun z : ℂ => Real.sqrt z.re)
    (groupVectorFunctional_star_mul a.val a.val).symm

theorem contraction (S : Set K) (a : Alg K) :
    ‖cut S a‖ ≤ ‖traceHilbertInclusion (faithfulTraceOfState (state K)) a‖ := by
  rw [← norm_column]
  exact lp.norm_mono (by norm_num) (fun g => norm_indicator_le_norm_self (s := S) (column a) g)

theorem weight (S : Set K) (a : Alg K) :
    ⟪cut S a,cut S a⟫_ℂ = ⟪column a,mask S (column a)⟫_ℂ := by
  have e : mask S (mask S (column a)) = mask S (column a) := by
    apply lp.ext
    funext g
    by_cases h : g ∈ S <;> simp [mask_apply,h]
  exact (mask_inner S _ _).trans (congrArg (inner ℂ (column a)) e)

theorem sum (S T : Set K) (h : Disjoint S T) (a : Alg K) :
    ‖cut (S ∪ T) a‖ ^ 2 = ‖cut S a‖ ^ 2 + ‖cut T a‖ ^ 2 := by
  have e : mask (S ∪ T) (column a) = mask S (column a) + mask T (column a) := by
    apply lp.ext
    funext g
    exact congrFun (Set.indicator_union_of_disjoint h (column a)) g
  simp only [← inner_self_eq_norm_sq (𝕜 := ℂ),weight,e,inner_add_right,map_add]

theorem shift (S : Set K) (k : K) (a : Alg K) :
    ‖cut ((k * ·) ⁻¹' S) a‖ = ‖cut S ((regular K k).val * a)‖ := by
  have e : leftRegular k (cut ((k * ·) ⁻¹' S) a) = cut S ((regular K k).val * a) := by
    apply lp.ext
    funext g
    change leftRegular k (mask _ (column a)) g = mask S (leftRegular k (column a)) g
    by_cases h : g ∈ S <;> simp [mask_apply,leftRegular_apply,h]
  rw [← e,LinearIsometryEquiv.norm_map]

end
end Microstates.MeanMask
