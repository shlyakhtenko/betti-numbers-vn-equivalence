import Microstates.ProjectionIntegral
import Microstates.Admissible
import Microstates.RightCommutant
import Microstates.CutAction

/-! The density of the intersection in the group algebra.
Right covariance gives membership in the group von Neumann algebra. -/
namespace Microstates.Density
open Complementation MeasureTheory ContinuousLinearMap ProjectionIntegral Blocks MatrixTrace
open scoped InnerProductSpace
variable {G F Ω : Type*} [Group G] [Fintype F] [MeasurableSpace Ω]
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)
variable {μ : Measure Ω} {Q : Ω → PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G)} (b : Bound μ Q)

omit [Group G] in
theorem coefficient [DecidableEq F] (A : M) (i j : F) (k h : G) :
    block A i j (groupDelta h) k =
      ⟪PiLp.single 2 i (groupDelta k), A (PiLp.single 2 j (groupDelta h))⟫_ℂ := by
  rw [block_apply, ← groupDelta_inner, ← adjoint_proj_apply i, adjoint_inner_left]
  rfl

omit [Group G] in
include b in
theorem integrable_coeff (i j : F) (k h : G) :
    Integrable (fun ω => block (Q ω) i j (groupDelta h) k) μ := by
  classical
  simp_rw [coefficient]
  exact b.integrable _ _

omit [Group G] in
theorem coeff_X (i j : F) (k h : G) :
    block b.X i j (groupDelta h) k = ∫ ω, block (Q ω) i j (groupDelta h) k ∂μ := by
  classical
  simp_rw [coefficient]
  exact b.inner_X _ _

theorem real_X (hr : ∀ ω, Kernel.RealEntries (Q ω)) : Kernel.RealEntries b.X := by
  intro i j k
  rw [coeff_X]
  change RCLike.im (∫ ω, block (Q ω) i j (groupDelta 1) k ∂μ) = 0
  rw [← integral_im (integrable_coeff b i j k 1)]
  change (∫ ω, (block (Q ω) i j (groupDelta 1) k).im ∂μ) = 0
  simp only [fun ω => hr ω i j k, integral_zero]

include b in
theorem integrable_tr : Integrable (fun ω => tr (Q ω)) μ := by
  simp only [tr, groupVectorFunctional, groupDelta_inner]
  exact integrable_finsetSum _ fun i _ => (integrable_coeff b i i 1 1).re

theorem tr_X : tr b.X = ∫ ω, tr (Q ω) ∂μ := by
  simp only [tr, groupVectorFunctional, groupDelta_inner, coeff_X]
  rw [integral_finsetSum (f := fun i ω => (block (Q ω) i i (groupDelta 1) 1).re)
    Finset.univ (fun i _ => (integrable_coeff b i i 1 1).re)]
  exact Finset.sum_congr rfl fun i _ => (integral_re (integrable_coeff b i i 1 1)).symm

variable {a : CutAction.Data G Ω} (d : Bound a.μ Q)
  (cov : ∀ g ω i j k h, block (Q (a.act g ω)) i j (groupDelta h) k =
     block (Q ω) i j (groupDelta (h * g)) (k * g))

include cov in
theorem inAlgebra : InAlgebra d.X := by
  intro i j
  apply RightCommutant.mem_iff_delta.mpr
  intro g
  apply lp.ext
  funext k
  rw [rightRegular_apply, coeff_X, coeff_X]
  have h := (integrable_coeff d i j (k * g⁻¹) 1).aestronglyMeasurable
  have e := integral_map (a.preserves g).measurable.aemeasurable
    (f := fun ω => block (Q ω) i j (groupDelta 1) (k * g⁻¹))
    (by rw [(a.preserves g).map_eq]; exact h)
  rw [(a.preserves g).map_eq] at e
  simpa only [cov, inv_mul_cancel_right, one_mul] using e.symm

include cov in
theorem admissible {P : M} (hp : IsStarProjection P) (h : ∀ ω, Q ω * P = Q ω)
    (hr : ∀ ω, Kernel.RealEntries (Q ω)) : d.X ∈ Admissible.matrices P :=
  ⟨inAlgebra d cov, real_X d hr, d.nonneg, d.le_projection hp h⟩

end Microstates.Density
