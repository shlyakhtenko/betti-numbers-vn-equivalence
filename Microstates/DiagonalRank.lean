import Microstates.MatrixLimit
import Microstates.Rank

/-! The lower bound in Theorem C needs only the diagonal orbit inside the
velocity bimodule. Its projection at the noise vectors dominates the rank. -/
namespace Microstates.DiagonalRank
open Complementation Blocks MatrixTrace MatrixLimit ContinuousLinearMap
open scoped InnerProductSpace
variable {F G H : Type*} [Fintype F] [DecidableEq F] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
variable (A : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G))
  (L : PiLp 2 (fun _ : F => GroupHilbert G) →ₗᵢ[ℂ] H) (K : Submodule ℂ H)
  [K.HasOrthogonalProjection]
  (ha : 0 ≤ A)
  (horbit : ∀ (i : F) (g : G), L (A (PiLp.single 2 i (groupDelta g))) ∈ K)

include ha horbit in
theorem support (x : W) : L (Support.projection A x) ∈ K := by
  have h : A.kerᗮ = A.range.topologicalClosure := by
    have e := A.orthogonal_ker
    rw [← star_eq_adjoint, ha.isSelfAdjoint.star_eq] at e
    exact e
  have closed : IsClosed (K : Set H) := by
    have eq : (K : Set H) = {y | K.starProjection y = y} := by
      ext y
      exact Submodule.starProjection_eq_self_iff.symm
    rw [eq]
    exact isClosed_eq K.starProjection.continuous continuous_id
  have sub : A.range.topologicalClosure ≤ K.comap L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    swap
    · exact closed.preimage L.continuous
    rintro _ ⟨y,rfl⟩
    have inc : Submodule.span ℂ (basisSet F G) ≤
        K.comap (L.toLinearMap.comp A.toLinearMap) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,g,rfl⟩
      exact horbit i g
    exact (dense_basis F G).induction (P := fun z => L (A z) ∈ K)
      (fun _ hz => inc hz) (closed.preimage (L.continuous.comp A.continuous)) y
  exact sub (h ▸ A.kerᗮ.starProjection_apply_mem x)

include ha horbit in
theorem weight (x : W) :
    (⟪x, Support.projection A x⟫_ℂ).re ≤ ‖K.starProjection (L x)‖ ^ 2 := by
  let y := Support.projection A x
  have e : ⟪x,y⟫_ℂ = ⟪y,y⟫_ℂ := by
    exact sub_eq_zero.mp (by rw [← inner_sub_left]; exact
      A.kerᗮ.starProjection_inner_eq_zero x _ (A.kerᗮ.starProjection_apply_mem x))
  have f : ⟪L x,L y⟫_ℂ = ⟪K.starProjection (L x),L y⟫_ℂ := by
    rw [← sub_eq_zero, ← inner_sub_left]
    exact K.starProjection_inner_eq_zero _ _ (support A L K ha horbit x)
  have b := (Complex.re_le_norm _).trans (norm_inner_le_norm (K.starProjection (L x)) (L y))
  have d : (⟪y,y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← f, L.inner_map_map, e, d, L.norm_map] at b
  rw [e, d]
  by_cases z : ‖y‖ = 0
  · rw [z, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [sq] at b
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_right b
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))) 2

include ha horbit in
theorem lower :
    Rank.rank A ≤ ∑ i : F, ‖K.starProjection (L (PiLp.single 2 i (groupDelta (1 : G))))‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  have h := weight A L K ha horbit (PiLp.single 2 i (groupDelta (1 : G)))
  rw [← adjoint_proj_apply i, adjoint_inner_left] at h
  rw [groupVectorFunctional, ← adjoint_proj_apply i]
  exact h

end Microstates.DiagonalRank
