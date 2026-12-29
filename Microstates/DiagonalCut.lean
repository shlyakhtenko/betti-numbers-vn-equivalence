import Microstates.RangeTrace
import Mathlib.Analysis.Normed.Group.Indicator

/-!
# Diagonal cut projections on the amplified regular Hilbert space

A subset of the group specifies the coordinates retained in every row. Intersection
corresponds to multiplication and the translations of a cut are again diagonal cuts.
No finiteness assumption on the group or the subset is needed.
-/

namespace Microstates.DiagonalCut

open Complementation RangeTrace
open scoped InnerProductSpace

noncomputable section

variable {G : Type*}
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)

/-- Multiplication by the indicator of S on a single copy of ℓ²(G). -/
def mask (S : Set G) : Op := by
  let f : GroupHilbert G →ₗ[ℂ] GroupHilbert G :=
    { toFun := fun x => ⟨S.indicator x, (lp.memℓp x).mono' (norm_indicator_le_norm_self (s := S) x)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext g
        change S.indicator (⇑(x + y)) g = S.indicator x g + S.indicator y g
        by_cases hg : g ∈ S <;> simp [hg]
        rfl
      map_smul' := by
        intro a x
        apply lp.ext
        funext g
        change S.indicator (⇑(a • x)) g = a • S.indicator x g
        by_cases hg : g ∈ S <;> simp [hg] }
  refine f.mkContinuous 1 fun x => ?_
  rw [one_mul]
  exact lp.norm_mono (by norm_num) (fun g => norm_indicator_le_norm_self (s := S) x g)

theorem mask_apply (S : Set G) (x : GroupHilbert G) (g : G) :
    mask S x g = S.indicator x g := rfl

theorem mask_inner (S : Set G) (x y : GroupHilbert G) :
    ⟪mask S x, y⟫_ℂ = ⟪x, mask S y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro g
  by_cases hg : g ∈ S <;> simp [mask_apply, hg]

theorem mask_delta (S : Set G) (g : G) :
    mask S (groupDelta g) = S.indicator groupDelta g := by
  classical
  apply lp.ext
  funext h
  by_cases hh : h = g
  · subst h
    by_cases hg : g ∈ S <;> simp [mask_apply, hg]
    rfl
  · by_cases hg : g ∈ S <;> by_cases hs : h ∈ S <;>
      simp [mask_apply, hg, hs, groupDelta_eq_single, hh]
    all_goals rfl

variable (F : Type*)
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)

/-- The same cut in every row of the amplified regular representation. -/
def projection (S : Set G) : M := diagMap F (mask S)

theorem projection_apply (S : Set G) (x : W) (i : F) (g : G) :
    projection F S x i g = S.indicator (x i) g := rfl

theorem projection_apply_of_mem {S : Set G} {g : G} (hg : g ∈ S) (x : W) (i : F) :
    projection F S x i g = x i g := Set.indicator_of_mem hg _

theorem projection_apply_of_notMem {S : Set G} {g : G} (hg : g ∉ S) (x : W) (i : F) :
    projection F S x i g = 0 := Set.indicator_of_notMem hg _

theorem projection_mul (S T : Set G) :
    projection F S * projection F T = projection F (S ∩ T) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  apply lp.ext
  funext g
  by_cases hs : g ∈ S <;> by_cases ht : g ∈ T <;>
    simp [ContinuousLinearMap.mul_apply, projection_apply, hs, ht]

theorem projection_compl [Fintype F] (S : Set G) :
    projection F Sᶜ = (1 : M) - projection F S := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  apply lp.ext
  funext g
  change Sᶜ.indicator (x i) g = x i g - S.indicator (x i) g
  by_cases hg : g ∈ S <;> simp [hg]

theorem commute (S T : Set G) : Commute (projection F S) (projection F T) := by
  rw [Commute, SemiconjBy, projection_mul, projection_mul, Set.inter_comm]

theorem idempotent (S : Set G) : IsIdempotentElem (projection F S) := by
  rw [IsIdempotentElem, projection_mul, Set.inter_self]

/-- The range consists exactly of tuples supported on S. -/
theorem mem_range_iff (S : Set G) (x : W) :
    x ∈ (projection F S).range ↔ ∀ i g, g ∉ S → x i g = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i g hg
    exact projection_apply_of_notMem F hg y i
  · intro hx
    refine ⟨x, ?_⟩
    change projection F S x = x
    apply PiLp.ext
    intro i
    apply lp.ext
    funext g
    by_cases hg : g ∈ S
    · exact projection_apply_of_mem F hg x i
    · exact (projection_apply_of_notMem F hg x i).trans (hx i g hg).symm

section Amplification

variable [Fintype F]

theorem selfAdjoint (S : Set G) : IsSelfAdjoint (projection F S) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => mask_inner S (x i) (y i)

theorem isStarProjection (S : Set G) : IsStarProjection (projection F S) :=
  ⟨idempotent F S, selfAdjoint F S⟩

theorem norm_le (S : Set G) : ‖projection F S‖ ≤ 1 := (isStarProjection F S).norm_le

end Amplification

theorem projection_single [DecidableEq F] (S : Set G) (i : F) (g : G) :
    projection F S (PiLp.single 2 i (groupDelta g)) =
      S.indicator (fun h => PiLp.single 2 i (groupDelta h)) g := by
  change Reducing.diag (mask S) _ = _
  rw [Reducing.diag_single, mask_delta]
  by_cases hg : g ∈ S <;> simp [hg]

variable [Group G]

/-- Right translation acts on functions by evaluating at h * g. -/
theorem conjugate_right (g : G) (S : Set G) :
    diagMap F (rightRegularOperator g) * projection F S * diagMap F (rightRegularOperator g⁻¹) =
      projection F ((fun h => h * g) ⁻¹' S) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  apply lp.ext
  funext h
  change rightRegular g (mask S (rightRegular g⁻¹ (x i))) h = _
  by_cases hs : h * g ∈ S <;> simp [rightRegular_apply, mask_apply, projection_apply, hs]

/-- Left translation sends S to its left translate gS. -/
theorem conjugate_left (g : G) (S : Set G) :
    diagMap F (leftRegularOperator g) * projection F S * diagMap F (leftRegularOperator g⁻¹) =
      projection F ((fun h => g⁻¹ * h) ⁻¹' S) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  apply lp.ext
  funext h
  change leftRegular g (mask S (leftRegular g⁻¹ (x i))) h = _
  by_cases hs : g⁻¹ * h ∈ S <;> simp [leftRegular_apply, mask_apply, projection_apply, hs]

/-- The diagonal vector functional at the identity only sees whether the identity
belongs to the cut. The cut itself need not lie in the group von Neumann algebra. -/
theorem tr_projection_mul [Fintype F] (S : Set G) (A : M) :
    MatrixTrace.tr (projection F S * A) = S.indicator (fun _ => MatrixTrace.tr A) 1 := by
  classical
  by_cases hs : (1 : G) ∈ S <;>
    simp [MatrixTrace.tr, groupVectorFunctional, groupDelta_inner, Blocks.block_apply,
      ContinuousLinearMap.mul_apply, projection_apply, hs]

theorem tr_projection [Fintype F] (S : Set G) :
    MatrixTrace.tr (projection F S) = S.indicator (fun _ => (Fintype.card F : ℝ)) 1 := by
  simpa only [mul_one, MatrixTrace.tr_one] using tr_projection_mul F S 1

end

end Microstates.DiagonalCut
