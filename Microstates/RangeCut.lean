import Microstates.CutTrace
import Microstates.CutIntersection

/-!
# Initial and final projections for the cut relator matrix

Cutting the domain removes the intersection with the kernel from the initial
projection. Finite support of the matrix entries confines the final projection
to the union of the corresponding translated cuts.
-/

namespace Microstates.RangeCut

open Complementation ContinuousLinearMap CutNorm
open scoped InnerProductSpace

noncomputable section

variable {F I G Ω : Type*} [Group G] [Fintype F] [Fintype I] [MeasurableSpace Ω]
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "HI" => PiLp 2 (fun _ : I => GroupHilbert G)
variable (J : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : I => GroupHilbert G))
    (a : CutAction.Data G Ω)

/-- Final projection of the full matrix. -/
def R : HI →L[ℂ] HI := J.range.topologicalClosure.starProjection

/-- Final projection of the matrix restricted to the cut. -/
def D (ω : Ω) : HI →L[ℂ] HI := (J.comp (diag a F ω)).range.topologicalClosure.starProjection

omit [Group G] [Fintype F] in
theorem R_isStar : IsStarProjection (R J) := isStarProjection_starProjection

theorem D_isStar (ω : Ω) : IsStarProjection (D J a ω) := isStarProjection_starProjection

theorem R_mul_D (ω : Ω) : R J * D J a ω = D J a ω := by
  have hsub : (J.comp (diag a F ω)).range ≤ J.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨diag a F ω x, rfl⟩
  apply ContinuousLinearMap.ext
  intro x
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.topologicalClosure_mono hsub
    ((J.comp (diag a F ω)).range.topologicalClosure.starProjection_apply_mem x))

/-- The initial space is the cut space orthogonal to its intersection with the kernel. -/
theorem initial (ω : Ω) :
    (J.comp (diag a F ω)).kerᗮ.starProjection =
      diag a F ω - CutIntersection.Q J.ker.starProjection a ω := by
  let p := diag a F ω
  let Q := CutIntersection.Q J.ker.starProjection a ω
  have hp : IsStarProjection p := DiagonalCut.isStarProjection _ _
  have hQ : IsStarProjection Q := CutIntersection.isStarProjection _ _ _
  have hpQ : p * Q = Q := CutIntersection.cut_mul_Q _ _ _
  have hQp : Q * p = Q := CutIntersection.Q_mul_cut _ _ _
  have hstar := hQ.sub_of_mul_eq_right hp hpQ
  have hj (x : HF) : J (Q x) = 0 := Submodule.starProjection_eq_self_iff.mp
    (CutIntersection.fixed_apply J.ker.starProjection a ω x).1
  have hker : (J.comp p).ker = (p - Q).ker := by
    apply Submodule.ext
    intro x
    change J (p x) = 0 ↔ (p - Q) x = 0
    rw [sub_apply, sub_eq_zero]
    constructor
    · intro hx
      have hQx : Q (p x) = p x :=
        (CutIntersection.fixed_iff J.ker.starProjection a ω (p x)).mpr
          ⟨Submodule.starProjection_eq_self_iff.mpr (show p x ∈ J.ker from hx),
            DFunLike.congr_fun hp.isIdempotentElem.eq x⟩
      exact hQx.symm.trans (DFunLike.congr_fun hQp x)
    · intro h
      rw [h]
      exact hj x
  obtain ⟨U, hU, hu⟩ := isStarProjection_iff_eq_starProjection.mp hstar
  change (J.comp p).kerᗮ.starProjection = p - Q
  refine Eq.trans ?_ hu.symm
  apply Submodule.starProjection_inj.mpr
  rw [hker, hu, Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]

variable (Y : Finset G) (hJ : ∀ i j, Rectangular.entry J i j ∈ groupVonNeumannAlgebra G)
    (hs : ∀ i j g, g ∉ Y → Rectangular.entry J i j (groupDelta (1 : G)) g = 0)

include hJ hs in
omit [Fintype I] in
/-- At position k only the input positions g⁻¹k for g in Y contribute. -/
theorem apply_vanish (ω : Ω) (k : G) (hmiss : ∀ g ∈ Y, ω ∉ a.S (g⁻¹ * k))
    (y : HF) (i : I) : J (diag a F ω y) i k = 0 := by
  rw [Rectangular.apply_eq_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have he := (innerSL ℂ (groupDelta k)).hasSum
    ((Rectangular.entry J i j).hasSum (groupHilbert_hasSum (diag a F ω y j)))
  simp only [innerSL_apply_apply, groupDelta_inner, map_smul, smul_eq_mul] at he
  rw [← he.tsum_eq]
  refine Eq.trans (b := ∑' _ : G, (0 : ℂ)) (tsum_congr ?_) (by simp)
  intro h
  rw [groupVonNeumann_apply_delta (hJ i j) h, rightRegular_apply]
  by_cases hg : k * h⁻¹ ∈ Y
  · have hn : ω ∉ a.S h := by simpa using hmiss (k * h⁻¹) hg
    exact mul_eq_zero_of_left
      (DiagonalCut.projection_apply_of_notMem F (S := {l | ω ∈ a.S l}) (g := h) hn y j) _
  · rw [hs i j _ hg, mul_zero]

include hJ hs in
/-- Common kernel containment for the compressed join estimate. -/
theorem kernel (ω : Ω) (x : HI) (hx : ∀ g ∈ Y, CutTrace.translate a I ω g x = 0) :
    D J a ω x = 0 := by
  rw [D, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_closure]
  rintro _ ⟨y, rfl⟩
  change ⟪J (diag a F ω y), x⟫_ℂ = 0
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [lp.inner_eq_tsum]
  refine Eq.trans (b := ∑' _ : G, (0 : ℂ)) (tsum_congr ?_) (by simp)
  intro k
  by_cases hk : ∃ g ∈ Y, ω ∈ a.S (g⁻¹ * k)
  · obtain ⟨g, hg, hw⟩ := hk
    have h : x i k = 0 := by
      have ht : CutTrace.translate a I ω g x i k = x i k :=
        DiagonalCut.projection_apply_of_mem I (S := {l | ω ∈ a.S (g⁻¹ * l)}) (g := k) hw x i
      rw [← ht, hx g hg]
      rfl
    rw [h, inner_zero_right]
  · have hmiss : ∀ g ∈ Y, ω ∉ a.S (g⁻¹ * k) := fun g hg hw => hk ⟨g, hg, hw⟩
    rw [apply_vanish J a Y hJ hs ω k hmiss y i, inner_zero_left]

end

end Microstates.RangeCut
