import Microstates.DiagonalCut
import Microstates.PowerLimit
import Microstates.CutAction
import Microstates.Kernel

/-!
# The intersection projection for the covariant cut

The closed subspace consists of vectors fixed by P and supported on the cut in
each row. Its orthogonal projection is a strong limit of powers of a compression.
Simultaneous translation of the two group positions then gives covariance.
-/

namespace Microstates.CutIntersection
open Complementation ContinuousLinearMap RangeTrace MatrixTrace Reality Filter Topology
open scoped ComplexConjugate

noncomputable section
variable {F G Ω : Type*} [Fintype F] [Group G] [MeasurableSpace Ω]
local notation "W" => PiLp 2 (fun _ : F ↦ GroupHilbert G)
local notation "M" => (W →L[ℂ] W)
variable (P : PiLp 2 (fun _ : F ↦ GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F ↦ GroupHilbert G))
  (a : CutAction.Data G Ω) (ω : Ω)

def cut (F : Type*) (a : CutAction.Data G Ω) (ω : Ω) :
    PiLp 2 (fun _ : F ↦ GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F ↦ GroupHilbert G) :=
  DiagonalCut.projection F {k | ω ∈ a.S k}

def space : Submodule ℂ W := (1 - P).ker ⊓ (1 - cut F a ω).ker


theorem mem_space (x : W) :
    x ∈ space P a ω ↔ P x = x ∧ cut F a ω x = x := by
  change (1 - P) x = 0 ∧ (1 - cut F a ω) x = 0 ↔ _
  simp only [sub_apply, one_apply, sub_eq_zero]
  exact and_congr eq_comm eq_comm

theorem closed : IsClosed (space P a ω : Set W) :=
  (1 - P).isClosed_ker.inter (1 - cut F a ω).isClosed_ker

local instance hasProjection : (space P a ω).HasOrthogonalProjection := by
  letI : CompleteSpace (space P a ω) := (closed P a ω).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Projection onto the common fixed space. -/
def Q : M := (space P a ω).starProjection

theorem isStarProjection : IsStarProjection (Q P a ω) := isStarProjection_starProjection

theorem cut_isStarProjection : IsStarProjection (cut F a ω) :=
  DiagonalCut.isStarProjection _ _

theorem fixed_iff (x : W) :
    Q P a ω x = x ↔ P x = x ∧ cut F a ω x = x :=
  Submodule.starProjection_eq_self_iff.trans (mem_space P a ω x)

theorem fixed_apply (x : W) :
    P (Q P a ω x) = Q P a ω x ∧ cut F a ω (Q P a ω x) = Q P a ω x :=
  (mem_space P a ω _).mp ((space P a ω).starProjection_apply_mem x)

theorem P_mul_Q : P * Q P a ω = Q P a ω :=
  ContinuousLinearMap.ext fun x ↦ (fixed_apply P a ω x).1

theorem cut_mul_Q : cut F a ω * Q P a ω = Q P a ω :=
  ContinuousLinearMap.ext fun x ↦ (fixed_apply P a ω x).2

theorem Q_mul_P (hP : IsStarProjection P) : Q P a ω * P = Q P a ω := by
  simpa only [star_mul, hP.isSelfAdjoint.star_eq, (isStarProjection P a ω).isSelfAdjoint.star_eq]
    using congrArg star (P_mul_Q P a ω)

theorem Q_mul_cut : Q P a ω * cut F a ω = Q P a ω := by
  simpa only [star_mul, (cut_isStarProjection (F := F) a ω).isSelfAdjoint.star_eq,
    (isStarProjection P a ω).isSelfAdjoint.star_eq] using congrArg star (cut_mul_Q P a ω)

/-- Each coefficient is supported on the overlap of the two translated cuts. -/
theorem block_zero_of_notMem (i j : F) (k h : G) (hn : ω ∉ a.S k ∩ a.S h) :
    Blocks.block (Q P a ω) i j (groupDelta h) k = 0 := by
  classical
  by_cases hk : ω ∈ a.S k
  · have hh : ω ∉ a.S h := fun hs ↦ hn ⟨hk, hs⟩
    rw [← Q_mul_cut P a ω, Blocks.block_apply, mul_apply, cut, DiagonalCut.projection_single]
    simp [hh]
    rfl
  · rw [← cut_mul_Q P a ω, Blocks.block_apply, mul_apply, cut]
    exact DiagonalCut.projection_apply_of_notMem F (S := {l | ω ∈ a.S l}) (g := k) hk _ _

theorem tendsto (hP : IsStarProjection P) (x : W) :
    Tendsto (fun n : ℕ ↦ ((P * cut F a ω * P) ^ n) x) atTop (𝓝 (Q P a ω x)) :=
  PowerLimit.tendsto_compression hP (cut_isStarProjection a ω) _ (mem_space P a ω) x

/-- Reality of the identity column implies reality of every column by translation. -/
theorem conj_block (hA : InAlgebra P) (hr : Kernel.RealEntries P) (i j : F)
    (x : GroupHilbert G) (k : G) :
    Blocks.block P i j (conjVec x) k = conj (Blocks.block P i j x k) := by
  have exp (y : GroupHilbert G) : Blocks.block P i j y k =
      ∑' g : G, y g * Blocks.block P i j (groupDelta (1 : G)) (k * g⁻¹) := by
    have h := (innerSL ℂ (groupDelta k)).hasSum
      ((Blocks.block P i j).hasSum (groupHilbert_hasSum y))
    simp only [innerSL_apply_apply, map_smul, smul_eq_mul, groupDelta_inner] at h
    rw [← h.tsum_eq]
    apply tsum_congr
    intro g
    rw [groupVonNeumann_apply_delta (hA i j) g, rightRegular_apply]
  rw [exp, exp x, Complex.conj_tsum]
  apply tsum_congr
  intro g
  rw [map_mul, Complex.conj_eq_iff_im.mpr (hr i j (k * g⁻¹)), conjVec_apply]

theorem conj_P (hA : InAlgebra P) (hr : Kernel.RealEntries P) (x : W) :
    P (conjTuple x) = conjTuple (P x) := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext k
  simp only [conjTuple_apply, conjVec_apply, Blocks.apply_eq_sum, lp.coeFn_sum, Finset.sum_apply,
    conj_block P hA hr, map_sum]

omit [Fintype F] in
theorem conj_cut (x : W) : cut F a ω (conjTuple x) = conjTuple (cut F a ω x) := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext k
  by_cases h : ω ∈ a.S k <;>
    simp [cut, DiagonalCut.projection_apply, h]

theorem invariant_conj (hA : InAlgebra P) (hr : Kernel.RealEntries P) (x : W)
    (hx : x ∈ space P a ω) : conjTuple x ∈ space P a ω := by
  rw [mem_space] at hx ⊢
  rw [conj_P P hA hr, conj_cut a ω, hx.1, hx.2]
  exact ⟨rfl, rfl⟩

theorem realEntries (hA : InAlgebra P) (hr : Kernel.RealEntries P) :
    Kernel.RealEntries (Q P a ω) := by
  classical
  intro i j k
  rw [Blocks.block_apply]
  exact starProjection_single_im _ (invariant_conj P a ω hA hr) j i k

/-- Membership in the translated cut, read back at the original point. -/
theorem mem_translate (g k : G) : a.act g ω ∈ a.S k ↔ ω ∈ a.S (k * g) := by
  change ω ∈ (a.act g ⁻¹' a.S k) ↔ _
  rw [a.cov]

omit [Fintype F] in
theorem cut_intertwine (g : G) (x : W) :
    cut F a (a.act g ω) (diagMap F (rightRegularOperator g) x) =
      diagMap F (rightRegularOperator g) (cut F a ω x) := by
  apply PiLp.ext
  intro i
  apply lp.ext
  funext k
  change DiagonalCut.mask {l | a.act g ω ∈ a.S l} (rightRegular g (x i)) k =
    rightRegular g (DiagonalCut.mask {l | ω ∈ a.S l} (x i)) k
  by_cases h : ω ∈ a.S (k * g) <;>
    simp [DiagonalCut.mask_apply, rightRegular_apply, mem_translate, h]

theorem intertwine (hP : IsStarProjection P) (hA : InAlgebra P) (g : G) (x : W) :
    Q P a (a.act g ω) (diagMap F (rightRegularOperator g) x) =
      diagMap F (rightRegularOperator g) (Q P a ω x) := by
  let R := diagMap F (rightRegularOperator g)
  have hp (y : W) : P (R y) = R (P y) :=
    (Rectangular.equivariant_iff_inAlgebra P).mpr hA _
      (rightRegularOperator_mem_groupStarCentralizer g) y
  have hc (y : W) : cut F a (a.act g ω) (R y) = R (cut F a ω y) :=
    cut_intertwine a ω g y
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto P a (a.act g ω) hP (R x))
    (R.continuous.continuousAt.tendsto.comp (tendsto P a ω hP x))
  refine Eventually.of_forall fun n ↦ ?_
  change ((P * cut F a (a.act g ω) * P) ^ n) (R x) = R (((P * cut F a ω * P) ^ n) x)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply, ih]
    simp only [mul_apply, hp, hc]

/-- Covariance under right translation of both group positions. -/
theorem covariance (hP : IsStarProjection P) (hA : InAlgebra P) (g : G)
    (i j : F) (k h : G) :
    Blocks.block (Q P a (a.act g ω)) i j (groupDelta h) k =
      Blocks.block (Q P a ω) i j (groupDelta (h * g)) (k * g) := by
  classical
  have hs : diagMap F (rightRegularOperator g)
      (PiLp.single 2 j (groupDelta (h * g))) = PiLp.single 2 j (groupDelta h) := by
    change Reducing.diag (rightRegularOperator g) _ = _
    rw [Reducing.diag_single]
    change (PiLp.single 2 j (rightRegular g (groupDelta (h * g))) : W) = _
    rw [rightRegular_delta, mul_inv_cancel_right]
  rw [Blocks.block_apply, Blocks.block_apply, ← hs, intertwine P a ω hP hA]
  exact rightRegular_apply g k _


end
end Microstates.CutIntersection
