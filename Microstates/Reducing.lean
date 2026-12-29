import Microstates.Blocks
import Microstates.Coefficients

/-! A closed subspace invariant under the diagonal commutant has its projection in
the finite amplification of the group von Neumann algebra. -/
namespace Microstates.Reducing

open Complementation WithLp Blocks
variable {G F : Type*} [Group G]
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)
local notation "Comm" => Set.centralizer (groupStarAlgebra G : Set Op)

theorem star_mem_comm {T : Op} (hT : T ∈ Comm) : star T ∈ Comm := by
  intro a ha
  have h := congrArg star (hT (star a) (star_mem ha))
  simpa only [star_mul, star_star] using h.symm

noncomputable def diag (T : Op) (x : W) : W := toLp 2 fun i => T (x i)

omit [Group G] in
theorem diag_single [DecidableEq F] (T : Op) (j : F) (v : GroupHilbert G) :
    diag T (PiLp.single 2 j v : W) = PiLp.single 2 j (T v) := by
  apply PiLp.ext
  intro i
  simp only [diag, ofLp_toLp, PiLp.single_apply]
  split <;> simp

variable [Fintype F]

omit [Group G] in
theorem inner_diag (T : Op) (x y : W) :
    inner ℂ (diag T x) y = inner ℂ x (diag (star T) y) := by
  simp only [PiLp.inner_apply, diag, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

variable (K : Submodule ℂ (PiLp 2 (fun _ : F => GroupHilbert G))) [K.HasOrthogonalProjection]
  (hK : ∀ T ∈ Set.centralizer (groupStarAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)), ∀ x ∈ K, diag T x ∈ K)
include hK

theorem commute {T : Op} (hT : T ∈ Comm) (x : W) :
    K.starProjection (diag T x) = diag T (K.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hK T hT _ (K.starProjection_apply_mem x))
  intro y hy
  have hd : diag T x - diag T (K.starProjection x) = diag T (x - K.starProjection x) := by
    apply PiLp.ext
    intro i
    exact (map_sub T _ _).symm
  rw [hd, inner_diag]
  exact Submodule.starProjection_inner_eq_zero x _ (hK _ (star_mem_comm hT) _ hy)

/-- The bicommutant argument needs only invariance under the commutant of the
group algebra. It avoids any identification of that commutant with a right action. -/
theorem block_mem (i j : F) :
    block K.starProjection i j ∈ groupVonNeumannAlgebra G := by
  classical
  change block K.starProjection i j ∈ (groupVonNeumannAlgebra G : Set Op)
  rw [groupVonNeumannAlgebra_coe]
  intro T hT
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, block_apply, block_apply]
  have h := commute K hK hT (PiLp.single 2 j v)
  rw [diag_single] at h
  exact congrArg (fun z : W => z i) h.symm

end Microstates.Reducing
