import Microstates.MatrixTrace
import Microstates.Reducing
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Support of a positive matrix in the averaging argument

The support is the orthogonal projection onto the complement of the kernel.
Its order bounds can be checked on the kernel. For a matrix over the group
von Neumann algebra, invariance of the kernel under the diagonal commutant
puts the support in the same algebra.
-/

namespace Microstates.Support

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B P : H →L[ℂ] H}

/-- The right support projection of a bounded operator. -/
noncomputable def projection (A : H →L[ℂ] H) : H →L[ℂ] H :=
  A.kerᗮ.starProjection

theorem projection_isStar (A : H →L[ℂ] H) : IsStarProjection (projection A) :=
  isStarProjection_starProjection

theorem ker_projection (A : H →L[ℂ] H) : (projection A).ker = A.ker := by
  rw [projection, Submodule.ker_starProjection, Submodule.orthogonal_orthogonal_eq_closure,
    A.isClosed_ker.submodule_topologicalClosure_eq]

theorem projection_eq_zero_iff (A : H →L[ℂ] H) (x : H) :
    projection A x = 0 ↔ A x = 0 := by
  change x ∈ (projection A).ker ↔ x ∈ A.ker
  rw [ker_projection]

/-- Compressing the bound B ≤ 1 by a projection fixing B gives B ≤ P. -/
theorem le_of_mul_eq (hB : 0 ≤ B) (h1 : B ≤ 1) (hP : IsStarProjection P)
    (hm : B * P = B) : B ≤ P := by
  have hm' : P * B = B := by
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hB.star_eq] using congrArg star hm
  have h := hP.isSelfAdjoint.conjugate_le_conjugate h1
  rwa [hm', hm, mul_one, hP.isIdempotentElem.eq] at h

/-- A positive operator dominated by a projection has support beneath that projection. -/
theorem projection_le (hA : 0 ≤ A) (hle : A ≤ P) (hP : IsStarProjection P) :
    projection A ≤ P := by
  apply le_of_mul_eq (projection_isStar A).nonneg (projection_isStar A).le_one hP
  have hm := (hP.mul_right_and_mul_left_of_nonneg_of_le hA hle).1
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply, ← sub_eq_zero, ← map_sub, projection_eq_zero_iff,
    map_sub, ← ContinuousLinearMap.mul_apply, hm, sub_self]

/-- An operator vanishing on the kernel factors through the support. -/
theorem mul_projection (hker : ∀ x, A x = 0 → B x = 0) : B * projection A = B := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply, ← sub_eq_zero, ← map_sub]
  apply hker
  rw [← projection_eq_zero_iff, map_sub, ← ContinuousLinearMap.mul_apply,
    (projection_isStar A).isIdempotentElem.eq, sub_self]

theorem le_projection_of_le_one (hB : 0 ≤ B) (h1 : B ≤ 1)
    (hker : ∀ x, A x = 0 → B x = 0) : B ≤ projection A :=
  le_of_mul_eq hB h1 (projection_isStar A) (mul_projection hker)

/-- This is the bound for each positive summand of the dyadic average. -/
theorem le_projection (hB : 0 ≤ B) (hle : B ≤ P) (hP : IsStarProjection P)
    (hker : ∀ x, A x = 0 → B x = 0) : B ≤ projection A :=
  le_projection_of_le_one hB (hle.trans hP.le_one) hker

end Hilbert

section Matrix

open Complementation Blocks MatrixTrace

variable {F G : Type*} [Fintype F] [Group G]
local notation "D" => PiLp 2 (fun _ : F ↦ GroupHilbert G)
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)
variable {A : PiLp 2 (fun _ : F ↦ GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F ↦ GroupHilbert G)}

/-- Blockwise membership implies commutation with the diagonal commutant. -/
theorem commute_diag (hA : InAlgebra A) (T : Op)
    (hT : T ∈ Set.centralizer (groupStarAlgebra G : Set Op)) (x : D) :
    A (Reducing.diag T x) = Reducing.diag T (A x) := by
  apply PiLp.ext
  intro i
  change A _ i = T (A x i)
  rw [apply_eq_sum, apply_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hb : block A i j ∈ (groupVonNeumannAlgebra G : Set Op) := hA i j
  rw [groupVonNeumannAlgebra_coe] at hb
  exact DFunLike.congr_fun (hb T hT).symm (x j)

theorem invariant_ker (hA : InAlgebra A) (T : Op)
    (hT : T ∈ Set.centralizer (groupStarAlgebra G : Set Op)) (x : D) (hx : x ∈ A.ker) :
    Reducing.diag T x ∈ A.ker := by
  change A x = 0 at hx
  change A (Reducing.diag T x) = 0
  rw [commute_diag hA T hT, hx]
  exact PiLp.ext fun i ↦ map_zero T

/-- The support belongs to the matrix algebra over L(G). -/
theorem projection_mem (hA : InAlgebra A) : InAlgebra (projection A) := by
  rw [projection, Submodule.starProjection_orthogonal']
  exact InAlgebra.one.sub (Reducing.block_mem A.ker (invariant_ker hA))

end Matrix

end Microstates.Support
