import Microstates.Coefficients
import Microstates.Blocks
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The unnormalized matrix trace over the group von Neumann algebra

The real part of the diagonal vector functional is defined on all operators on the
finite Hilbert direct sum. Its cyclicity and faithfulness use membership in the
matrix algebra over L(G).
-/

namespace Microstates.MatrixTrace

open Complementation Blocks

variable {F G : Type*} [Fintype F] [Group G]
local notation "D" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (D →L[ℂ] D)

/-- Membership is imposed on each matrix block. -/
def InAlgebra (A : M) : Prop := ∀ i j, block A i j ∈ groupVonNeumannAlgebra G

/-- The real part of the product of the unnormalized matrix trace and the group trace. -/
noncomputable def tr (A : M) : ℝ := ∑ i, (groupVectorFunctional (block A i i)).re

variable {A B : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ]
  PiLp 2 (fun _ : F => GroupHilbert G)}

theorem InAlgebra.zero : InAlgebra (0 : M) := by
  intro i j
  rw [block_zero]
  exact (groupVonNeumannAlgebra G).toStarSubalgebra.zero_mem

theorem InAlgebra.one : InAlgebra (1 : M) := by
  classical
  intro i j
  rw [block_one]
  split
  · exact (groupVonNeumannAlgebra G).toStarSubalgebra.one_mem
  · exact (groupVonNeumannAlgebra G).toStarSubalgebra.zero_mem

theorem InAlgebra.add (hA : InAlgebra A) (hB : InAlgebra B) : InAlgebra (A + B) := by
  intro i j
  rw [block_add]
  exact (groupVonNeumannAlgebra G).toStarSubalgebra.add_mem (hA i j) (hB i j)

theorem InAlgebra.sub (hA : InAlgebra A) (hB : InAlgebra B) : InAlgebra (A - B) := by
  intro i j
  rw [block_sub]
  exact (groupVonNeumannAlgebra G).toStarSubalgebra.sub_mem (hA i j) (hB i j)

theorem InAlgebra.mul (hA : InAlgebra A) (hB : InAlgebra B) : InAlgebra (A * B) := by
  intro i j
  rw [block_mul]
  change _ ∈ (groupVonNeumannAlgebra G).toStarSubalgebra
  exact sum_mem fun k _ => (groupVonNeumannAlgebra G).toStarSubalgebra.mul_mem (hA i k) (hB k j)

theorem InAlgebra.smul (hA : InAlgebra A) (a : ℂ) : InAlgebra (a • A) := by
  intro i j
  rw [block_smul]
  exact (groupVonNeumannAlgebra G).toStarSubalgebra.smul_mem (hA i j) a

theorem InAlgebra.star (hA : InAlgebra A) : InAlgebra (star A) := by
  intro i j
  rw [block_star]
  change _ ∈ (groupVonNeumannAlgebra G).toStarSubalgebra
  exact star_mem (show block A j i ∈ (groupVonNeumannAlgebra G).toStarSubalgebra from hA j i)

@[simp] theorem tr_zero : tr (0 : M) = 0 := by
  simp [tr, block_zero, groupVectorFunctional]

@[simp] theorem tr_one : tr (1 : M) = Fintype.card F := by
  classical
  simp [tr, block_one, groupVectorFunctional_one]

theorem tr_add (A B : M) : tr (A + B) = tr A + tr B := by
  simp only [tr, block_add, groupVectorFunctional_add, Complex.add_re, Finset.sum_add_distrib]

theorem tr_sub (A B : M) : tr (A - B) = tr A - tr B := by
  rw [eq_sub_iff_add_eq, ← tr_add, sub_add_cancel]

theorem tr_nonneg (h : 0 ≤ A) : 0 ≤ tr A := by
  unfold tr
  refine Finset.sum_nonneg fun i _ => ?_
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive A).mp h
  exact (hp.conj_adjoint (PiLp.proj 2 (fun _ : F => GroupHilbert G) i)).re_inner_nonneg_right
    (groupDelta (1 : G))

theorem tr_mono (h : A ≤ B) : tr A ≤ tr B := by
  rw [← sub_nonneg, ← tr_sub]
  exact tr_nonneg (sub_nonneg.mpr h)

theorem tr_mul (A B : M) :
    tr (A * B) = ∑ i, ∑ j, (groupVectorFunctional (block A i j * block B j i)).re := by
  simp only [tr, block_mul, ← groupVectorFunctionalCLM_apply, map_sum, Complex.re_sum]

theorem tr_mul_comm (hA : InAlgebra A) (hB : InAlgebra B) : tr (A * B) = tr (B * A) := by
  rw [tr_mul, tr_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => congrArg Complex.re (groupVectorFunctional_tracial
      (hA i j) (hB j i))

theorem tr_star_mul_self (A : M) :
    tr (star A * A) = ∑ j, ∑ i, ‖block A i j (groupDelta (1 : G))‖ ^ 2 := by
  simp only [tr_mul, block_star, groupVectorFunctional_square_re]

theorem tr_star_mul_self_eq_zero (A : M) : tr (star A * A) = 0 ↔
    ∀ i j, block A i j (groupDelta (1 : G)) = 0 := by
  rw [tr_star_mul_self, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _), sq_eq_zero_iff, norm_eq_zero]
  exact forall_comm

theorem tr_star_mul_self_eq_zero_iff (hA : InAlgebra A) : tr (star A * A) = 0 ↔ A = 0 := by
  rw [tr_star_mul_self_eq_zero]
  constructor
  · intro h
    apply block_ext
    intro i j
    rw [block_zero]
    exact groupVonNeumann_ext (hA i j) (groupVonNeumannAlgebra G).toStarSubalgebra.zero_mem (h i j)
  · rintro rfl
    simp [block_zero]

/-- Product, with the other order of the factors. -/
theorem tr_mul_star_self_eq_zero_iff (hA : InAlgebra A) : tr (A * star A) = 0 ↔ A = 0 := by
  rw [tr_mul_comm hA hA.star, tr_star_mul_self_eq_zero_iff hA]

private theorem factor {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {T : V →L[ℂ] V} (hp : 0 ≤ T) : ∃ B, T = star B * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp

/-- Faithfulness on positive elements. It suffices to factor in the ambient operator
algebra, since only A itself must be determined by its columns at the identity. -/
theorem tr_eq_zero_iff (hA : InAlgebra A) (hp : 0 ≤ A) : tr A = 0 ↔ A = 0 := by
  constructor
  · intro ht
    obtain ⟨T, hT⟩ := factor hp
    have h := (tr_star_mul_self_eq_zero T).mp (hT ▸ ht)
    apply block_ext
    intro i j
    rw [block_zero]
    apply groupVonNeumann_ext (hA i j) (groupVonNeumannAlgebra G).toStarSubalgebra.zero_mem
    rw [hT, block_mul, ContinuousLinearMap.sum_apply]
    simp [ContinuousLinearMap.mul_apply, h]
  · rintro rfl
    exact tr_zero

/-- The trace determines comparable elements of the matrix algebra. -/
theorem eq_of_le_of_tr_eq (hA : InAlgebra A) (hB : InAlgebra B) (h : A ≤ B)
    (ht : tr A = tr B) : A = B := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (tr_eq_zero_iff (hB.sub hA) (sub_nonneg.mpr h)).mp
  rw [tr_sub, ht, sub_self]

theorem abs_tr_le (A : M) : |tr A| ≤ Fintype.card F * ‖A‖ := by
  unfold tr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : F, ‖A‖ := Finset.sum_le_sum fun i _ =>
      (Complex.abs_re_le_norm _).trans
        ((groupVectorFunctional_norm_le _).trans (norm_block_le A i i))
    _ = _ := by simp

theorem tr_continuous : Continuous (tr (F := F) (G := G)) := by
  apply LipschitzWith.continuous (K := (Fintype.card F : NNReal))
  rw [lipschitzWith_iff_dist_le_mul]
  intro A B
  rw [Real.dist_eq, ← tr_sub, dist_eq_norm, NNReal.coe_natCast]
  exact abs_tr_le _

theorem tr_smul (a : ℝ) (A : M) : tr (a • A) = a * tr A := by
  rw [← algebraMap_smul ℂ a A]
  simp only [tr, block_smul, groupVectorFunctional_smul, Finset.mul_sum]
  simp

/-- Total mass of the concrete matrix of coefficients at group elements. -/
theorem total_mass (A : M) :
    HasSum (fun g => ∑ i, ∑ j, ‖block A i j (groupDelta (1 : G)) g‖ ^ 2)
      (tr (star A * A)) := by
  rw [tr_star_mul_self, Finset.sum_comm]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => Regular.square_sum _

/-- The column form of the tracial identity. -/
theorem tr_column (T : GroupHilbert G →L[ℂ] D)
    (hT : ∀ i : F, (PiLp.proj 2 (fun _ : F => GroupHilbert G) i).comp T ∈
      groupVonNeumannAlgebra G) :
    tr (T.comp (ContinuousLinearMap.adjoint T)) = ‖T (groupDelta (1 : G))‖ ^ 2 := by
  rw [tr, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  let V := (PiLp.proj 2 (fun _ : F => GroupHilbert G) i).comp T
  have hv : V ∈ (groupVonNeumannAlgebra G).toStarSubalgebra := hT i
  have hs : star V ∈ groupVonNeumannAlgebra G := star_mem hv
  have hb : block (T.comp (ContinuousLinearMap.adjoint T)) i i = V * star V := by
    unfold V
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp]
    rfl
  rw [hb, groupVectorFunctional_tracial (hT i) hs, groupVectorFunctional_square_re]
  rfl

/-- The image of a single copy of the regular representation has trace one. -/
theorem tr_isometry (U : GroupHilbert G →ₗᵢ[ℂ] D)
    (hU : ∀ i : F, (PiLp.proj 2 (fun _ : F => GroupHilbert G) i).comp
      U.toContinuousLinearMap ∈ groupVonNeumannAlgebra G) :
    tr (U.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint U.toContinuousLinearMap)) =
      1 := by
  rw [tr_column U.toContinuousLinearMap hU]
  change ‖U (groupDelta (1 : G))‖ ^ 2 = 1
  rw [U.norm_map, groupDelta_norm, one_pow]

end Microstates.MatrixTrace
