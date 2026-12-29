import Microstates.MatrixTrace
import Microstates.OneVector
import Microstates.Kernel
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Matrix coefficients as a single square-summable family

This identifies the coefficient vector in Lemma 2.4 with an element of the
space used in the simultaneous vector estimate. The coefficient map is defined
on every bounded operator. Its restriction to matrices over L(G) is injective.
-/

namespace Microstates.MatrixL2

open Complementation Blocks MatrixTrace Filter Topology

variable {F G : Type*} [Fintype F] [Group G]
local notation "D" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (D →L[ℂ] D)
local notation "L₂" => lp (fun _ : G × (F × F) => ℂ) 2

/-- Index the coefficient vector first by group element, then by row and column. -/
noncomputable def coeff (A : M) : L₂ :=
  ⟨fun p => block A p.2.1 p.2.2 (groupDelta (1 : G)) p.1, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Fintype.sum_prod_type]
    exact (MatrixTrace.total_mass A).summable⟩

theorem coeff_apply (A : M) (g : G) (i j : F) :
    coeff A (g, i, j) = block A i j (groupDelta (1 : G)) g := rfl

theorem mass_coeff (A : M) (g : G) :
    OneVector.mass (coeff A) g = ∑ i, ∑ j, ‖block A i j (groupDelta (1 : G)) g‖ ^ 2 := by
  rw [OneVector.mass, Fintype.sum_prod_type]
  rfl

theorem hasSum_mass (A : M) :
    HasSum (OneVector.mass (coeff A)) (tr (star A * A)) :=
  (MatrixTrace.total_mass A).congr_fun fun g => mass_coeff A g

theorem norm_coeff_sq (A : M) : ‖coeff A‖ ^ 2 = tr (star A * A) := by
  have hs := Regular.square_sum (coeff A)
  rw [← hs.tsum_eq, hs.summable.tsum_prod]
  simp only [tsum_fintype, Fintype.sum_prod_type, coeff_apply]
  exact (MatrixTrace.total_mass A).tsum_eq

theorem coeff_add (A B : M) : coeff (A + B) = coeff A + coeff B := by
  apply lp.ext
  funext p
  rfl

theorem coeff_sub (A B : M) : coeff (A - B) = coeff A - coeff B := by
  apply lp.ext
  funext p
  rfl

theorem coeff_smul (a : ℝ) (A : M) : coeff (a • A) = a • coeff A := by
  apply lp.ext
  funext p
  rfl

noncomputable def coeffLinear : M →ₗ[ℝ] L₂ where
  toFun := coeff
  map_add' := coeff_add
  map_smul' := coeff_smul

theorem realEntries_iff (A : M) :
    Kernel.RealEntries A ↔ ∀ p, (coeff A p).im = 0 := by
  constructor
  · rintro h ⟨g, i, j⟩
    exact h i j g
  · intro h i j g
    exact h (g, i, j)

variable {A B P : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ]
  PiLp 2 (fun _ : F => GroupHilbert G)}

theorem coeff_injective (hA : InAlgebra A) (hB : InAlgebra B) (h : coeff A = coeff B) :
    A = B := by
  apply sub_eq_zero.mp
  apply (tr_star_mul_self_eq_zero_iff (hA.sub hB)).mp
  rw [← norm_coeff_sq, coeff_sub, h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem norm_coeff_sq_le (A : M) : ‖coeff A‖ ^ 2 ≤ Fintype.card F * ‖A‖ ^ 2 := by
  rw [norm_coeff_sq, sq, ← CStarRing.norm_star_mul_self]
  exact (le_abs_self _).trans (abs_tr_le _)

theorem norm_coeff_sq_le_card (hA : 0 ≤ A) (hle : A ≤ P) (hP : IsStarProjection P) :
    ‖coeff A‖ ^ 2 ≤ Fintype.card F := by
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg A hA).mpr (hle.trans hP.le_one)
  exact (norm_coeff_sq_le A).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (norm_nonneg _) h))

/-- Each entry on the identity vector is controlled by the norm of the whole matrix. -/
theorem norm_block_delta_le (A : M) (i j : F) :
    ‖block A i j (groupDelta (1 : G))‖ ≤ ‖coeff A‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_coeff_sq, tr_star_mul_self]
  apply le_trans _ (Finset.single_le_sum (f := fun j =>
    ∑ i, ‖block A i j (groupDelta (1 : G))‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun i => ‖block A i j (groupDelta (1 : G))‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem coeff_tendsto {T : ℕ → M} {z : L₂}
    (hz : Tendsto (fun n => coeff (T n)) atTop (𝓝 z)) (i j : F) :
    CauchySeq (fun n => block (T n) i j (groupDelta (1 : G))) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have h := hN m hm n hn
  rw [dist_eq_norm, ← coeff_sub] at h
  have h' := (norm_block_delta_le (T m - T n) i j).trans_lt h
  rwa [block_sub, ContinuousLinearMap.sub_apply, ← dist_eq_norm] at h'

end Microstates.MatrixL2
