import CStarAbsorption.PolynomialInclusion

/-! # Vacuum state and covariance on the completed group algebra

Positivity and normalization do not yet prove faithfulness or traciality on the
whole extension; those require the right action and cyclicity arguments.
-/

namespace CStarAbsorption

open Complementation

noncomputable def vacuumFunctional {G : Type*} [One G]
    (x : ListHilbert G →L[ℂ] ListHilbert G) : ℂ :=
  inner ℂ (vacuum G) (x (vacuum G))

theorem vacuum_norm (G : Type*) [One G] : ‖vacuum G‖ = 1 := groupDelta_norm _

theorem vacuumFunctional_one (G : Type*) [One G] :
    vacuumFunctional (1 : ListHilbert G →L[ℂ] ListHilbert G) = 1 := by
  simp [vacuumFunctional, inner_self_eq_norm_sq_to_K, vacuum_norm]

theorem vacuumFunctional_add {G : Type*} [One G]
    (x y : ListHilbert G →L[ℂ] ListHilbert G) :
    vacuumFunctional (x + y) = vacuumFunctional x + vacuumFunctional y := by
  simp only [vacuumFunctional, ContinuousLinearMap.add_apply, inner_add_right]

theorem vacuumFunctional_smul {G : Type*} [One G] (c : ℂ)
    (x : ListHilbert G →L[ℂ] ListHilbert G) :
    vacuumFunctional (c • x) = c • vacuumFunctional x := by
  simp only [vacuumFunctional, ContinuousLinearMap.smul_apply, inner_smul_right,
    smul_eq_mul]

theorem vacuumFunctional_norm_le {G : Type*} [One G]
    (x : ListHilbert G →L[ℂ] ListHilbert G) : ‖vacuumFunctional x‖ ≤ ‖x‖ := by
  calc
    ‖vacuumFunctional x‖ ≤ ‖x (vacuum G)‖ := by
      simpa only [vacuumFunctional, vacuum_norm, one_mul] using
        norm_inner_le_norm (𝕜 := ℂ) (vacuum G) (x (vacuum G))
    _ ≤ ‖x‖ := by simpa only [vacuum_norm, mul_one] using x.le_opNorm (vacuum G)

noncomputable def vacuumFunctionalCLM (G : Type*) [One G] :
    (ListHilbert G →L[ℂ] ListHilbert G) →L[ℂ] ℂ :=
  ({ toFun := vacuumFunctional
     map_add' := vacuumFunctional_add
     map_smul' := vacuumFunctional_smul } :
    (ListHilbert G →L[ℂ] ListHilbert G) →ₗ[ℂ] ℂ).mkContinuous 1
      (fun x => by simpa only [one_mul] using vacuumFunctional_norm_le x)

theorem vacuumFunctionalCLM_apply {G : Type*} [One G]
    (x : ListHilbert G →L[ℂ] ListHilbert G) :
    vacuumFunctionalCLM G x = vacuumFunctional x := rfl

theorem vacuumFunctional_star_mul {G : Type*} [One G]
    (x y : ListHilbert G →L[ℂ] ListHilbert G) :
    vacuumFunctional (star x * y) = inner ℂ (x (vacuum G)) (y (vacuum G)) := by
  simp only [vacuumFunctional, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem vacuumFunctional_square_nonneg {G : Type*} [One G]
    (x : ListHilbert G →L[ℂ] ListHilbert G) :
    0 ≤ (vacuumFunctional (star x * x)).re := by
  rw [vacuumFunctional_star_mul]
  exact inner_self_nonneg (𝕜 := ℂ) (x := x (vacuum G))

theorem vacuumFunctional_listLeft {G : Type*} [Group G] [DecidableEq G] (g : G) :
    vacuumFunctional (listLeft G g) = if g = 1 then 1 else 0 := by
  classical
  rw [vacuumFunctional, vacuum, listLeft_delta, groupDelta_inner]
  simp [groupDelta_eq_single, lp.single_apply, Pi.single_apply, eq_comm]

theorem vacuumFunctional_inclusion {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    vacuumFunctionalCLM G (reducedInclusionCLM G x) = canonicalTrace G x := by
  classical
  refine (regularPolynomialInto_dense G).induction_on x ?_ ?_
  · exact isClosed_eq ((vacuumFunctionalCLM G).continuous.comp
      (reducedInclusionCLM G).continuous) (canonicalTrace G).continuous
  · intro p
    rw [regularPolynomialInto_sum]
    simp only [map_sum, map_smul, reducedInclusionCLM_regular,
      vacuumFunctionalCLM_apply, vacuumFunctional_listLeft, canonicalTrace_regularElement]

noncomputable def extensionState (G : Type*) [Group G] : extensionAlgebra G →L[ℂ] ℂ :=
  (vacuumFunctionalCLM G).comp (extensionAlgebra G).toSubalgebra.toSubmodule.subtypeL

theorem extensionState_one (G : Type*) [Group G] : extensionState G 1 = 1 :=
  vacuumFunctional_one G

theorem extensionState_square_nonneg {G : Type*} [Group G] (x : extensionAlgebra G) :
    0 ≤ (extensionState G (star x * x)).re := vacuumFunctional_square_nonneg x.val

theorem extensionState_inclusion {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    extensionState G (reducedInclusion G x) = canonicalTrace G x :=
  vacuumFunctional_inclusion x

theorem creation_covariance {G : Type*} [Group G] (x : reducedGroupAlgebra G) :
    star (creation G) * reducedInclusionCLM G x * creation G =
      canonicalTrace G x • (1 : ListHilbert G →L[ℂ] ListHilbert G) := by
  classical
  refine (regularPolynomialInto_dense G).induction_on x ?_ ?_
  · exact isClosed_eq
      ((continuous_const.mul (reducedInclusionCLM G).continuous).mul continuous_const)
      ((canonicalTrace G).continuous.smul continuous_const)
  · intro p
    rw [regularPolynomialInto_sum]
    simp only [map_sum, map_smul, reducedInclusionCLM_regular, canonicalTrace_regularElement,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.sum_smul,
      creation_group_covariance]
    apply Finset.sum_congr rfl
    intro g hg
    split_ifs <;> simp

theorem vacuumFunctional_square_eq_zero_iff {G : Type*} [One G]
    (x : ListHilbert G →L[ℂ] ListHilbert G) :
    vacuumFunctional (star x * x) = 0 ↔ x (vacuum G) = 0 := by
  rw [vacuumFunctional_star_mul]
  exact inner_self_eq_zero

theorem extensionState_norm_le {G : Type*} [Group G] (x : extensionAlgebra G) :
    ‖extensionState G x‖ ≤ ‖x‖ := vacuumFunctional_norm_le x.val

theorem vacuum_separating_of_commutes_dense {G : Type*} [One G]
    (R : StarSubalgebra ℂ (ListHilbert G →L[ℂ] ListHilbert G))
    (hcyclic : Dense (Submodule.span ℂ (Set.range (fun r : R => r.val (vacuum G))) :
      Set (ListHilbert G)))
    (x : ListHilbert G →L[ℂ] ListHilbert G)
    (hcomm : ∀ r : R, x * r.val = r.val * x) (hzero : x (vacuum G) = 0) : x = 0 := by
  apply ContinuousLinearMap.ext_on hcyclic
  rintro _ ⟨r, rfl⟩
  rw [← ContinuousLinearMap.mul_apply, hcomm, ContinuousLinearMap.mul_apply, hzero,
    map_zero, ContinuousLinearMap.zero_apply]

end CStarAbsorption
