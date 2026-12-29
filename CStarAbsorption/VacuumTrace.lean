import CStarAbsorption.VacuumFaithfulness

/-! # Traciality from the commuting right representation

We move one generator at a time through the vacuum expectation, then extend by
algebraic induction and norm continuity. No antiunitary interface is assumed.
-/

namespace CStarAbsorption

open Complementation

theorem vacuumFunctional_star {G : Type*} [One G]
    (x : ListHilbert G →L[ℂ] ListHilbert G) :
    vacuumFunctional (star x) = star (vacuumFunctional x) := by
  simp only [vacuumFunctional, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm (𝕜 := ℂ) (x (vacuum G)) (vacuum G)).symm

theorem vacuum_move_to_right {G : Type*} [One G]
    (x r y : ListHilbert G →L[ℂ] ListHilbert G)
    (hv : r (vacuum G) = x (vacuum G))
    (hs : star r (vacuum G) = star x (vacuum G))
    (hc : r * y = y * r) :
    vacuumFunctional (x * y) = vacuumFunctional (y * x) := by
  calc
    vacuumFunctional (x * y) = inner ℂ (star x (vacuum G)) (y (vacuum G)) := by
      simpa only [star_star] using vacuumFunctional_star_mul (star x) y
    _ = inner ℂ (star r (vacuum G)) (y (vacuum G)) := by rw [hs]
    _ = vacuumFunctional (r * y) := by
      simpa only [star_star] using (vacuumFunctional_star_mul (star r) y).symm
    _ = vacuumFunctional (y * r) := congrArg vacuumFunctional hc
    _ = vacuumFunctional (y * x) := by simp only [vacuumFunctional,
        ContinuousLinearMap.mul_apply, hv]

theorem listRight_mem_rightPolynomialAlgebra {G : Type*} [Group G] (g : G) :
    listRight G g ∈ rightPolynomialAlgebra G :=
  StarSubalgebra.mem_map.mpr ⟨listLeft G g, listLeft_mem_modelPolynomialAlgebra g, rfl⟩

theorem rightSemicircular_mem_rightPolynomialAlgebra (G : Type*) [Group G] :
    rightSemicircular G ∈ rightPolynomialAlgebra G := by
  rw [rightSemicircular_eq_conjugate]
  exact StarSubalgebra.mem_map.mpr
    ⟨semicircularOperator G, semicircular_mem_modelPolynomialAlgebra G, rfl⟩

theorem vacuum_trace_group_generator {G : Type*} [Group G] (g : G)
    (y : extensionAlgebra G) :
    vacuumFunctional (listLeft G g * y.val) = vacuumFunctional (y.val * listLeft G g) := by
  apply vacuum_move_to_right _ (listRight G g⁻¹) _
  · simp only [vacuum, listRight_delta_singleton, listLeft_delta, inv_inv, mul_one, one_mul]
  · simp only [listRight, ← map_star, listLeft_star, inv_inv]
    change listRight G g (vacuum G) = listLeft G g⁻¹ (vacuum G)
    simp only [vacuum, listRight_delta_singleton, listLeft_delta, mul_one, one_mul]
  · exact (extension_commutes_right y
      ⟨listRight G g⁻¹, listRight_mem_rightPolynomialAlgebra _⟩).symm

theorem vacuum_trace_semicircular_generator {G : Type*} [Group G]
    (y : extensionAlgebra G) :
    vacuumFunctional (semicircularOperator G * y.val) =
      vacuumFunctional (y.val * semicircularOperator G) := by
  have hv : rightSemicircular G (vacuum G) = semicircularOperator G (vacuum G) := by
    simp only [rightSemicircular, semicircularOperator, ContinuousLinearMap.add_apply,
      vacuum, rightCreation_delta, creation_delta, rightAnnihilation_singleton,
      annihilation_singleton, add_zero, appendIdentity, prependIdentity, List.nil_append]
  apply vacuum_move_to_right _ (rightSemicircular G) _ hv
  · simpa only [rightSemicircular, star_add, star_star, add_comm,
      semicircularOperator_selfadjoint] using hv
  · exact (extension_commutes_right y
      ⟨rightSemicircular G, rightSemicircular_mem_rightPolynomialAlgebra G⟩).symm

theorem vacuum_trace_polynomial {G : Type*} [Group G]
    (x : ListHilbert G →L[ℂ] ListHilbert G) (hx : x ∈ modelPolynomialAlgebra G) :
    ∀ y : extensionAlgebra G, vacuumFunctional (x * y.val) = vacuumFunctional (y.val * x) := by
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx =>
    intro y
    rcases hx with ⟨g, rfl⟩ | rfl
    · exact vacuum_trace_group_generator g y
    · exact vacuum_trace_semicircular_generator y
  | algebraMap c =>
    intro y
    exact congrArg vacuumFunctional (Algebra.commutes c y.val)
  | add x z hx hz ihx ihz =>
    intro y
    simp only [add_mul, mul_add, vacuumFunctional_add, ihx y, ihz y]
  | mul x z hx hz ihx ihz =>
    intro y
    have hx' : x ∈ extensionAlgebra G := (modelPolynomialAlgebra G).le_topologicalClosure hx
    have hz' : z ∈ extensionAlgebra G := (modelPolynomialAlgebra G).le_topologicalClosure hz
    calc
      vacuumFunctional (x * z * y.val) = vacuumFunctional (x * (z * y.val)) := by
        rw [mul_assoc]
      _ = vacuumFunctional ((z * y.val) * x) :=
        ihx ⟨z * y.val, (extensionAlgebra G).mul_mem hz' y.property⟩
      _ = vacuumFunctional (z * (y.val * x)) := by rw [mul_assoc]
      _ = vacuumFunctional ((y.val * x) * z) :=
        ihz ⟨y.val * x, (extensionAlgebra G).mul_mem y.property hx'⟩
      _ = vacuumFunctional (y.val * (x * z)) := by rw [mul_assoc]
  | star x hx ih =>
    intro y
    have h := congrArg star (ih (star y))
    change star (vacuumFunctional (x * star y.val)) =
      star (vacuumFunctional (star y.val * x)) at h
    simp only [← vacuumFunctional_star, star_mul, star_star] at h
    exact h.symm

theorem extensionState_tracial {G : Type*} [Group G] (x y : extensionAlgebra G) :
    extensionState G (x * y) = extensionState G (y * x) := by
  have hc : IsClosed {z : ListHilbert G →L[ℂ] ListHilbert G |
      vacuumFunctionalCLM G (z * y.val) = vacuumFunctionalCLM G (y.val * z)} :=
    isClosed_eq ((vacuumFunctionalCLM G).continuous.comp (continuous_id.mul continuous_const))
      ((vacuumFunctionalCLM G).continuous.comp (continuous_const.mul continuous_id))
  exact closure_minimal (fun z hz => vacuum_trace_polynomial z hz y) hc x.property

end CStarAbsorption
