import CStarAbsorption.VacuumState

/-! # Creation compression on the completed group algebra -/
namespace CStarAbsorption

open Complementation

variable {G : Type*} [Group G]

theorem creation_regular_compression (g : G) :
    star (creation G) * reducedInclusionCLM G (regularElement g) * creation G =
      canonicalTrace G (regularElement g) • (1 : ListHilbert G →L[ℂ] ListHilbert G) := by
  classical
  rw [reducedInclusionCLM_regular, creation_group_covariance, canonicalTrace_regularElement]
  split_ifs <;> simp

theorem creation_reduced_compression (x : reducedGroupAlgebra G) :
    star (creation G) * reducedInclusionCLM G x * creation G =
      canonicalTrace G x • (1 : ListHilbert G →L[ℂ] ListHilbert G) := by
  classical
  refine (regularPolynomialInto_dense G).induction_on x ?_ ?_
  · exact isClosed_eq
      ((continuous_const.mul (reducedInclusionCLM G).continuous).mul continuous_const)
      ((canonicalTrace G).continuous.smul continuous_const)
  · intro p
    rw [regularPolynomialInto_sum]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, creation_regular_compression, Finset.sum_smul, smul_smul, smul_eq_mul]

end CStarAbsorption
