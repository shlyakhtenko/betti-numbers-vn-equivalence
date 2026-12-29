import CStarAbsorption.FreeGroupScalarKernel
import CStarAbsorption.CoarseTensorMap

/-! # Algebraic group-polynomial core and finite character kernel lifts -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

noncomputable def reducedPolynomialCore (G : Type*) [Group G] :
    StarSubalgebra ℂ (reducedGroupAlgebra G) := StarAlgebra.adjoin ℂ (Set.range regularElement)

noncomputable def polynomialRegular {G : Type*} [Group G] (g : G) : reducedPolynomialCore G :=
  ⟨regularElement g, StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self g)⟩

theorem groupCircleCalculus_polynomial_mem {G : Type*} [Group G] (g : G)
    (f : C(UnitAddCircle, ℂ)) (hf : f ∈ fourierSubalgebra (T := 1)) :
    groupCircleCalculus g f ∈ reducedPolynomialCore G := by
  have hm : f ∈ (fourierSubalgebra (T := 1)).toSubalgebra.toSubmodule := hf
  rw [fourierSubalgebra_coe] at hm
  clear hf
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, rfl⟩ := hf
    rw [groupCircleCalculus_character]
    exact (polynomialRegular (g^n)).property
  | zero => simpa only [map_zero] using (reducedPolynomialCore G).zero_mem
  | add f k hf hk ihf ihk =>
    rw [map_add]
    exact (reducedPolynomialCore G).add_mem ihf ihk
  | smul a f hf ih =>
    rw [map_smul]
    exact (reducedPolynomialCore G).smul_mem ih a

noncomputable def polynomialTensorSynthesis {G : Type*} [Group G] (g : G) :
    ((ℤ × ℤ) →₀ ℂ) →ₗ[ℂ] CoarseTensor (reducedPolynomialCore G) :=
  Finsupp.linearCombination ℂ (fun n =>
    polynomialRegular (g^n.1) ⊗ₜ[ℂ] op (polynomialRegular (g^n.2)))

theorem polynomialTensorSynthesis_map {G : Type*} [Group G] (g : G)
    (c : (ℤ × ℤ) →₀ ℂ) :
    coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap (polynomialTensorSynthesis g c) =
      groupTensorSynthesis g c := by
  classical
  change coarseTensorMap _ (∑ n ∈ c.support, c n •
    (polynomialRegular (g^n.1) ⊗ₜ[ℂ] op (polynomialRegular (g^n.2)))) = _
  simp only [map_sum, map_smul, coarseTensorMap_tmul]
  rfl

set_option maxHeartbeats 800000 in
theorem characterTensorEvaluation_polynomial_lift {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra) :
    ∃ Q : CoarseTensor (reducedPolynomialCore G),
      coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap Q =
        characterTensorEvaluation g q := by
  obtain ⟨c, hc⟩ := characterSynthesis_surjective_on_algebra q
  exact ⟨polynomialTensorSynthesis g c,
    (polynomialTensorSynthesis_map g c).trans (characterTensorEvaluation_eq g hg q c hc).symm⟩

theorem characterMarginal_polynomial_mem {G : Type*} [Group G]
    (g : G) (q : torusCharacterAlgebra) :
    groupCircleCalculus g (characterMarginal q.val) ∈ reducedPolynomialCore G :=
  groupCircleCalculus_polynomial_mem g _ (characterMarginal_mem q.property)

theorem regularPolynomialInto_mem_core {G : Type*} [Group G] (p : MonoidAlgebra ℂ G) :
    regularPolynomialInto G p ∈ reducedPolynomialCore G := by
  rw [regularPolynomialInto_sum]
  exact (reducedPolynomialCore G).sum_mem (fun g _ =>
    (reducedPolynomialCore G).smul_mem (polynomialRegular g).property (p g))

theorem reducedPolynomialCore_dense (G : Type*) [Group G] :
    DenseRange (reducedPolynomialCore G).subtype := by
  apply Dense.mono ?_ (regularPolynomialInto_dense G)
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨regularPolynomialInto G p, regularPolynomialInto_mem_core p⟩, rfl⟩

end CStarAbsorption
